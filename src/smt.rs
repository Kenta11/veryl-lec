use crate::check::{Counterexample, PointResult, Verdict};
use crate::dag::{BinOp, CmpOp, Dag, Node, NodeId, RedOp};
use crate::design::{Design, Driver, Port};
use crate::value::Value;
use crate::xprop::mismatch_term;
use num_bigint::BigUint;
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

fn input_sym(name: &str) -> String {
    format!("|in.{name}|")
}

#[derive(Clone, Copy, PartialEq)]
enum Visit {
    New,
    Active,
    Done,
}

struct Emitter<'a> {
    design: &'a Design,
    prefix: &'a str,
    out: &'a mut String,
    inputs: &'a HashSet<String>,
    done: HashMap<NodeId, String>,
    net_state: Vec<Visit>,
}

impl<'a> Emitter<'a> {
    fn new(
        design: &'a Design,
        prefix: &'a str,
        out: &'a mut String,
        inputs: &'a HashSet<String>,
    ) -> Self {
        Self {
            design,
            prefix,
            out,
            inputs,
            done: HashMap::new(),
            net_state: vec![Visit::New; design.nets.len()],
        }
    }

    fn dag(&self) -> &Dag {
        &self.design.dag
    }

    fn net_sym(&self, net: usize) -> String {
        format!("|{}.net.{}|", self.prefix, self.design.nets[net].name)
    }

    fn emit_net(&mut self, net: usize) -> Result<String, String> {
        let sym = self.net_sym(net);
        match self.net_state[net] {
            Visit::Done => return Ok(sym),
            Visit::Active => {
                return Err(format!(
                    "combinational loop through `{}`",
                    self.design.nets[net].name
                ));
            }
            Visit::New => {}
        }
        self.net_state[net] = Visit::Active;
        let n = &self.design.nets[net];
        let driver = match &n.driver {
            Driver::Node(d) => *d,
            Driver::Undriven(bits) => {
                return Err(format!("`{}` is not driven (bits {bits:?})", n.name));
            }
        };
        let width = n.width;
        let body = self.emit(driver)?;
        writeln!(self.out, "(define-fun {sym} () (_ BitVec {width}) {body})").unwrap();
        self.net_state[net] = Visit::Done;
        Ok(sym)
    }

    fn emit(&mut self, id: NodeId) -> Result<String, String> {
        if let Some(s) = self.done.get(&id) {
            return Ok(s.clone());
        }
        let node = self.dag().node(id).clone();
        let term = match &node {
            Node::Input(name) => {
                if !self.inputs.contains(name) {
                    return Err(format!("no value for input `{name}`"));
                }
                return Ok(input_sym(name));
            }
            Node::Net(net) => return self.emit_net(*net),
            Node::Const(v) => format!("(_ bv{v} {})", self.dag().width(id)),
            Node::Undef(_) | Node::HighZ => format!("(_ bv0 {})", self.dag().width(id)),
            Node::Clean(_) => return Err("internal: 4-state rails were not built".into()),
            Node::Not(a) => format!("(bvnot {})", self.emit(*a)?),
            Node::Neg(a) => format!("(bvneg {})", self.emit(*a)?),
            Node::Bin(op, a, b) => {
                let f = match op {
                    BinOp::And => "bvand",
                    BinOp::Or => "bvor",
                    BinOp::Xor => "bvxor",
                    BinOp::Add => "bvadd",
                    BinOp::Sub => "bvsub",
                    BinOp::Mul => "bvmul",
                    BinOp::UDiv => "bvudiv",
                    BinOp::URem => "bvurem",
                    BinOp::SDiv => "bvsdiv",
                    BinOp::SRem => "bvsrem",
                    BinOp::Shl => "bvshl",
                    BinOp::LShr => "bvlshr",
                    BinOp::AShr => "bvashr",
                };
                format!("({f} {} {})", self.emit(*a)?, self.emit(*b)?)
            }
            Node::Cmp(op, a, b) => {
                let f = match op {
                    CmpOp::Eq => "=",
                    CmpOp::Ult => "bvult",
                    CmpOp::Ule => "bvule",
                    CmpOp::Slt => "bvslt",
                    CmpOp::Sle => "bvsle",
                };
                format!("(ite ({f} {} {}) #b1 #b0)", self.emit(*a)?, self.emit(*b)?)
            }
            Node::Red(op, a) => {
                let w = self.dag().width(*a);
                let a = self.emit(*a)?;
                match op {
                    RedOp::And => format!("(ite (= {a} (bvnot (_ bv0 {w}))) #b1 #b0)"),
                    RedOp::Or => format!("(ite (= {a} (_ bv0 {w})) #b0 #b1)"),
                    RedOp::Xor => format!("(bvredxor {a})"),
                }
            }
            Node::Ite(c, t, e) => format!(
                "(ite (= {} #b1) {} {})",
                self.emit(*c)?,
                self.emit(*t)?,
                self.emit(*e)?
            ),
            Node::Extract(a, hi, lo) => format!("((_ extract {hi} {lo}) {})", self.emit(*a)?),
            Node::Concat(parts) => {
                let mut terms = Vec::new();
                for p in parts {
                    terms.push(self.emit(*p)?);
                }
                let mut t = terms.pop().unwrap();
                while let Some(hi) = terms.pop() {
                    t = format!("(concat {hi} {t})");
                }
                t
            }
            Node::Zext(a, n) => format!("((_ zero_extend {n}) {})", self.emit(*a)?),
            Node::Sext(a, n) => format!("((_ sign_extend {n}) {})", self.emit(*a)?),
        };
        let sym = format!("|{}.n{id}|", self.prefix);
        let w = self.dag().width(id);
        writeln!(self.out, "(define-fun {sym} () (_ BitVec {w}) {term})").unwrap();
        self.done.insert(id, sym.clone());
        Ok(sym)
    }
}

#[derive(Clone, Debug)]
pub struct Point {
    pub name: String,
    pub width: usize,
    pub ref_net: usize,
    pub impl_net: usize,
}

fn input_terms(inputs: &[Port], out: &mut String) -> HashSet<String> {
    for p in inputs {
        writeln!(
            out,
            "(declare-const {} (_ BitVec {}))",
            input_sym(&p.name),
            p.width
        )
        .unwrap();
    }
    inputs.iter().map(|p| p.name.clone()).collect()
}

fn emit_rails(e: &mut Emitter, d: &Design, net: usize) -> Result<[String; 3], String> {
    Ok([
        e.emit_net(net)?,
        e.emit_net(d.masks[net])?,
        e.emit_net(d.zs[net])?,
    ])
}

fn build_script(
    r: &Design,
    i: &Design,
    inputs: &[Port],
    points: &[Point],
) -> Result<String, String> {
    let mut s = String::new();
    s.push_str("(set-option :produce-models true)\n(set-logic QF_BV)\n");
    let map = input_terms(inputs, &mut s);
    for (design, prefix, side) in [(r, "ref", 0), (i, "impl", 1)] {
        let mut e = Emitter::new(design, prefix, &mut s, &map);
        for p in points {
            let net = if side == 0 { p.ref_net } else { p.impl_net };
            let rails =
                emit_rails(&mut e, design, net).map_err(|err| format!("{prefix}: {err}"))?;
            for (k, t) in rails.iter().enumerate() {
                writeln!(
                    e.out,
                    "(define-fun {} () (_ BitVec {}) {t})",
                    rail_sym(prefix, k, &p.name),
                    p.width
                )
                .unwrap();
            }
        }
    }
    for p in points {
        let r = [0, 1, 2].map(|k| rail_sym("ref", k, &p.name));
        let i = [0, 1, 2].map(|k| rail_sym("impl", k, &p.name));
        writeln!(
            s,
            "(define-fun {} () Bool (distinct {} (_ bv0 {})))",
            diff_sym(&p.name),
            mismatch_term(
                r.each_ref().map(String::as_str),
                i.each_ref().map(String::as_str)
            ),
            p.width,
        )
        .unwrap();
    }
    Ok(s)
}

fn rail_sym(prefix: &str, k: usize, name: &str) -> String {
    let rail = ["out", "x", "z"][k];
    format!("|{prefix}.{rail}.{name}|")
}

fn diff_sym(name: &str) -> String {
    format!("|diff.{name}|")
}

fn query(point: &str) -> String {
    format!("(check-sat-assuming ({}))", diff_sym(point))
}

const SOLVER: &str = "bitwuzla";

struct Solver {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Solver {
    fn spawn(timeout_ms: u64) -> Result<Self, String> {
        let mut cmd = Command::new(SOLVER);
        if timeout_ms > 0 {
            cmd.arg("-T").arg(timeout_ms.to_string());
        }
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| format!("cannot run `{SOLVER}` (is it in PATH?): {e}"))?;
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        Ok(Self {
            child,
            stdin,
            stdout,
        })
    }

    fn send(&mut self, s: &str) -> Result<(), String> {
        writeln!(self.stdin, "{s}")
            .and_then(|_| self.stdin.flush())
            .map_err(|e| format!("solver: {e}"))
    }

    fn line(&mut self) -> Result<String, String> {
        let mut l = String::new();
        let n = self
            .stdout
            .read_line(&mut l)
            .map_err(|e| format!("solver: {e}"))?;
        if n == 0 {
            return Err("solver exited unexpectedly".into());
        }
        Ok(l.trim().to_string())
    }

    fn sexpr(&mut self) -> Result<String, String> {
        let mut s = String::new();
        loop {
            s.push_str(&self.line()?);
            s.push(' ');
            let open = s.matches('(').count();
            if open > 0 && open == s.matches(')').count() {
                return Ok(s);
            }
        }
    }
}

impl Drop for Solver {
    fn drop(&mut self) {
        let _ = writeln!(self.stdin, "(exit)");
        let _ = self.stdin.flush();
        let _ = self.child.wait();
    }
}

pub fn check(
    r: &Design,
    i: &Design,
    inputs: &[Port],
    points: &[Point],
    timeout_ms: u64,
) -> Result<Vec<PointResult>, String> {
    let script = build_script(r, i, inputs, points)?;
    let mut sv = Solver::spawn(timeout_ms)?;
    sv.send(&script)?;

    let mut results = Vec::new();
    for p in points {
        sv.send(&query(&p.name))?;
        let answer = sv.line()?;
        let verdict = match answer.as_str() {
            "unsat" => Verdict::Equivalent,
            "unknown" => Verdict::Unknown,
            "sat" => {
                let mut syms: Vec<String> = inputs.iter().map(|x| input_sym(&x.name)).collect();
                for prefix in ["ref", "impl"] {
                    syms.extend((0..3).map(|k| rail_sym(prefix, k, &p.name)));
                }
                sv.send(&format!("(get-value ({}))", syms.join(" ")))?;
                let values = parse_values(&sv.sexpr()?)?;
                if values.len() != syms.len() {
                    return Err("solver: missing values".into());
                }
                let mut it = values.into_iter();
                let mut next = || it.next().unwrap();
                let mut ins = Vec::new();
                for x in inputs {
                    ins.push((x.name.clone(), Value::known(x.width, next())));
                }
                let r: Vec<BigUint> = (0..3).map(|_| next()).collect();
                let i: Vec<BigUint> = (0..3).map(|_| next()).collect();
                let w = p.width;
                Verdict::NotEquivalent(Counterexample {
                    inputs: ins,
                    ref_value: Value::from_rails(w, &r[0], &r[1], &r[2]),
                    impl_value: Value::from_rails(w, &i[0], &i[1], &i[2]),
                })
            }
            other => return Err(format!("solver: unexpected response `{other}`")),
        };
        results.push(PointResult {
            name: p.name.clone(),
            verdict,
        });
    }
    Ok(results)
}

fn parse_values(s: &str) -> Result<Vec<BigUint>, String> {
    let spaced = s.replace('(', " ( ").replace(')', " ) ");
    let tokens: Vec<&str> = spaced.split_whitespace().collect();
    let mut values = Vec::new();
    let mut k = 0;
    while k < tokens.len() {
        let t = tokens[k];
        if let Some(b) = t.strip_prefix("#b") {
            values.push(BigUint::parse_bytes(b.as_bytes(), 2).ok_or("bad binary value")?);
        } else if let Some(h) = t.strip_prefix("#x") {
            values.push(BigUint::parse_bytes(h.as_bytes(), 16).ok_or("bad hex value")?);
        } else if t == "_" && k + 1 < tokens.len() && tokens[k + 1].starts_with("bv") {
            let d = &tokens[k + 1][2..];
            values.push(BigUint::parse_bytes(d.as_bytes(), 10).ok_or("bad decimal value")?);
            k += 1;
        } else if t.starts_with("(error") || t == "error" {
            return Err(format!("solver: {s}"));
        }
        k += 1;
    }
    Ok(values)
}
