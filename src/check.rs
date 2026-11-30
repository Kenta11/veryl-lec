use crate::design::{Design, Port};
use crate::frontend::{self, Source};
use crate::smt;
use crate::value::Value;

#[derive(Clone, Debug)]
pub struct Options {
    pub timeout_ms: u64,
}

impl Default for Options {
    fn default() -> Self {
        Self { timeout_ms: 60000 }
    }
}

pub struct Comparison {
    r: Design,
    i: Design,
    opts: Options,
    identical: bool,
}

#[derive(Debug)]
pub struct Report {
    pub points: Vec<PointResult>,
}

#[derive(Debug)]
pub struct PointResult {
    pub name: String,
    pub verdict: Verdict,
}

#[derive(Debug)]
pub enum Verdict {
    Equivalent,
    NotEquivalent(Counterexample),
    Unknown,
}

#[derive(Debug)]
pub struct Counterexample {
    pub inputs: Vec<(String, Value)>,
    pub ref_value: Value,
    pub impl_value: Value,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Outcome {
    Equivalent,
    Unknown,
    NotEquivalent,
}

impl Report {
    pub fn outcome(&self) -> Outcome {
        self.points
            .iter()
            .map(|p| match p.verdict {
                Verdict::Equivalent => Outcome::Equivalent,
                Verdict::Unknown => Outcome::Unknown,
                Verdict::NotEquivalent(_) => Outcome::NotEquivalent,
            })
            .max()
            .unwrap_or(Outcome::Equivalent)
    }
}

impl Comparison {
    pub fn new(r: Source, i: Source, opts: Options) -> Result<Self, String> {
        let identical = r.code() == i.code();
        let r = frontend::load(r)?;
        let i = frontend::load(i)?;
        check_ports(&r, &i)?;
        check_registers(&r, &i)?;
        Ok(Self {
            r,
            i,
            opts,
            identical,
        })
    }

    pub fn ref_module(&self) -> &str {
        &self.r.module
    }

    pub fn impl_module(&self) -> &str {
        &self.i.module
    }

    pub fn identical(&self) -> bool {
        self.identical
    }

    pub fn run(&self) -> Result<Report, String> {
        frontend::with_stack(|| self.check())
    }

    fn check(&self) -> Result<Report, String> {
        let (r, i) = (&self.r, &self.i);
        let (inputs, points) = compare_points(r, i);

        let points = smt::check(r, i, &inputs, &points, self.opts.timeout_ms)?;
        Ok(Report { points })
    }
}

fn compare_points(r: &Design, i: &Design) -> (Vec<Port>, Vec<smt::Point>) {
    let mut inputs = r.inputs.clone();
    let mut points = Vec::new();
    for (p, ref_net) in &r.outputs {
        let (_, impl_net) = i.outputs.iter().find(|(q, _)| q.name == p.name).unwrap();
        points.push(smt::Point {
            name: p.name.clone(),
            width: p.width,
            ref_net: *ref_net,
            impl_net: *impl_net,
        });
    }
    for x in &r.registers {
        let y = i.registers.iter().find(|y| y.name == x.name).unwrap();
        points.push(smt::Point {
            name: format!("{} (next)", x.name),
            width: x.width,
            ref_net: x.next,
            impl_net: y.next,
        });
        inputs.push(Port {
            name: x.state_name(),
            width: x.width,
        });
    }
    (inputs, points)
}

fn check_registers(r: &Design, i: &Design) -> Result<(), String> {
    let mut msgs = Vec::new();
    for (side, a, b) in [("ref", r, i), ("impl", i, r)] {
        let only: Vec<String> = a
            .registers
            .iter()
            .filter(|x| {
                !b.registers
                    .iter()
                    .any(|y| y.name == x.name && y.width == x.width)
            })
            .map(|x| format!("{} ({} bits)", x.name, x.width))
            .collect();
        if !only.is_empty() {
            msgs.push(format!("only in {side}: {}", only.join(", ")));
        }
    }
    if !msgs.is_empty() {
        return Err(format!(
            "registers do not match by name ({}); \
             designs with different registers are not supported",
            msgs.join("; ")
        ));
    }
    let show = |s: &str| {
        if s.is_empty() {
            "no reset".to_string()
        } else {
            s.to_string()
        }
    };
    for x in &r.registers {
        let y = i.registers.iter().find(|y| y.name == x.name).unwrap();
        if x.clock != y.clock {
            msgs.push(format!(
                "register `{}` is clocked by {} in ref but {} in impl",
                x.name, x.clock, y.clock
            ));
        }
        if x.reset != y.reset {
            msgs.push(format!(
                "register `{}` has {} in ref but {} in impl",
                x.name,
                show(&x.reset),
                show(&y.reset)
            ));
        }
    }
    if msgs.is_empty() {
        Ok(())
    } else {
        Err(format!("registers differ:\n  {}", msgs.join("\n  ")))
    }
}

fn check_ports(r: &Design, i: &Design) -> Result<(), String> {
    let mut msgs = Vec::new();
    let outs = |d: &Design| d.outputs.iter().map(|(p, _)| p.clone()).collect::<Vec<_>>();
    for (kind, a, b) in [
        ("input", r.inputs.clone(), i.inputs.clone()),
        ("output", outs(r), outs(i)),
    ] {
        compare_ports(kind, &a, &b, &mut msgs);
    }
    if msgs.is_empty() {
        Ok(())
    } else {
        Err(format!("ports do not match:\n  {}", msgs.join("\n  ")))
    }
}

fn compare_ports(kind: &str, r: &[Port], i: &[Port], msgs: &mut Vec<String>) {
    for p in r {
        match i.iter().find(|q| q.name == p.name) {
            None => msgs.push(format!("{kind} `{}` exists only in ref", p.name)),
            Some(q) if q.width != p.width => msgs.push(format!(
                "{kind} `{}` is {} bits in ref but {} bits in impl",
                p.name, p.width, q.width
            )),
            _ => {}
        }
    }
    for q in i {
        if !r.iter().any(|p| p.name == q.name) {
            msgs.push(format!("{kind} `{}` exists only in impl", q.name));
        }
    }
}
