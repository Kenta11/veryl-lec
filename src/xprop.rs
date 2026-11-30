use crate::dag::{BinOp, CmpOp, Dag, Node, NodeId, RedOp};
use crate::design::{Design, Driver, Net};
use std::collections::HashMap;

pub fn mismatch_term(r: [&str; 3], i: [&str; 3]) -> String {
    let [rv, rm, rz] = r;
    let [iv, im, iz] = i;
    format!(
        "(bvnot (bvor (bvand {rm} (bvnot {rz})) (bvand {rz} {iz}) \
         (bvand (bvnot {rm}) (bvnot {im}) (bvnot (bvxor {rv} {iv})))))"
    )
}

pub fn add_masks(d: &mut Design) {
    if !d.masks.is_empty() {
        return;
    }
    d.dag.end_four_state();
    let n = d.nets.len();
    d.masks = (n..2 * n).collect();
    d.zs = (2 * n..3 * n).collect();
    for suffix in [" (x)", " (z)"] {
        for k in 0..n {
            let net = &d.nets[k];
            let driver = match &net.driver {
                Driver::Undriven(bits) => Driver::Undriven(bits.clone()),
                Driver::Node(_) => Driver::Undriven(Vec::new()),
            };
            let m = Net {
                name: format!("{}{suffix}", net.name),
                width: net.width,
                driver,
            };
            d.nets.push(m);
        }
    }
    for k in 0..n {
        if let Some(segs) = d.dag.segments(k).cloned() {
            let m = segs
                .iter()
                .map(|&(lo, hi, p)| (lo, hi, d.masks[p]))
                .collect();
            d.dag.set_segments(d.masks[k], m);
            let z = segs.iter().map(|&(lo, hi, p)| (lo, hi, d.zs[p])).collect();
            d.dag.set_segments(d.zs[k], z);
        }
    }
    let mut x = Xprop {
        d,
        memo: HashMap::new(),
        state: vec![State::Todo; n],
    };
    for k in 0..n {
        x.net(k);
    }
}

#[derive(Clone, Copy)]
struct Rails {
    v: NodeId,
    m: NodeId,
    z: NodeId,
}

#[derive(Clone, Copy)]
enum State {
    Todo,
    Busy,
    Done(bool, bool),
}

struct Xprop<'a> {
    d: &'a mut Design,
    memo: HashMap<NodeId, Rails>,
    state: Vec<State>,
}

impl Xprop<'_> {
    fn dag(&mut self) -> &mut Dag {
        &mut self.d.dag
    }

    fn net(&mut self, k: usize) -> Rails {
        let w = self.d.nets[k].width;
        let (mk, zk) = (self.d.masks[k], self.d.zs[k]);
        let refs = |x: &mut Self, m0: bool, z0: bool| Rails {
            v: x.dag().net(k, w),
            m: if m0 {
                x.dag().zero(w)
            } else {
                x.dag().net(mk, w)
            },
            z: if z0 {
                x.dag().zero(w)
            } else {
                x.dag().net(zk, w)
            },
        };
        match self.state[k] {
            State::Done(m0, z0) => return refs(self, m0, z0),
            State::Busy => return refs(self, false, false),
            State::Todo => {}
        }
        let Driver::Node(driver) = self.d.nets[k].driver else {
            self.state[k] = State::Done(false, false);
            return refs(self, false, false);
        };
        self.state[k] = State::Busy;
        let r = self.rails(driver);
        self.d.nets[k].driver = Driver::Node(r.v);
        self.d.nets[mk].driver = Driver::Node(r.m);
        self.d.nets[zk].driver = Driver::Node(r.z);
        let (m0, z0) = (self.d.dag.is_zero(r.m), self.d.dag.is_zero(r.z));
        self.state[k] = State::Done(m0, z0);
        refs(self, m0, z0)
    }

    fn spread(&mut self, m: NodeId, w: usize) -> NodeId {
        let any = self.dag().red(RedOp::Or, m);
        let ones = self.dag().ones(w);
        let zero = self.dag().zero(w);
        self.dag().ite(any, ones, zero)
    }

    fn or(&mut self, a: NodeId, b: NodeId) -> NodeId {
        self.dag().bin(BinOp::Or, a, b)
    }

    fn and(&mut self, a: NodeId, b: NodeId) -> NodeId {
        self.dag().bin(BinOp::And, a, b)
    }

    fn op(&mut self, v: NodeId, m: NodeId) -> Rails {
        let w = self.d.dag.width(v);
        let z = self.dag().zero(w);
        Rails { v, m, z }
    }

    fn rails(&mut self, id: NodeId) -> Rails {
        if let Some(&r) = self.memo.get(&id) {
            return r;
        }
        let w = self.d.dag.width(id);
        let r = match self.d.dag.node(id).clone() {
            Node::Input(_) | Node::Const(_) => {
                let zero = self.dag().zero(w);
                Rails {
                    v: id,
                    m: zero,
                    z: zero,
                }
            }
            Node::Undef(_) => {
                let (zero, ones) = (self.dag().zero(w), self.dag().ones(w));
                Rails {
                    v: zero,
                    m: ones,
                    z: zero,
                }
            }
            Node::HighZ => {
                let (zero, ones) = (self.dag().zero(w), self.dag().ones(w));
                Rails {
                    v: zero,
                    m: ones,
                    z: ones,
                }
            }
            Node::Net(k) => self.net(k),
            Node::Clean(a) => {
                let ra = self.rails(a);
                let known = self.dag().not(ra.m);
                let v = self.and(ra.v, known);
                let zero = self.dag().zero(w);
                Rails {
                    v,
                    m: zero,
                    z: zero,
                }
            }
            Node::Not(a) => {
                let ra = self.rails(a);
                let v = self.dag().not(ra.v);
                self.op(v, ra.m)
            }
            Node::Neg(a) => {
                let ra = self.rails(a);
                let v = self.dag().neg(ra.v);
                let m = self.spread(ra.m, w);
                self.op(v, m)
            }
            Node::Bin(op, a, b) => {
                let (ra, rb) = (self.rails(a), self.rails(b));
                let v = self.dag().bin(op, ra.v, rb.v);
                let any = self.or(ra.m, rb.m);
                let m = if self.d.dag.is_zero(any) {
                    any
                } else {
                    self.bin_mask(op, ra, rb, any, w)
                };
                self.op(v, m)
            }
            Node::Cmp(op, a, b) => {
                let (ra, rb) = (self.rails(a), self.rails(b));
                let v = self.dag().cmp(op, ra.v, rb.v);
                let any = self.or(ra.m, rb.m);
                let mut m = self.dag().red(RedOp::Or, any);
                if op == CmpOp::Eq && !self.d.dag.is_zero(m) {
                    let known = self.dag().not(any);
                    let diff = self.dag().bin(BinOp::Xor, ra.v, rb.v);
                    let differ = self.and(known, diff);
                    let differ = self.dag().red(RedOp::Or, differ);
                    let undecided = self.dag().not(differ);
                    m = self.and(m, undecided);
                }
                self.op(v, m)
            }
            Node::Red(op, a) => {
                let ra = self.rails(a);
                let v = self.dag().red(op, ra.v);
                let any = self.dag().red(RedOp::Or, ra.m);
                let m = if self.d.dag.is_zero(any) {
                    any
                } else {
                    match op {
                        RedOp::Xor => any,
                        RedOp::And | RedOp::Or => {
                            let known = self.dag().not(ra.m);
                            let bits = if op == RedOp::And {
                                self.dag().not(ra.v)
                            } else {
                                ra.v
                            };
                            let deciding = self.and(known, bits);
                            let decided = self.dag().red(RedOp::Or, deciding);
                            let undecided = self.dag().not(decided);
                            self.and(any, undecided)
                        }
                    }
                };
                self.op(v, m)
            }
            Node::Ite(c, t, e) => {
                let (rc, rt, re) = (self.rails(c), self.rails(t), self.rails(e));
                let v = self.dag().ite(rc.v, rt.v, re.v);
                let m_sel = self.dag().ite(rc.v, rt.m, re.m);
                let z_sel = self.dag().ite(rc.v, rt.z, re.z);
                if self.d.dag.is_zero(rc.m) {
                    Rails {
                        v,
                        m: m_sel,
                        z: z_sel,
                    }
                } else {
                    let diff = self.dag().bin(BinOp::Xor, rt.v, re.v);
                    let arms = self.or(rt.m, re.m);
                    let merged = self.or(arms, diff);
                    let m = self.dag().ite(rc.m, merged, m_sel);
                    let zero = self.dag().zero(w);
                    let z = self.dag().ite(rc.m, zero, z_sel);
                    Rails { v, m, z }
                }
            }
            Node::Extract(a, hi, lo) => {
                let ra = self.rails(a);
                Rails {
                    v: self.dag().extract(ra.v, hi, lo),
                    m: self.dag().extract(ra.m, hi, lo),
                    z: self.dag().extract(ra.z, hi, lo),
                }
            }
            Node::Concat(parts) => {
                let rs: Vec<Rails> = parts.into_iter().map(|p| self.rails(p)).collect();
                Rails {
                    v: self.dag().concat(rs.iter().map(|r| r.v).collect()),
                    m: self.dag().concat(rs.iter().map(|r| r.m).collect()),
                    z: self.dag().concat(rs.iter().map(|r| r.z).collect()),
                }
            }
            Node::Zext(a, _) | Node::Sext(a, _) => {
                let signed = matches!(self.d.dag.node(id), Node::Sext(..));
                let ra = self.rails(a);
                Rails {
                    v: self.dag().resize(ra.v, w, signed),
                    m: self.dag().resize(ra.m, w, signed),
                    z: self.dag().resize(ra.z, w, signed),
                }
            }
        };
        self.memo.insert(id, r);
        r
    }

    fn bin_mask(&mut self, op: BinOp, a: Rails, b: Rails, any: NodeId, w: usize) -> NodeId {
        match op {
            BinOp::Xor => any,
            BinOp::And | BinOp::Or => {
                let (va, vb) = if op == BinOp::And {
                    (self.dag().not(a.v), self.dag().not(b.v))
                } else {
                    (a.v, b.v)
                };
                let ka = self.dag().not(a.m);
                let kb = self.dag().not(b.m);
                let da = self.and(ka, va);
                let db = self.and(kb, vb);
                let decided = self.or(da, db);
                let undecided = self.dag().not(decided);
                self.and(any, undecided)
            }
            BinOp::Shl | BinOp::LShr | BinOp::AShr => {
                let shifted = self.dag().bin(op, a.m, b.v);
                let amount = self.dag().red(RedOp::Or, b.m);
                let ones = self.dag().ones(w);
                self.dag().ite(amount, ones, shifted)
            }
            _ => self.spread(any, w),
        }
    }
}
