use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Zero};
use std::collections::HashMap;

pub type NodeId = usize;

pub type NetId = usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    And,
    Or,
    Xor,
    Add,
    Sub,
    Mul,
    UDiv,
    URem,
    SDiv,
    SRem,
    Shl,
    LShr,
    AShr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ult,
    Ule,
    Slt,
    Sle,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RedOp {
    And,
    Or,
    Xor,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Input(String),
    Net(NetId),
    Const(BigUint),
    Undef(usize),
    HighZ,
    Clean(NodeId),
    Not(NodeId),
    Neg(NodeId),
    Bin(BinOp, NodeId, NodeId),
    Cmp(CmpOp, NodeId, NodeId),
    Red(RedOp, NodeId),
    Ite(NodeId, NodeId, NodeId),
    Extract(NodeId, usize, usize),
    Concat(Vec<NodeId>),
    Zext(NodeId, usize),
    Sext(NodeId, usize),
}

pub fn mask(width: usize) -> BigUint {
    (BigUint::one() << width) - 1u8
}

fn bit(v: &BigUint, i: usize) -> bool {
    v.bit(i as u64)
}

fn to_signed(v: &BigUint, w: usize) -> BigInt {
    let i = BigInt::from_biguint(Sign::Plus, v.clone());
    if bit(v, w - 1) {
        i - (BigInt::one() << w)
    } else {
        i
    }
}

pub(crate) fn neg(v: &BigUint, w: usize) -> BigUint {
    ((BigUint::one() << w) - (v & mask(w))) & mask(w)
}

fn udiv(a: &BigUint, b: &BigUint, w: usize) -> BigUint {
    if b.is_zero() { mask(w) } else { a / b }
}

fn urem(a: &BigUint, b: &BigUint) -> BigUint {
    if b.is_zero() { a.clone() } else { a % b }
}

pub(crate) fn fold_bin(op: BinOp, a: &BigUint, b: &BigUint, w: usize) -> BigUint {
    let m = mask(w);
    let amount = |b: &BigUint| -> Option<usize> {
        let n: usize = b.try_into().ok()?;
        (n < w).then_some(n)
    };
    match op {
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        BinOp::Add => (a + b) & m,
        BinOp::Sub => (a + neg(b, w)) & m,
        BinOp::Mul => (a * b) & m,
        BinOp::UDiv => udiv(a, b, w),
        BinOp::URem => urem(a, b),
        BinOp::SDiv | BinOp::SRem => {
            let (sa, sb) = (bit(a, w - 1), bit(b, w - 1));
            let abs_a = if sa { neg(a, w) } else { a.clone() };
            let abs_b = if sb { neg(b, w) } else { b.clone() };
            if op == BinOp::SDiv {
                let q = udiv(&abs_a, &abs_b, w);
                if sa != sb { neg(&q, w) } else { q }
            } else {
                let r = urem(&abs_a, &abs_b);
                if sa { neg(&r, w) } else { r }
            }
        }
        BinOp::Shl => match amount(b) {
            Some(n) => (a << n) & m,
            None => BigUint::zero(),
        },
        BinOp::LShr => match amount(b) {
            Some(n) => a >> n,
            None => BigUint::zero(),
        },
        BinOp::AShr => {
            let fill = bit(a, w - 1);
            match amount(b) {
                Some(n) if fill => (a >> n) | (&m ^ (&m >> n)),
                Some(n) => a >> n,
                None if fill => m,
                None => BigUint::zero(),
            }
        }
    }
}

pub(crate) fn fold_cmp(op: CmpOp, a: &BigUint, b: &BigUint, w: usize) -> bool {
    match op {
        CmpOp::Eq => a == b,
        CmpOp::Ult => a < b,
        CmpOp::Ule => a <= b,
        CmpOp::Slt => to_signed(a, w) < to_signed(b, w),
        CmpOp::Sle => to_signed(a, w) <= to_signed(b, w),
    }
}

#[derive(Default)]
pub struct Dag {
    nodes: Vec<Node>,
    widths: Vec<usize>,
    table: HashMap<(Node, usize), NodeId>,
    undefs: usize,
    segments: HashMap<NetId, Vec<(usize, usize, NetId)>>,
    four_state: bool,
}

impl Dag {
    pub fn four_state() -> Self {
        Self {
            four_state: true,
            ..Self::default()
        }
    }

    pub fn node(&self, id: NodeId) -> &Node {
        &self.nodes[id]
    }

    pub fn width(&self, id: NodeId) -> usize {
        self.widths[id]
    }

    pub fn const_value(&self, id: NodeId) -> Option<&BigUint> {
        match &self.nodes[id] {
            Node::Const(v) => Some(v),
            _ => None,
        }
    }

    pub fn const_usize(&self, id: NodeId) -> Option<usize> {
        self.const_value(id).and_then(|v| v.try_into().ok())
    }

    pub fn is_zero(&self, id: NodeId) -> bool {
        self.const_value(id).is_some_and(|v| v.is_zero())
    }

    pub fn is_ones(&self, id: NodeId) -> bool {
        self.const_value(id)
            .is_some_and(|v| *v == mask(self.width(id)))
    }

    fn intern(&mut self, node: Node, width: usize) -> NodeId {
        assert!(width > 0, "zero-width node {node:?}");
        if let Some(&id) = self.table.get(&(node.clone(), width)) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(node.clone());
        self.widths.push(width);
        self.table.insert((node, width), id);
        id
    }

    pub fn input(&mut self, name: &str, width: usize) -> NodeId {
        self.intern(Node::Input(name.to_string()), width)
    }

    pub fn end_four_state(&mut self) {
        self.four_state = false;
    }

    pub fn undef(&mut self, width: usize) -> NodeId {
        debug_assert!(self.four_state);
        self.undefs += 1;
        self.intern(Node::Undef(self.undefs), width)
    }

    pub fn high_z(&mut self, width: usize) -> NodeId {
        debug_assert!(self.four_state);
        self.intern(Node::HighZ, width)
    }

    pub fn clean(&mut self, a: NodeId) -> NodeId {
        debug_assert!(self.four_state);
        match self.nodes[a] {
            Node::Const(_) | Node::Clean(_) => a,
            _ => {
                let w = self.width(a);
                self.intern(Node::Clean(a), w)
            }
        }
    }

    pub fn set_segments(&mut self, net: NetId, parts: Vec<(usize, usize, NetId)>) {
        self.segments.insert(net, parts);
    }

    pub fn segments(&self, net: NetId) -> Option<&Vec<(usize, usize, NetId)>> {
        self.segments.get(&net)
    }

    pub fn net(&mut self, net: NetId, width: usize) -> NodeId {
        self.intern(Node::Net(net), width)
    }

    pub fn constant(&mut self, value: BigUint, width: usize) -> NodeId {
        let value = value & mask(width);
        self.intern(Node::Const(value), width)
    }

    pub fn constant_usize(&mut self, value: usize, width: usize) -> NodeId {
        self.constant(BigUint::from(value), width)
    }

    pub fn zero(&mut self, width: usize) -> NodeId {
        self.constant(BigUint::zero(), width)
    }

    pub fn one(&mut self, width: usize) -> NodeId {
        self.constant(BigUint::one(), width)
    }

    pub fn ones(&mut self, width: usize) -> NodeId {
        self.constant(mask(width), width)
    }

    pub fn not(&mut self, a: NodeId) -> NodeId {
        let w = self.width(a);
        if let Some(v) = self.const_value(a) {
            let v = v ^ mask(w);
            return self.constant(v, w);
        }
        if let Node::Not(x) = self.nodes[a]
            && !self.four_state
        {
            return x;
        }
        self.intern(Node::Not(a), w)
    }

    pub fn neg(&mut self, a: NodeId) -> NodeId {
        let w = self.width(a);
        if let Some(v) = self.const_value(a) {
            let v = neg(v, w);
            return self.constant(v, w);
        }
        self.intern(Node::Neg(a), w)
    }

    pub fn bin(&mut self, op: BinOp, a: NodeId, b: NodeId) -> NodeId {
        let w = self.width(a);
        assert_eq!(w, self.width(b), "{op:?} operand width mismatch");
        if let (Some(x), Some(y)) = (self.const_value(a), self.const_value(b)) {
            let v = fold_bin(op, x, y, w);
            return self.constant(v, w);
        }
        match op {
            BinOp::And if self.is_zero(a) => return a,
            BinOp::And if self.is_zero(b) => return b,
            BinOp::Or if self.is_ones(a) => return a,
            BinOp::Or if self.is_ones(b) => return b,
            _ if self.four_state => {}
            BinOp::And => {
                if self.is_ones(b) || a == b {
                    return a;
                }
                if self.is_ones(a) {
                    return b;
                }
            }
            BinOp::Or => {
                if self.is_zero(b) || a == b {
                    return a;
                }
                if self.is_zero(a) {
                    return b;
                }
            }
            BinOp::Xor | BinOp::Add if self.is_zero(a) => return b,
            BinOp::Xor | BinOp::Add | BinOp::Sub | BinOp::Shl | BinOp::LShr | BinOp::AShr
                if self.is_zero(b) =>
            {
                return a;
            }
            _ => {}
        }
        let (a, b) = match op {
            BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Add | BinOp::Mul if b < a => (b, a),
            _ => (a, b),
        };
        self.intern(Node::Bin(op, a, b), w)
    }

    pub fn cmp(&mut self, op: CmpOp, a: NodeId, b: NodeId) -> NodeId {
        let w = self.width(a);
        assert_eq!(w, self.width(b), "{op:?} operand width mismatch");
        if let (Some(x), Some(y)) = (self.const_value(a), self.const_value(b)) {
            let v = fold_cmp(op, x, y, w) as usize;
            return self.constant_usize(v, 1);
        }
        if a == b && !self.four_state {
            let v = matches!(op, CmpOp::Eq | CmpOp::Ule | CmpOp::Sle) as usize;
            return self.constant_usize(v, 1);
        }
        let (a, b) = if op == CmpOp::Eq && b < a {
            (b, a)
        } else {
            (a, b)
        };
        self.intern(Node::Cmp(op, a, b), 1)
    }

    pub fn red(&mut self, op: RedOp, a: NodeId) -> NodeId {
        let w = self.width(a);
        if w == 1 && !self.four_state {
            return a;
        }
        if let Some(v) = self.const_value(a) {
            let r = match op {
                RedOp::And => *v == mask(w),
                RedOp::Or => !v.is_zero(),
                RedOp::Xor => v.count_ones() % 2 == 1,
            };
            return self.constant_usize(r as usize, 1);
        }
        self.intern(Node::Red(op, a), 1)
    }

    pub fn bool_of(&mut self, a: NodeId) -> NodeId {
        self.red(RedOp::Or, a)
    }

    pub fn ite(&mut self, c: NodeId, t: NodeId, e: NodeId) -> NodeId {
        assert_eq!(self.width(c), 1);
        let w = self.width(t);
        assert_eq!(w, self.width(e), "ite arm width mismatch");
        if t == e && (!self.four_state || matches!(self.node(c), Node::Clean(_))) {
            return t;
        }
        if let Some(v) = self.const_value(c) {
            return if v.is_zero() { e } else { t };
        }
        if w == 1 && self.is_ones(t) && self.is_zero(e) && !self.four_state {
            return c;
        }
        if w == 1 && self.is_zero(t) && self.is_ones(e) && !self.four_state {
            return self.not(c);
        }
        self.intern(Node::Ite(c, t, e), w)
    }

    pub fn extract(&mut self, a: NodeId, hi: usize, lo: usize) -> NodeId {
        let w = self.width(a);
        assert!(lo <= hi && hi < w, "extract [{hi}:{lo}] of {w}-bit node");
        if lo == 0 && hi == w - 1 {
            return a;
        }
        let n = hi - lo + 1;
        if let Some(v) = self.const_value(a) {
            let v = (v >> lo) & mask(n);
            return self.constant(v, n);
        }
        match self.nodes[a].clone() {
            Node::Net(net) if self.segments.contains_key(&net) => {
                let parts = self.segments[&net].clone();
                let mut picked = Vec::new();
                for (plo, phi, part) in parts.into_iter().rev() {
                    if lo <= phi && hi >= plo {
                        let p = self.net(part, phi - plo + 1);
                        picked.push(self.extract(p, hi.min(phi) - plo, lo.max(plo) - plo));
                    }
                }
                return self.concat(picked);
            }
            Node::Extract(x, _, l) => return self.extract(x, hi + l, lo + l),
            Node::Zext(x, _) | Node::Sext(x, _) if hi < self.width(x) => {
                return self.extract(x, hi, lo);
            }
            Node::Concat(parts) => {
                let mut picked = Vec::new();
                let mut top = w;
                for p in parts {
                    let pw = self.width(p);
                    let base = top - pw;
                    if lo < top && hi >= base {
                        let h = hi.min(top - 1) - base;
                        let l = lo.max(base) - base;
                        picked.push(self.extract(p, h, l));
                    }
                    top = base;
                }
                return self.concat(picked);
            }
            Node::Ite(c, t, e) => {
                let t = self.extract(t, hi, lo);
                let e = self.extract(e, hi, lo);
                return self.ite(c, t, e);
            }
            Node::Not(x) => {
                let x = self.extract(x, hi, lo);
                return self.not(x);
            }
            Node::Clean(x) => {
                let x = self.extract(x, hi, lo);
                return self.clean(x);
            }
            Node::HighZ => return self.high_z(n),
            Node::Bin(op @ (BinOp::And | BinOp::Or | BinOp::Xor), x, y) => {
                let x = self.extract(x, hi, lo);
                let y = self.extract(y, hi, lo);
                return self.bin(op, x, y);
            }
            _ => {}
        }
        self.intern(Node::Extract(a, hi, lo), n)
    }

    pub fn concat(&mut self, parts: Vec<NodeId>) -> NodeId {
        let mut flat = Vec::new();
        for p in parts {
            match &self.nodes[p] {
                Node::Concat(inner) => flat.extend(inner.iter().copied()),
                _ => flat.push(p),
            }
        }
        if flat.len() == 1 {
            return flat[0];
        }
        let w = flat.iter().map(|&p| self.width(p)).sum();
        if flat.iter().all(|&p| self.const_value(p).is_some()) {
            let mut v = BigUint::zero();
            for &p in &flat {
                v = (v << self.width(p)) | self.const_value(p).unwrap();
            }
            return self.constant(v, w);
        }
        self.intern(Node::Concat(flat), w)
    }

    pub fn resize(&mut self, a: NodeId, width: usize, signed: bool) -> NodeId {
        let w = self.width(a);
        if w == width {
            return a;
        }
        if w > width {
            return self.extract(a, width - 1, 0);
        }
        let n = width - w;
        if let Some(v) = self.const_value(a) {
            let v = if signed && bit(v, w - 1) {
                v | (mask(width) ^ mask(w))
            } else {
                v.clone()
            };
            return self.constant(v, width);
        }
        if signed {
            self.intern(Node::Sext(a, n), width)
        } else {
            self.intern(Node::Zext(a, n), width)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(dag: &mut Dag, v: i64, w: usize) -> NodeId {
        let v = if v < 0 {
            neg(&BigUint::from((-v) as u64), w)
        } else {
            BigUint::from(v as u64)
        };
        dag.constant(v, w)
    }

    #[test]
    fn signed_division_follows_smt_lib() {
        let mut d = Dag::default();
        for (a, b, q, r) in [
            (-7, 2, -3, -1),
            (7, -2, -3, 1),
            (-7, -2, 3, -1),
            (5, 0, -1, 5),
        ] {
            let (x, y) = (c(&mut d, a, 8), c(&mut d, b, 8));
            let (eq, er) = (c(&mut d, q, 8), c(&mut d, r, 8));
            assert_eq!(d.bin(BinOp::SDiv, x, y), eq, "{a} / {b}");
            assert_eq!(d.bin(BinOp::SRem, x, y), er, "{a} % {b}");
        }
    }

    #[test]
    fn shifts_and_extension() {
        let mut d = Dag::default();
        let x = c(&mut d, -128, 8);
        let two = c(&mut d, 2, 8);
        let big = c(&mut d, 9, 8);
        assert_eq!(d.bin(BinOp::AShr, x, two), c(&mut d, -32, 8));
        assert_eq!(d.bin(BinOp::LShr, x, two), c(&mut d, 32, 8));
        assert_eq!(d.bin(BinOp::AShr, x, big), c(&mut d, -1, 8));
        assert_eq!(d.bin(BinOp::Shl, x, big), c(&mut d, 0, 8));
        assert_eq!(d.resize(x, 16, true), c(&mut d, -128, 16));
        assert_eq!(d.resize(x, 16, false), c(&mut d, 128, 16));
    }
}
