use crate::dag::{Dag, Node, NodeId};
use crate::design::{Design, Driver, Net};
use std::collections::HashMap;

pub fn split_nets(d: &mut Design) {
    let original = d.nets.len();
    let mut split = Vec::new();
    for n in 0..original {
        let Driver::Node(driver) = d.nets[n].driver else {
            continue;
        };
        let Node::Concat(parts) = d.dag.node(driver).clone() else {
            continue;
        };
        let mut top = d.nets[n].width;
        let mut segments = Vec::new();
        for p in parts {
            let w = d.dag.width(p);
            let lo = top - w;
            segments.push((lo, top - 1, d.nets.len()));
            d.nets.push(Net {
                name: format!("{}[{}:{lo}]", d.nets[n].name, top - 1),
                width: w,
                driver: Driver::Node(p),
            });
            top = lo;
        }
        segments.reverse();
        d.dag.set_segments(n, segments.clone());
        split.push((n, segments));
    }
    if split.is_empty() {
        return;
    }
    let mut memo = HashMap::new();
    for k in 0..d.nets.len() {
        if let Driver::Node(driver) = d.nets[k].driver {
            let new = rebuild(&mut d.dag, driver, &mut memo);
            d.nets[k].driver = Driver::Node(new);
        }
    }
    for (n, segments) in split {
        let parts = segments
            .iter()
            .rev()
            .map(|&(lo, hi, part)| d.dag.net(part, hi - lo + 1))
            .collect();
        d.nets[n].driver = Driver::Node(d.dag.concat(parts));
    }
}

fn rebuild(dag: &mut Dag, id: NodeId, memo: &mut HashMap<NodeId, NodeId>) -> NodeId {
    if let Some(&n) = memo.get(&id) {
        return n;
    }
    let mut rb = |dag: &mut Dag, x: NodeId| rebuild(dag, x, memo);
    let new = match dag.node(id).clone() {
        Node::Input(_) | Node::Net(_) | Node::Const(_) | Node::Undef(_) | Node::HighZ => id,
        Node::Clean(a) => {
            let a = rb(dag, a);
            dag.clean(a)
        }
        Node::Not(a) => {
            let a = rb(dag, a);
            dag.not(a)
        }
        Node::Neg(a) => {
            let a = rb(dag, a);
            dag.neg(a)
        }
        Node::Bin(op, a, b) => {
            let (a, b) = (rb(dag, a), rb(dag, b));
            dag.bin(op, a, b)
        }
        Node::Cmp(op, a, b) => {
            let (a, b) = (rb(dag, a), rb(dag, b));
            dag.cmp(op, a, b)
        }
        Node::Red(op, a) => {
            let a = rb(dag, a);
            dag.red(op, a)
        }
        Node::Ite(c, t, e) => {
            let (c, t, e) = (rb(dag, c), rb(dag, t), rb(dag, e));
            dag.ite(c, t, e)
        }
        Node::Extract(a, hi, lo) => {
            let a = rb(dag, a);
            dag.extract(a, hi, lo)
        }
        Node::Concat(parts) => {
            let parts = parts.into_iter().map(|p| rb(dag, p)).collect();
            dag.concat(parts)
        }
        Node::Zext(a, _) => {
            let w = dag.width(id);
            let a = rb(dag, a);
            dag.resize(a, w, false)
        }
        Node::Sext(a, _) => {
            let w = dag.width(id);
            let a = rb(dag, a);
            dag.resize(a, w, true)
        }
    };
    memo.insert(id, new);
    new
}
