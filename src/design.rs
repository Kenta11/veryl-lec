use crate::dag::{Dag, NetId, NodeId};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Port {
    pub name: String,
    pub width: usize,
}

#[derive(Clone, Debug)]
pub enum Driver {
    Node(NodeId),
    Undriven(Vec<usize>),
}

#[derive(Clone, Debug)]
pub struct Net {
    pub name: String,
    pub width: usize,
    pub driver: Driver,
}

#[derive(Clone, Debug)]
pub struct Register {
    pub name: String,
    pub width: usize,
    pub clock: String,
    pub reset: String,
    pub next: NetId,
}

impl Register {
    pub fn state_name(&self) -> String {
        state_name(&self.name)
    }
}

pub fn state_name(reg: &str) -> String {
    format!("{reg} (state)")
}

pub struct Design {
    pub module: String,
    pub dag: Dag,
    pub inputs: Vec<Port>,
    pub outputs: Vec<(Port, NetId)>,
    pub nets: Vec<Net>,
    pub registers: Vec<Register>,
    pub masks: Vec<NetId>,
    pub zs: Vec<NetId>,
}
