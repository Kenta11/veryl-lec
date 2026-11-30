use crate::dag::{BinOp, CmpOp, Dag, NetId, NodeId, RedOp, mask};
use crate::design::{Design, Driver, Net, Port, Register, state_name};
use num_traits::Zero;
use std::collections::{BTreeMap, HashMap, HashSet};
use veryl_analyzer::Context;
use veryl_analyzer::ir::{
    self as air, ArrayLiteralItem, CasePattern, Component, Declaration, Expression, Factor,
    ForBound, ForRange, Op, Statement, SystemFunctionKind, TypeKind, VarId, VarIndex, VarKind,
    VarSelect, VarSelectOp,
};
use veryl_analyzer::value::Value;
use veryl_parser::token_range::TokenRange;

#[derive(Debug)]
pub struct LowerError {
    pub token: TokenRange,
    pub msg: String,
}

type R<T> = Result<T, Box<LowerError>>;

fn err<T>(token: &TokenRange, msg: impl Into<String>) -> R<T> {
    Err(Box::new(LowerError {
        token: *token,
        msg: msg.into(),
    }))
}

const OFFSET_WIDTH: usize = 64;

const LOOP_LIMIT: usize = 1 << 16;

#[derive(Clone)]
struct VarInfo {
    name: String,
    kind: VarKind,
    elem_width: usize,
    array: Vec<usize>,
    width: usize,
    r#type: air::Type,
    net: Option<NetId>,
    is_reg: bool,
    value: Vec<Value>,
    unsupported: Option<String>,
}

#[derive(Clone)]
struct Ssa {
    node: NodeId,
    def: Vec<bool>,
    touched: Vec<bool>,
    token: TokenRange,
}

#[derive(Clone)]
struct Env {
    vars: BTreeMap<VarId, Ssa>,
    broken: NodeId,
    nonblocking: bool,
}

struct Slice {
    lo: NodeId,
    width: usize,
    valid: NodeId,
}

struct Shared {
    dag: Dag,
    nets: Vec<(String, usize)>,
    drivers: Vec<Vec<Option<(NodeId, TokenRange)>>>,
    registers: Vec<Register>,
    config: LowerConfig,
}

#[derive(Clone, Copy, Debug)]
pub struct LowerConfig {
    pub reset_high: bool,
    pub reset_sync: bool,
    pub clock_negedge: bool,
}

struct Scope<'m> {
    module: &'m air::Module,
    prefix: String,
    vars: HashMap<VarId, VarInfo>,
    ports: HashSet<VarId>,
    function_vars: HashSet<VarId>,
    bindings: HashMap<VarId, NodeId>,
    is_top: bool,
    loop_vars: HashMap<VarId, (NodeId, air::Type)>,
    ff_assigned: HashMap<usize, Vec<VarId>>,
    ff_reset: Option<NodeId>,
}

struct Lowerer<'a, 'm> {
    c: &'a mut Shared,
    s: Scope<'m>,
}

pub fn lower_module(module: &air::Module, config: LowerConfig) -> Result<Design, Box<LowerError>> {
    let mut shared = Shared {
        dag: Dag::four_state(),
        nets: Vec::new(),
        drivers: Vec::new(),
        registers: Vec::new(),
        config,
    };
    let scope = Scope::new(module, "", HashMap::new(), true, &mut shared);
    let mut l = Lowerer {
        c: &mut shared,
        s: scope,
    };
    l.declarations()?;

    let mut inputs = Vec::new();
    let mut outputs = Vec::new();
    for (path, id) in &module.ports {
        if l.s.function_vars.contains(id) {
            continue;
        }
        let v = l.var(id, &module.token)?.clone();
        let port = Port {
            name: path.to_string(),
            width: v.width,
        };
        match v.kind {
            VarKind::Input => inputs.push(port),
            VarKind::Output if v.is_reg => {
                let state = shared_state_net(&mut l, &v);
                outputs.push((port, state));
            }
            VarKind::Output => outputs.push((port, v.net.unwrap())),
            _ => return err(&module.token, format!("unsupported port `{path}`")),
        }
    }
    inputs.sort_by(|a, b| a.name.cmp(&b.name));
    outputs.sort_by(|a, b| a.0.name.cmp(&b.0.name));

    let nets = (0..shared.nets.len())
        .map(|k| {
            let (name, width) = shared.nets[k].clone();
            let driver = build_driver(&mut shared.dag, &shared.drivers[k]);
            Net {
                name,
                width,
                driver,
            }
        })
        .collect();

    let mut design = Design {
        module: module.name.to_string(),
        dag: shared.dag,
        inputs,
        outputs,
        nets,
        registers: shared.registers,
        masks: Vec::new(),
        zs: Vec::new(),
    };
    crate::netsplit::split_nets(&mut design);
    Ok(design)
}

fn shared_state_net(l: &mut Lowerer, v: &VarInfo) -> NetId {
    let node = l.c.dag.input(&state_name(&v.name), v.width);
    l.c.nets.push((v.name.clone(), v.width));
    l.c.drivers
        .push(vec![Some((node, l.s.module.token)); v.width]);
    l.c.nets.len() - 1
}

fn build_driver(dag: &mut Dag, bits: &[Option<(NodeId, TokenRange)>]) -> Driver {
    let undriven: Vec<usize> = (0..bits.len()).filter(|&b| bits[b].is_none()).collect();
    if !undriven.is_empty() {
        return Driver::Undriven(undriven);
    }
    let node = |b: usize| bits[b].as_ref().unwrap().0;
    let mut parts = Vec::new();
    let mut hi = bits.len() - 1;
    loop {
        let n = node(hi);
        let mut lo = hi;
        while lo > 0 && node(lo - 1) == n {
            lo -= 1;
        }
        parts.push(dag.extract(n, hi, lo));
        if lo == 0 {
            break;
        }
        hi = lo - 1;
    }
    Driver::Node(dag.concat(parts))
}

impl<'m> Scope<'m> {
    fn new(
        module: &'m air::Module,
        prefix: &str,
        bindings: HashMap<VarId, NodeId>,
        is_top: bool,
        shared: &mut Shared,
    ) -> Self {
        let mut ff_assigned = HashMap::new();
        let mut regs = HashSet::new();
        for (k, decl) in module.declarations.iter().enumerate() {
            if let Declaration::Ff(ff) = decl {
                let mut ids = Vec::new();
                for st in &ff.statements {
                    collect_assigned(st, &mut ids);
                }
                ids.sort();
                ids.dedup();
                regs.extend(ids.iter().copied());
                ff_assigned.insert(k, ids);
            }
        }
        let mut vars = HashMap::new();
        let mut ids: Vec<&VarId> = module.variables.keys().collect();
        ids.sort();
        for id in ids {
            let v = &module.variables[id];
            let name = format!("{prefix}{}", v.path);
            let mut unsupported = None;
            let elem_width = match v.r#type.total_width() {
                Some(w) if w > 0 => w,
                _ => {
                    unsupported = Some(format!("width of `{name}` is unknown"));
                    1
                }
            };
            let array: Vec<usize> = match v.r#type.array.iter().copied().collect::<Option<_>>() {
                Some(a) => a,
                None => {
                    unsupported.get_or_insert(format!("size of array `{name}` is unknown"));
                    Vec::new()
                }
            };
            let count: usize = array.iter().product();
            let width = (elem_width * count).max(1);
            let is_reg = regs.contains(id);
            let net = match v.kind {
                VarKind::Output | VarKind::Variable | VarKind::Let => {
                    let net_name = if is_reg {
                        format!("{name} (next)")
                    } else {
                        name.clone()
                    };
                    shared.nets.push((net_name, width));
                    shared.drivers.push(vec![None; width]);
                    Some(shared.nets.len() - 1)
                }
                VarKind::Inout => {
                    unsupported.get_or_insert(format!("inout port `{name}` is not supported"));
                    None
                }
                _ => None,
            };
            vars.insert(
                *id,
                VarInfo {
                    name,
                    kind: v.kind,
                    elem_width,
                    array,
                    width,
                    r#type: v.r#type.clone(),
                    net,
                    is_reg,
                    value: v.value.clone(),
                    unsupported,
                },
            );
        }
        let mut function_vars = HashSet::new();
        for f in module.functions.values() {
            for body in &f.functions {
                function_vars.extend(body.arg_map.values().copied());
                function_vars.extend(body.ret);
            }
        }
        let ports = module
            .ports
            .values()
            .filter(|id| !function_vars.contains(id))
            .copied()
            .collect();
        Scope {
            module,
            prefix: prefix.to_string(),
            vars,
            ports,
            function_vars,
            bindings,
            is_top,
            loop_vars: HashMap::new(),
            ff_assigned,
            ff_reset: None,
        }
    }
}

impl<'a, 'm> Lowerer<'a, 'm> {
    fn dag(&mut self) -> &mut Dag {
        &mut self.c.dag
    }

    fn zero1(&mut self) -> NodeId {
        self.c.dag.zero(1)
    }

    fn new_env(&mut self) -> Env {
        Env {
            vars: BTreeMap::new(),
            broken: self.zero1(),
            nonblocking: false,
        }
    }

    fn var(&self, id: &VarId, token: &TokenRange) -> R<&VarInfo> {
        match self.s.vars.get(id) {
            Some(v) => match &v.unsupported {
                Some(msg) => err(token, msg.clone()),
                None => Ok(v),
            },
            None => err(token, format!("unknown variable {id}")),
        }
    }

    fn declarations(&mut self) -> R<()> {
        let module = self.s.module;
        for (k, decl) in module.declarations.iter().enumerate() {
            match decl {
                Declaration::Comb(comb) => {
                    let mut env = self.new_env();
                    self.stmts(&comb.statements, &mut env)?;
                    self.commit(env)?;
                }
                Declaration::Ff(ff) => self.ff(k, ff)?,
                Declaration::Inst(inst) => self.instance(inst)?,
                Declaration::Initial(_) | Declaration::Final(_) | Declaration::Null => {}
                Declaration::External(x) => {
                    return err(&x.token, "external declarations are not supported");
                }
                Declaration::Unsupported(token) => {
                    return err(token, "unsupported declaration");
                }
            }
        }
        Ok(())
    }

    fn commit(&mut self, env: Env) -> R<()> {
        for (id, ssa) in env.vars {
            let v = self.var(&id, &ssa.token)?.clone();
            let Some(net) = v.net else {
                return err(&ssa.token, format!("cannot assign to `{}`", v.name));
            };
            if v.is_reg {
                return err(
                    &ssa.token,
                    format!("`{}` is assigned both in always_ff and elsewhere", v.name),
                );
            }
            let latch: Vec<usize> = (0..v.width)
                .filter(|&b| ssa.touched[b] && !ssa.def[b])
                .collect();
            if !latch.is_empty() {
                return err(
                    &ssa.token,
                    format!(
                        "`{}` is not assigned on every path (latch) in bits {}",
                        v.name,
                        bit_ranges(&latch)
                    ),
                );
            }
            for b in 0..v.width {
                if !ssa.def[b] {
                    continue;
                }
                if let Some((_, first)) = self.c.drivers[net][b] {
                    let at = format!("{}:{}", first.beg.line, first.beg.column);
                    return err(
                        &ssa.token,
                        format!("`{}`[{b}] is also driven at {at}", v.name),
                    );
                }
                self.c.drivers[net][b] = Some((ssa.node, ssa.token));
            }
        }
        Ok(())
    }

    fn ff(&mut self, k: usize, ff: &air::FfDeclaration) -> R<()> {
        let token = ff
            .statements
            .first()
            .and_then(stmt_token)
            .unwrap_or(self.s.module.token);
        let cfg = self.c.config;

        let clock_name = self.signal_name(&ff.clock.id, &token)?;
        let negedge = match ff.clock.comptime.r#type.kind {
            TypeKind::ClockNegedge => true,
            TypeKind::ClockPosedge => false,
            _ => cfg.clock_negedge,
        };
        let clock = format!(
            "{} {clock_name}",
            if negedge { "negedge" } else { "posedge" }
        );

        let (reset, active) = match &ff.reset {
            None => (String::new(), None),
            Some(r) => {
                let mut env = self.new_env();
                let v = self.var(&r.id, &token)?.clone();
                let node = self.base(&r.id, &token)?;
                let node = if r.index.indices.is_empty() && r.select.is_empty() {
                    node
                } else {
                    let slice = self.slice(&v, &r.index, &r.select, None, &token, &mut env)?;
                    self.extract_slice(node, &slice)
                };
                let node = self.dag().bool_of(node);
                let (high, sync) = match r.comptime.r#type.kind {
                    TypeKind::ResetAsyncHigh => (true, false),
                    TypeKind::ResetAsyncLow => (false, false),
                    TypeKind::ResetSyncHigh => (true, true),
                    TypeKind::ResetSyncLow => (false, true),
                    _ => (cfg.reset_high, cfg.reset_sync),
                };
                let active = if high { node } else { self.dag().not(node) };
                let desc = format!(
                    "{} {} {}",
                    if sync { "sync" } else { "async" },
                    if high { "high" } else { "low" },
                    self.signal_name(&r.id, &token)?
                );
                (desc, Some(active))
            }
        };

        let mut env = self.new_env();
        env.nonblocking = true;
        self.s.ff_reset = active;
        let r = self.stmts(&ff.statements, &mut env);
        self.s.ff_reset = None;
        r?;

        let ids = self.s.ff_assigned.get(&k).cloned().unwrap_or_default();
        for (id, ssa) in &env.vars {
            if !ids.contains(id) {
                let name = &self.var(id, &ssa.token)?.name;
                return err(&ssa.token, format!("unexpected assignment to `{name}`"));
            }
        }
        for id in ids {
            let v = self.var(&id, &token)?.clone();
            let Some(net) = v.net else {
                return err(&token, format!("cannot assign to `{}`", v.name));
            };
            let (node, at) = match env.vars.get(&id) {
                Some(s) => (s.node, s.token),
                None => (self.base(&id, &token)?, token),
            };
            if let Some(Some((_, first))) = self.c.drivers[net].first() {
                let first = format!("{}:{}", first.beg.line, first.beg.column);
                return err(
                    &at,
                    format!("`{}` is also assigned in the always_ff at {first}", v.name),
                );
            }
            self.c.drivers[net].fill(Some((node, at)));
            self.c.registers.push(Register {
                name: v.name.clone(),
                width: v.width,
                clock: clock.clone(),
                reset: reset.clone(),
                next: net,
            });
        }
        Ok(())
    }

    fn signal_name(&mut self, id: &VarId, token: &TokenRange) -> R<String> {
        let node = self.base(id, token)?;
        Ok(match self.c.dag.node(node) {
            crate::dag::Node::Input(name) => name.clone(),
            _ => self.var(id, token)?.name.clone(),
        })
    }

    fn instance(&mut self, inst: &air::InstDeclaration) -> R<()> {
        let child = match inst.component.as_ref() {
            Component::Module(m) => m,
            Component::Interface(_) => return Ok(()),
            Component::SystemVerilog(_) => {
                return err(
                    &inst.token,
                    "instances of SystemVerilog modules are not supported",
                );
            }
        };
        let connected: HashSet<VarId> = inst
            .inputs
            .iter()
            .map(|x| x.id)
            .chain(inst.outputs.iter().map(|x| x.id))
            .collect();
        let mut bound_inputs = Vec::new();
        let mut bound_outputs = Vec::new();
        for b in &inst.interface_bindings {
            if connected.contains(&b.child) {
                continue;
            }
            if !b.index.indices.is_empty() || !b.select.is_empty() {
                return err(&inst.token, "selected interface bindings are not supported");
            }
            match child.variables.get(&b.child).map(|v| v.kind) {
                Some(VarKind::Input) => bound_inputs.push(b),
                Some(VarKind::Output) => bound_outputs.push(b),
                None => {}
                _ => {
                    return err(
                        &inst.token,
                        "direction-free interface members of instances are not supported",
                    );
                }
            }
        }

        let mut env = self.new_env();
        let mut bindings = HashMap::new();
        for b in &bound_inputs {
            let node = self.read_var(&b.parent, &env, &inst.token)?;
            bindings.insert(b.child, node);
        }
        for input in &inst.inputs {
            let Some(w) = child.variables.get(&input.id).and_then(|v| {
                let n: Option<usize> = v.r#type.array.iter().copied().product();
                Some(v.r#type.total_width()? * n?)
            }) else {
                return err(&inst.token, "width of an instance port is unknown");
            };
            let node = self.lower(&input.expr, w, &mut env)?;
            let two_state = child
                .variables
                .get(&input.id)
                .is_some_and(|v| v.r#type.is_2state());
            let node = if two_state {
                self.dag().clean(node)
            } else {
                node
            };
            bindings.insert(input.id, node);
        }

        let mut prefix = String::new();
        for x in &inst.hierarchy {
            prefix.push_str(&format!("{x}."));
        }
        let prefix = format!("{}{prefix}{}.", self.s.prefix, inst.name);
        let scope = Scope::new(child, &prefix, bindings, false, self.c);
        let mut cl = Lowerer {
            c: &mut *self.c,
            s: scope,
        };
        cl.declarations()?;
        let signed = |id: &VarId| child.variables.get(id).is_some_and(|v| v.r#type.signed);
        let mut outs = Vec::new();
        for output in &inst.outputs {
            let value = cl.base(&output.id, &inst.token)?;
            outs.push((output, value, signed(&output.id)));
        }
        let mut bound = Vec::new();
        for b in &bound_outputs {
            let value = cl.base(&b.child, &inst.token)?;
            bound.push((b.parent, value, signed(&b.child)));
        }

        let mut env = self.new_env();
        for (output, value, signed) in outs {
            self.assign_dsts(&output.dst, value, signed, &inst.token, &mut env)?;
        }
        for (parent, value, signed) in bound {
            let pw = self.var(&parent, &inst.token)?.width;
            let lo = self.dag().zero(OFFSET_WIDTH);
            let valid = self.dag().one(1);
            let value = self.dag().resize(value, pw, signed);
            let slice = Slice {
                lo,
                width: pw,
                valid,
            };
            self.write(&parent, slice, value, &inst.token, &mut env)?;
        }
        self.commit(env)
    }

    fn read_var(&mut self, id: &VarId, env: &Env, token: &TokenRange) -> R<NodeId> {
        if let Some((n, _)) = self.s.loop_vars.get(id) {
            return Ok(*n);
        }
        if let Some(s) = env.vars.get(id)
            && !(env.nonblocking && self.s.vars.get(id).is_some_and(|v| v.is_reg))
        {
            return Ok(s.node);
        }
        self.base(id, token)
    }

    fn base(&mut self, id: &VarId, token: &TokenRange) -> R<NodeId> {
        let v = self.var(id, token)?.clone();
        if v.is_reg {
            return Ok(self.dag().input(&state_name(&v.name), v.width));
        }
        if let Some(net) = v.net {
            return Ok(self.dag().net(net, v.width));
        }
        match v.kind {
            VarKind::Input if self.s.ports.contains(id) => {
                if self.s.is_top {
                    let n = self.dag().input(&v.name, v.width);
                    Ok(if v.r#type.is_2state() {
                        self.dag().clean(n)
                    } else {
                        n
                    })
                } else {
                    match self.s.bindings.get(id) {
                        Some(n) => Ok(*n),
                        None => err(token, format!("input `{}` is not connected", v.name)),
                    }
                }
            }
            VarKind::Param | VarKind::Const => {
                if v.value.is_empty() {
                    return err(token, format!("value of `{}` is unknown", v.name));
                }
                let mut parts = Vec::new();
                for value in v.value.iter().rev() {
                    parts.push(self.value_node(value, v.elem_width));
                }
                let n = self.dag().concat(parts);
                Ok(self.dag().resize(n, v.width, false))
            }
            _ => err(token, format!("`{}` is read before it is assigned", v.name)),
        }
    }

    fn ssa(&mut self, id: &VarId, env: &Env, token: &TokenRange) -> R<Ssa> {
        if let Some(s) = env.vars.get(id) {
            return Ok(s.clone());
        }
        let width = self.var(id, token)?.width;
        Ok(Ssa {
            node: self.base(id, token)?,
            def: vec![false; width],
            touched: vec![false; width],
            token: *token,
        })
    }

    fn stmts(&mut self, stmts: &[Statement], env: &mut Env) -> R<()> {
        for s in stmts {
            self.stmt(s, env)?;
        }
        Ok(())
    }

    fn stmt(&mut self, stmt: &Statement, env: &mut Env) -> R<()> {
        match stmt {
            Statement::Assign(a) => {
                if a.hier_dst.is_some() {
                    return err(&a.token, "hierarchical assignment is not supported");
                }
                self.assign(&a.dst, &a.expr, &a.token, env)
            }
            Statement::If(s) => {
                let c = self.cond(&s.cond, env)?;
                let c = self.dag().clean(c);
                self.branches(&[(c, &s.true_side)], &s.false_side, env)
            }
            Statement::Case(s) => {
                let mut arms = Vec::new();
                for arm in &s.arms {
                    let mut c = self.zero1();
                    for p in &arm.patterns {
                        let m = self.case_match(&s.case_target, p, env)?;
                        let m = self.dag().clean(m);
                        c = self.dag().bin(BinOp::Or, c, m);
                    }
                    arms.push((c, &arm.body));
                }
                self.branches(&arms, &s.default, env)
            }
            Statement::For(f) => self.for_loop(f, env),
            Statement::Break => {
                env.broken = self.dag().one(1);
                Ok(())
            }
            Statement::FunctionCall(call) => self.call(call, env).map(|_| ()),
            Statement::SystemFunctionCall(_) | Statement::Null => Ok(()),
            Statement::IfReset(s) => match self.s.ff_reset {
                Some(active) => self.branches(&[(active, &s.true_side)], &s.false_side, env),
                None => err(&s.token, "if_reset needs an always_ff with a reset"),
            },
            Statement::TbMethodCall(_) => err(&self.s.module.token, "testbench statement"),
            Statement::Unsupported(token) => err(token, "unsupported statement"),
        }
    }

    fn branches(
        &mut self,
        arms: &[(NodeId, &Vec<Statement>)],
        default: &[Statement],
        env: &mut Env,
    ) -> R<()> {
        let Some(((c, body), rest)) = arms.split_first() else {
            return self.stmts(default, env);
        };
        let c = *c;
        if let Some(v) = self.c.dag.const_value(c) {
            return if v.bit(0) {
                self.stmts(body, env)
            } else {
                self.branches(rest, default, env)
            };
        }
        let mut t = env.clone();
        self.stmts(body, &mut t)?;
        let mut e = env.clone();
        self.branches(rest, default, &mut e)?;

        let mut keys: Vec<VarId> = t.vars.keys().chain(e.vars.keys()).copied().collect();
        keys.sort();
        keys.dedup();
        for id in keys {
            let ts = t.vars.get(&id).cloned();
            let es = e.vars.get(&id).cloned();
            let token = ts.as_ref().or(es.as_ref()).unwrap().token;
            let ts = match ts {
                Some(s) => s,
                None => self.ssa(&id, env, &token)?,
            };
            let es = match es {
                Some(s) => s,
                None => self.ssa(&id, env, &token)?,
            };
            let node = self.dag().ite(c, ts.node, es.node);
            let def = ts.def.iter().zip(&es.def).map(|(a, b)| *a && *b).collect();
            let touched = ts
                .touched
                .iter()
                .zip(&es.touched)
                .map(|(a, b)| *a || *b)
                .collect();
            env.vars.insert(
                id,
                Ssa {
                    node,
                    def,
                    touched,
                    token,
                },
            );
        }
        env.broken = self.dag().ite(c, t.broken, e.broken);
        Ok(())
    }

    fn for_loop(&mut self, f: &air::ForStatement, env: &mut Env) -> R<()> {
        let bound = |b: &ForBound| -> R<usize> {
            match b.eval_value(&mut Context::default()) {
                Some(v) => Ok(v),
                None => err(&f.token, "loop bounds must be constant"),
            }
        };
        let (start, end) = f.range.bounds();
        let (start, end) = (bound(start)?, bound(end)?);
        let mut values = Vec::new();
        let push = |values: &mut Vec<usize>, v: usize| -> R<()> {
            if values.len() >= LOOP_LIMIT {
                return err(&f.token, "too many loop iterations");
            }
            values.push(v);
            Ok(())
        };
        match &f.range {
            ForRange::Forward {
                inclusive, step, ..
            }
            | ForRange::Reverse {
                inclusive, step, ..
            } => {
                let step = (*step).max(1);
                let mut i = start;
                while if *inclusive { i <= end } else { i < end } {
                    push(&mut values, i)?;
                    i += step;
                }
                if matches!(f.range, ForRange::Reverse { .. }) {
                    values.reverse();
                }
            }
            ForRange::Stepped {
                inclusive,
                step,
                op,
                ..
            } => {
                let mut i = start;
                while if *inclusive { i <= end } else { i < end } {
                    push(&mut values, i)?;
                    let next = match op {
                        Op::Add => i.checked_add(*step),
                        Op::Sub => i.checked_sub(*step),
                        Op::Mul => i.checked_mul(*step),
                        Op::Div => i.checked_div(*step),
                        Op::LogicShiftL | Op::ArithShiftL => i.checked_shl(*step as u32),
                        Op::LogicShiftR | Op::ArithShiftR => i.checked_shr(*step as u32),
                        _ => return err(&f.token, "unsupported loop step"),
                    };
                    match next {
                        Some(n) if n != i => i = n,
                        _ => break,
                    }
                }
            }
        }

        let width = f.var_type.total_width().unwrap_or(32).max(1);
        let outer = env.broken;
        for v in values {
            let node = self.dag().constant_usize(v, width);
            self.s
                .loop_vars
                .insert(f.var_id, (node, f.var_type.clone()));
            let r = self.stmts(&f.body, env);
            if r.is_err() {
                self.s.loop_vars.remove(&f.var_id);
                return r;
            }
            if self.c.dag.is_ones(env.broken) {
                break;
            }
        }
        self.s.loop_vars.remove(&f.var_id);
        env.broken = outer;
        Ok(())
    }

    fn call(&mut self, call: &air::FunctionCall, env: &mut Env) -> R<Option<NodeId>> {
        let token = call.comptime.token;
        let module = self.s.module;
        let Some(func) = module.functions.get(&call.id) else {
            return err(&token, "function body not found");
        };
        let Some(body) = func.get_function(call.index.as_deref().unwrap_or(&[])) else {
            return err(&token, "function body not found");
        };

        let mut inner = env.clone();
        inner.broken = self.zero1();
        inner.nonblocking = false;
        if let Some(ret) = body.ret {
            let w = self.var(&ret, &token)?.width;
            let node = self.dag().undef(w);
            inner.vars.insert(
                ret,
                Ssa {
                    node,
                    def: vec![false; w],
                    touched: vec![false; w],
                    token,
                },
            );
        }
        for (path, expr) in &call.inputs {
            let Some(arg) = body.arg_map.get(path) else {
                return err(&token, format!("unknown argument `{path}`"));
            };
            let w = self.var(arg, &token)?.width;
            let node = self.lower(expr, w, env)?;
            inner.vars.insert(
                *arg,
                Ssa {
                    node,
                    def: vec![true; w],
                    touched: vec![true; w],
                    token,
                },
            );
        }
        self.stmts(&body.statements, &mut inner)?;

        for (path, dsts) in &call.outputs {
            let Some(arg) = body.arg_map.get(path) else {
                return err(&token, format!("unknown argument `{path}`"));
            };
            let value = match inner.vars.get(arg) {
                Some(s) => s.node,
                None => return err(&token, format!("output `{path}` is not assigned")),
            };
            self.assign_dsts(dsts, value, false, &token, env)?;
        }

        let Some(ret) = body.ret else {
            return Ok(None);
        };
        let value = match inner.vars.get(&ret) {
            Some(s) => s.node,
            None => return err(&token, "the function does not return a value"),
        };
        Ok(Some(value))
    }

    fn assign(
        &mut self,
        dsts: &[air::AssignDestination],
        expr: &Expression,
        token: &TokenRange,
        env: &mut Env,
    ) -> R<()> {
        let mut total = 0;
        for dst in dsts {
            total += self.dst_slice(dst, env)?.width;
        }
        let w = total.max(self_width(expr));
        let rhs = self.lower(expr, w, env)?;
        let rhs = self.dag().resize(rhs, total.max(1), false);
        self.assign_dsts(dsts, rhs, false, token, env)
    }

    fn assign_dsts(
        &mut self,
        dsts: &[air::AssignDestination],
        value: NodeId,
        signed: bool,
        token: &TokenRange,
        env: &mut Env,
    ) -> R<()> {
        let mut slices = Vec::new();
        let mut total = 0;
        for dst in dsts {
            let slice = self.dst_slice(dst, env)?;
            total += slice.width;
            slices.push((dst, slice));
        }
        if total == 0 {
            return Ok(());
        }
        let value = self.dag().resize(value, total, signed);
        let mut offset = total;
        for (dst, slice) in slices {
            let part = self.dag().extract(value, offset - 1, offset - slice.width);
            offset -= slice.width;
            self.write(&dst.id, slice, part, token, env)?;
        }
        Ok(())
    }

    fn dst_slice(&mut self, dst: &air::AssignDestination, env: &mut Env) -> R<Slice> {
        let v = self.var(&dst.id, &dst.token)?.clone();
        if v.net.is_none() {
            return err(&dst.token, format!("cannot assign to `{}`", v.name));
        }
        self.slice(
            &v,
            &dst.index,
            &dst.select,
            dst.comptime.part_select.as_ref(),
            &dst.token,
            env,
        )
    }

    fn write(
        &mut self,
        id: &VarId,
        slice: Slice,
        part: NodeId,
        token: &TokenRange,
        env: &mut Env,
    ) -> R<()> {
        let v = self.var(id, token)?;
        let (width, two_state) = (v.width, v.r#type.is_2state());
        let part = if two_state {
            self.dag().clean(part)
        } else {
            part
        };
        let mut s = self.ssa(id, env, token)?;
        if !env.vars.contains_key(id) {
            s.token = *token;
        }
        let old = s.node;
        let guard = env.broken;
        let always = self.c.dag.is_zero(guard) && self.c.dag.is_ones(slice.valid);
        let lo = self.c.dag.const_usize(slice.lo);
        let new = match lo {
            Some(lo) if lo + slice.width <= width => {
                let hi = lo + slice.width - 1;
                let mut parts = Vec::new();
                if hi + 1 < width {
                    parts.push(self.dag().extract(old, width - 1, hi + 1));
                }
                parts.push(part);
                if lo > 0 {
                    parts.push(self.dag().extract(old, lo - 1, 0));
                }
                if always {
                    s.def[lo..=hi].fill(true);
                }
                s.touched[lo..=hi].fill(true);
                self.dag().concat(parts)
            }
            Some(_) => return err(token, "assignment is out of range"),
            None => {
                let w = width.max(OFFSET_WIDTH);
                let ones = self.dag().ones(slice.width);
                let m = self.dag().resize(ones, w, false);
                let lo = self.dag().resize(slice.lo, w, false);
                let m = self.dag().bin(BinOp::Shl, m, lo);
                let m = self.dag().resize(m, width, false);
                let v = self.dag().resize(part, w, false);
                let v = self.dag().bin(BinOp::Shl, v, lo);
                let v = self.dag().resize(v, width, false);
                let keep = self.dag().not(m);
                let kept = self.dag().bin(BinOp::And, old, keep);
                let v = self.dag().bin(BinOp::And, v, m);
                s.touched = vec![true; width];
                self.dag().bin(BinOp::Or, kept, v)
            }
        };
        let new = self.dag().ite(slice.valid, new, old);
        s.node = self.dag().ite(guard, old, new);
        env.vars.insert(*id, s);
        Ok(())
    }

    fn slice(
        &mut self,
        v: &VarInfo,
        index: &VarIndex,
        select: &VarSelect,
        part_select: Option<&air::PartSelectPath>,
        token: &TokenRange,
        env: &mut Env,
    ) -> R<Slice> {
        let ow = OFFSET_WIDTH;
        let mut lo = self.dag().zero(ow);
        let mut valid = self.dag().one(1);
        let mut width = v.width;

        if !index.indices.is_empty() || index.is_range() {
            if index.is_range() {
                return err(token, "array slices are not supported yet");
            }
            let n = index.indices.len();
            if n > v.array.len() {
                return err(token, "too many array indices");
            }
            let sub: usize = v.array[n..].iter().product::<usize>() * v.elem_width;
            for (k, idx) in index.indices.iter().enumerate() {
                let stride: usize = v.array[k + 1..n].iter().product::<usize>() * sub;
                let x = self.lower(idx, self_width(idx), env)?;
                let x = self.dag().resize(x, ow, false);
                let size = self.dag().constant_usize(v.array[k], ow);
                let ok = self.dag().cmp(CmpOp::Ult, x, size);
                valid = self.dag().bin(BinOp::And, valid, ok);
                let s = self.dag().constant_usize(stride, ow);
                let off = self.dag().bin(BinOp::Mul, x, s);
                lo = self.dag().bin(BinOp::Add, lo, off);
            }
            width = sub;
        }

        if !select.is_empty() {
            let (off, w, ok) = self.select_bits(&v.r#type, v.elem_width, select, token, env)?;
            lo = self.dag().bin(BinOp::Add, lo, off);
            valid = self.dag().bin(BinOp::And, valid, ok);
            width = w;
        } else if let Some(ps) = part_select {
            let off: usize = ps.part_select.iter().map(|p| p.pos).sum();
            let Some(w) = ps.part_select.last().and_then(|p| p.r#type.total_width()) else {
                return err(token, "width of a member is unknown");
            };
            let off = self.dag().constant_usize(off, ow);
            lo = self.dag().bin(BinOp::Add, lo, off);
            width = w;
        }
        if width == 0 {
            return err(token, "empty select");
        }
        Ok(Slice { lo, width, valid })
    }

    fn select_bits(
        &mut self,
        ty: &air::Type,
        storage: usize,
        select: &VarSelect,
        token: &TokenRange,
        env: &mut Env,
    ) -> R<(NodeId, usize, NodeId)> {
        let ow = OFFSET_WIDTH;
        let (shape, elem): (Vec<usize>, usize) = if ty.is_struct_union() {
            (vec![storage], 1)
        } else {
            let shape: Option<Vec<usize>> = ty.width().iter().copied().collect();
            let Some(shape) = shape else {
                return err(token, "width of a select is unknown");
            };
            let elem = ty.kind.width().unwrap_or(1).max(1);
            if shape.is_empty() {
                (vec![storage], 1)
            } else {
                (shape, elem)
            }
        };
        let dim = select.0.len();
        if dim > shape.len() {
            return err(token, "too many selects");
        }
        let skip = shape.len() - dim;
        let inner: usize = elem * shape[shape.len() - skip..].iter().product::<usize>();

        let last = &select.0[dim - 1];
        let x = self.lower(last, self_width(last), env)?;
        let x = self.dag().resize(x, ow, false);
        let mut valid = self.dag().one(1);
        let (lo_elem, count) = match &select.1 {
            None => {
                let size = self.dag().constant_usize(shape[shape.len() - skip - 1], ow);
                valid = self.dag().cmp(CmpOp::Ult, x, size);
                (x, 1)
            }
            Some((op, y)) => {
                let yn = self.lower(y, self_width(y), env)?;
                let yn = self.dag().resize(yn, ow, false);
                let Some(yc) = self.c.dag.const_usize(yn) else {
                    return err(token, "the width of a part select must be constant");
                };
                match op {
                    VarSelectOp::Colon => {
                        let Some(xc) = self.c.dag.const_usize(x) else {
                            return err(token, "both bounds of a range must be constant");
                        };
                        let (hi, lo) = (xc.max(yc), xc.min(yc));
                        (self.dag().constant_usize(lo, ow), hi - lo + 1)
                    }
                    VarSelectOp::PlusColon => (x, yc),
                    VarSelectOp::MinusColon => {
                        let d = self.dag().constant_usize(yc.saturating_sub(1), ow);
                        (self.dag().bin(BinOp::Sub, x, d), yc)
                    }
                    VarSelectOp::Step => (self.dag().bin(BinOp::Mul, x, yn), yc),
                }
            }
        };
        let inner_c = self.dag().constant_usize(inner, ow);
        let mut lo = self.dag().bin(BinOp::Mul, lo_elem, inner_c);
        let mut base = inner;
        for (j, d) in (0..dim - 1).rev().zip((0..shape.len() - skip).rev()) {
            base *= shape[d];
            let xj = &select.0[j];
            let xn = self.lower(xj, self_width(xj), env)?;
            let xn = self.dag().resize(xn, ow, false);
            let size = self.dag().constant_usize(shape[j], ow);
            let ok = self.dag().cmp(CmpOp::Ult, xn, size);
            valid = self.dag().bin(BinOp::And, valid, ok);
            let b = self.dag().constant_usize(base, ow);
            let off = self.dag().bin(BinOp::Mul, xn, b);
            lo = self.dag().bin(BinOp::Add, lo, off);
        }
        Ok((lo, count * inner, valid))
    }

    fn extract_slice(&mut self, node: NodeId, slice: &Slice) -> NodeId {
        let w = self.c.dag.width(node);
        let value = match self.c.dag.const_usize(slice.lo) {
            Some(lo) if lo + slice.width <= w => self.dag().extract(node, lo + slice.width - 1, lo),
            _ => {
                let above = self.dag().undef(slice.width);
                let ext = self.dag().concat(vec![above, node]);
                let sw = (w + slice.width).max(OFFSET_WIDTH);
                let n = self.dag().resize(ext, sw, false);
                let lo = self.dag().resize(slice.lo, sw, false);
                let r = self.dag().bin(BinOp::LShr, n, lo);
                let r = self.dag().resize(r, slice.width, false);
                let size = self.dag().constant_usize(w, sw);
                let inside = self.dag().cmp(CmpOp::Ult, lo, size);
                let out = self.dag().undef(slice.width);
                self.dag().ite(inside, r, out)
            }
        };
        let out = self.dag().undef(slice.width);
        self.dag().ite(slice.valid, value, out)
    }

    fn cond(&mut self, e: &Expression, env: &mut Env) -> R<NodeId> {
        let n = self.lower(e, self_width(e), env)?;
        Ok(self.dag().bool_of(n))
    }

    fn case_match(&mut self, target: &Expression, p: &CasePattern, env: &mut Env) -> R<NodeId> {
        match p {
            CasePattern::Eq(pat) => {
                let w = type_width(target).max(type_width(pat)).max(1);
                if let Some(m) = self.wildcard(target, pat, w, env)? {
                    return Ok(m);
                }
                let t = self.lower(target, w, env)?;
                let v = self.lower(pat, w, env)?;
                Ok(self.dag().cmp(CmpOp::Eq, t, v))
            }
            CasePattern::Range { lo, hi, inclusive } => {
                let w = type_width(target)
                    .max(type_width(lo))
                    .max(type_width(hi))
                    .max(1);
                let signed = is_signed(target) && is_signed(lo) && is_signed(hi);
                let (le, lt) = if signed {
                    (CmpOp::Sle, CmpOp::Slt)
                } else {
                    (CmpOp::Ule, CmpOp::Ult)
                };
                let t = self.lower(target, w, env)?;
                let l = self.lower(lo, w, env)?;
                let h = self.lower(hi, w, env)?;
                let a = self.dag().cmp(le, l, t);
                let b = self.dag().cmp(if *inclusive { le } else { lt }, t, h);
                Ok(self.dag().bin(BinOp::And, a, b))
            }
        }
    }

    fn wildcard(
        &mut self,
        x: &Expression,
        pat: &Expression,
        w: usize,
        env: &mut Env,
    ) -> R<Option<NodeId>> {
        let Some(value) = literal_value(pat) else {
            return Ok(None);
        };
        if !value.is_xz() {
            return Ok(None);
        }
        let all = mask(w);
        let care = &all ^ (value.mask_xz().into_owned() & &all);
        let care = self.dag().constant(care, w);
        let pattern = self.dag().constant(value.payload().into_owned(), w);
        let pattern = self.dag().bin(BinOp::And, pattern, care);
        let xs = self.lower(x, w, env)?;
        let xs = self.dag().bin(BinOp::And, xs, care);
        Ok(Some(self.dag().cmp(CmpOp::Eq, xs, pattern)))
    }

    fn value_node(&mut self, value: &Value, width: usize) -> NodeId {
        let width = width.max(1);
        let value = value.expand(width, false);
        let payload = value.payload().into_owned() & mask(width);
        let xz = value.mask_xz().into_owned() & mask(width);
        if xz.is_zero() {
            return self.dag().constant(payload, width);
        }
        let kind = |b: usize| match (xz.bit(b as u64), payload.bit(b as u64)) {
            (false, _) => 0,
            (true, false) => 1,
            (true, true) => 2,
        };
        let mut parts = Vec::new();
        let mut hi = width;
        while hi > 0 {
            let k = kind(hi - 1);
            let mut lo = hi - 1;
            while lo > 0 && kind(lo - 1) == k {
                lo -= 1;
            }
            let w = hi - lo;
            parts.push(match k {
                0 => self.dag().constant((&payload >> lo) & mask(w), w),
                1 => self.dag().undef(w),
                _ => self.dag().high_z(w),
            });
            hi = lo;
        }
        self.dag().concat(parts)
    }

    fn lower(&mut self, e: &Expression, width: usize, env: &mut Env) -> R<NodeId> {
        let width = width.max(1);
        let ct = e.comptime();
        if let Some(value) = const_value(e) {
            let w = if value.width() == 0 {
                width
            } else {
                ct.r#type
                    .total_width()
                    .unwrap_or(0)
                    .max(value.width())
                    .max(1)
            };
            let n = self.value_node(&value, w);
            return Ok(self
                .dag()
                .resize(n, width, value.signed() && ct.expr_context.signed));
        }
        let raw = self.raw(e, width, env)?;
        Ok(self.dag().resize(raw, width, ct.expr_context.signed))
    }

    fn raw(&mut self, e: &Expression, w: usize, env: &mut Env) -> R<NodeId> {
        match e {
            Expression::Term(f) => self.factor(f, w, env),
            Expression::Unary(op, x, ct) => self.unary(*op, x, w, env, &ct.token),
            Expression::Binary(x, Op::As, _, ct) => {
                let Some(cast) = ct.r#type.total_width() else {
                    return err(&ct.token, "cast target width is unknown");
                };
                let operand = x.comptime().r#type.total_width().unwrap_or(cast);
                let n = self.lower(x, cast.max(operand), env)?;
                Ok(self.dag().resize(n, cast, x.comptime().r#type.signed))
            }
            Expression::Binary(x, op, y, ct) => self.binary(x, *op, y, w, ct, env),
            Expression::Ternary(c, a, b, _) => {
                let c = self.cond(c, env)?;
                let a = self.lower(a, w, env)?;
                let b = self.lower(b, w, env)?;
                Ok(self.dag().ite(c, a, b))
            }
            Expression::Concatenation(items, ct) => {
                let mut parts = Vec::new();
                for (item, repeat) in items {
                    let Some(iw) = item.comptime().r#type.total_width() else {
                        return err(&ct.token, "concatenation item width is unknown");
                    };
                    let count = match repeat {
                        None => 1,
                        Some(r) => {
                            let n = self.lower(r, self_width(r), env)?;
                            match self.c.dag.const_usize(n) {
                                Some(c) => c,
                                None => return err(&ct.token, "repeat count is not constant"),
                            }
                        }
                    };
                    if iw == 0 || count == 0 {
                        continue;
                    }
                    let n = self.lower(item, iw, env)?;
                    parts.extend(std::iter::repeat_n(n, count));
                }
                if parts.is_empty() {
                    return err(&ct.token, "empty concatenation");
                }
                Ok(self.dag().concat(parts))
            }
            Expression::ArrayLiteral(items, ct) => {
                let (Some(ew), Some(count)) = (ct.r#type.total_width(), ct.r#type.total_array())
                else {
                    return err(&ct.token, "array literal shape is unknown");
                };
                let mut elems = Vec::new();
                let mut default = None;
                for item in items {
                    match item {
                        ArrayLiteralItem::Value(x, repeat) => {
                            let n = self.lower(x, ew, env)?;
                            let times = match repeat {
                                None => 1,
                                Some(r) => {
                                    let rn = self.lower(r, self_width(r), env)?;
                                    match self.c.dag.const_usize(rn) {
                                        Some(c) => c,
                                        None => {
                                            return err(&ct.token, "repeat count is not constant");
                                        }
                                    }
                                }
                            };
                            elems.extend(std::iter::repeat_n(n, times));
                        }
                        ArrayLiteralItem::Defaul(x) => default = Some(self.lower(x, ew, env)?),
                    }
                }
                while elems.len() < count {
                    match default {
                        Some(d) => elems.push(d),
                        None => return err(&ct.token, "array literal is too short"),
                    }
                }
                elems.truncate(count);
                elems.reverse();
                Ok(self.dag().concat(elems))
            }
            Expression::StructConstructor(ty, fields, ct) => {
                let TypeKind::Struct(st) = &ty.kind else {
                    return err(&ct.token, "constructor of a non-struct type");
                };
                let mut parts = Vec::new();
                for m in &st.members {
                    let Some(mw) = m.r#type.total_width() else {
                        return err(&ct.token, "member width is unknown");
                    };
                    let Some((_, x)) = fields.iter().find(|(n, _)| *n == m.name) else {
                        return err(&ct.token, format!("member `{}` is missing", m.name));
                    };
                    parts.push(self.lower(x, mw, env)?);
                }
                Ok(self.dag().concat(parts))
            }
        }
    }

    fn unary(
        &mut self,
        op: Op,
        x: &Expression,
        w: usize,
        env: &mut Env,
        token: &TokenRange,
    ) -> R<NodeId> {
        let red = |l: &mut Self, env: &mut Env, rop: RedOp, invert: bool| -> R<NodeId> {
            let n = l.lower(x, ctx_width(x), env)?;
            let r = l.dag().red(rop, n);
            Ok(if invert { l.dag().not(r) } else { r })
        };
        match op {
            Op::BitNot => {
                let n = self.lower(x, w, env)?;
                Ok(self.dag().not(n))
            }
            Op::LogicNot => {
                let n = self.cond(x, env)?;
                Ok(self.dag().not(n))
            }
            Op::BitAnd => red(self, env, RedOp::And, false),
            Op::BitOr => red(self, env, RedOp::Or, false),
            Op::BitXor => red(self, env, RedOp::Xor, false),
            Op::BitNand => red(self, env, RedOp::And, true),
            Op::BitNor => red(self, env, RedOp::Or, true),
            Op::BitXnor => red(self, env, RedOp::Xor, true),
            Op::Add => self.lower(x, w, env),
            Op::Sub => {
                let n = self.lower(x, w, env)?;
                Ok(self.dag().neg(n))
            }
            _ => err(token, format!("unsupported unary operator {op:?}")),
        }
    }

    fn binary(
        &mut self,
        x: &Expression,
        op: Op,
        y: &Expression,
        w: usize,
        ct: &air::Comptime,
        env: &mut Env,
    ) -> R<NodeId> {
        let signed = ct.expr_context.signed;
        let arith = |l: &mut Self, env: &mut Env, bop: BinOp| -> R<NodeId> {
            let a = l.lower(x, w, env)?;
            let b = l.lower(y, w, env)?;
            Ok(l.dag().bin(bop, a, b))
        };
        match op {
            Op::BitAnd => arith(self, env, BinOp::And),
            Op::BitOr => arith(self, env, BinOp::Or),
            Op::BitXor => arith(self, env, BinOp::Xor),
            Op::BitXnor => {
                let n = arith(self, env, BinOp::Xor)?;
                Ok(self.dag().not(n))
            }
            Op::Add => arith(self, env, BinOp::Add),
            Op::Sub => arith(self, env, BinOp::Sub),
            Op::Mul => arith(self, env, BinOp::Mul),
            Op::Div | Op::Rem => {
                let a = self.lower(x, w, env)?;
                let b = self.lower(y, w, env)?;
                let bop = match (op, signed) {
                    (Op::Div, false) => BinOp::UDiv,
                    (Op::Div, true) => BinOp::SDiv,
                    (_, false) => BinOp::URem,
                    (_, true) => BinOp::SRem,
                };
                let q = self.dag().bin(bop, a, b);
                let zero = self.dag().zero(w);
                let by_zero = self.dag().cmp(CmpOp::Eq, b, zero);
                let u = self.dag().undef(w);
                Ok(self.dag().ite(by_zero, u, q))
            }
            Op::Pow => {
                let base = self.lower(x, w, env)?;
                if self.c.dag.const_usize(base) != Some(2) {
                    return err(
                        &ct.token,
                        "`**` with a non-constant operand is only supported as `2 ** n`",
                    );
                }
                let n = self.lower(y, self_width(y), env)?;
                let sw = w.max(self.c.dag.width(n));
                let one = self.dag().one(sw);
                let n = self.dag().resize(n, sw, false);
                let r = self.dag().bin(BinOp::Shl, one, n);
                Ok(self.dag().resize(r, w, false))
            }
            Op::LogicAnd | Op::LogicOr => {
                let a = self.cond(x, env)?;
                let b = self.cond(y, env)?;
                let bop = if op == Op::LogicAnd {
                    BinOp::And
                } else {
                    BinOp::Or
                };
                Ok(self.dag().bin(bop, a, b))
            }
            Op::Eq | Op::Ne | Op::EqWildcard | Op::NeWildcard => {
                let cw = type_width(x).max(type_width(y)).max(1);
                let wild = if matches!(op, Op::EqWildcard | Op::NeWildcard) {
                    self.wildcard(x, y, cw, env)?
                } else {
                    None
                };
                let eq = match wild {
                    Some(m) => m,
                    None => {
                        let a = self.lower(x, cw, env)?;
                        let b = self.lower(y, cw, env)?;
                        self.dag().cmp(CmpOp::Eq, a, b)
                    }
                };
                Ok(if matches!(op, Op::Ne | Op::NeWildcard) {
                    self.dag().not(eq)
                } else {
                    eq
                })
            }
            Op::Less | Op::LessEq | Op::Greater | Op::GreaterEq => {
                let cw = type_width(x).max(type_width(y)).max(1);
                let s = is_signed(x) && is_signed(y);
                let a = self.lower(x, cw, env)?;
                let b = self.lower(y, cw, env)?;
                let (lt, le) = if s {
                    (CmpOp::Slt, CmpOp::Sle)
                } else {
                    (CmpOp::Ult, CmpOp::Ule)
                };
                Ok(match op {
                    Op::Less => self.dag().cmp(lt, a, b),
                    Op::LessEq => self.dag().cmp(le, a, b),
                    Op::Greater => self.dag().cmp(lt, b, a),
                    _ => self.dag().cmp(le, b, a),
                })
            }
            Op::LogicShiftL | Op::ArithShiftL | Op::LogicShiftR | Op::ArithShiftR => {
                let arith_right = op == Op::ArithShiftR && signed;
                let a = self.lower(x, w, env)?;
                let amount = self.lower(y, self_width(y), env)?;
                let sw = w.max(self.c.dag.width(amount));
                let a = self.dag().resize(a, sw, arith_right);
                let amount = self.dag().resize(amount, sw, false);
                let bop = match op {
                    Op::LogicShiftL | Op::ArithShiftL => BinOp::Shl,
                    _ if arith_right => BinOp::AShr,
                    _ => BinOp::LShr,
                };
                let r = self.dag().bin(bop, a, amount);
                Ok(self.dag().resize(r, w, false))
            }
            _ => err(&ct.token, format!("unsupported binary operator {op:?}")),
        }
    }

    fn factor(&mut self, f: &Factor, w: usize, env: &mut Env) -> R<NodeId> {
        match f {
            Factor::Variable(id, index, select, ct) => {
                let node = self.read_var(id, env, &ct.token)?;
                if index.indices.is_empty()
                    && !index.is_range()
                    && select.is_empty()
                    && ct.part_select.is_none()
                {
                    return Ok(node);
                }
                let v = match self.s.loop_vars.get(id) {
                    Some((n, ty)) => VarInfo {
                        name: "loop variable".into(),
                        kind: VarKind::Const,
                        elem_width: self.c.dag.width(*n),
                        array: Vec::new(),
                        width: self.c.dag.width(*n),
                        r#type: ty.clone(),
                        net: None,
                        is_reg: false,
                        value: Vec::new(),
                        unsupported: None,
                    },
                    None => self.var(id, &ct.token)?.clone(),
                };
                let slice =
                    self.slice(&v, index, select, ct.part_select.as_ref(), &ct.token, env)?;
                Ok(self.extract_slice(node, &slice))
            }
            Factor::Value(ct) => match ct.get_value() {
                Ok(value) => {
                    let w = match value.width() {
                        0 => w,
                        _ => ct.r#type.total_width().unwrap_or(0).max(value.width()),
                    };
                    let value = value.clone();
                    Ok(self.value_node(&value, w))
                }
                Err(_) => err(&ct.token, "non-numeric value"),
            },
            Factor::SystemFunctionCall(call) => match &call.kind {
                SystemFunctionKind::Signed(x) | SystemFunctionKind::Unsigned(x) => {
                    self.lower(&x.0, self_width(&x.0), env)
                }
                SystemFunctionKind::Onehot(x) => {
                    let n = self.lower(&x.0, self_width(&x.0), env)?;
                    let w = self.c.dag.width(n);
                    let one = self.dag().one(w);
                    let m = self.dag().bin(BinOp::Sub, n, one);
                    let and = self.dag().bin(BinOp::And, n, m);
                    let zero = self.dag().zero(w);
                    let single = self.dag().cmp(CmpOp::Eq, and, zero);
                    let nonzero = self.dag().bool_of(n);
                    Ok(self.dag().bin(BinOp::And, single, nonzero))
                }
                _ => err(&call.comptime.token, "unsupported system function"),
            },
            Factor::FunctionCall(call) => match self.call(call, env)? {
                Some(n) => Ok(n),
                None => err(&call.comptime.token, "the function does not return a value"),
            },
            Factor::Anonymous(ct) => {
                let w = ct.r#type.total_width().unwrap_or(1).max(1);
                Ok(self.dag().zero(w))
            }
            Factor::ResetValue(..) => err(&f.comptime().token, "reset values are not supported"),
            Factor::HierVariable(_) | Factor::Unknown(_) => {
                err(&f.comptime().token, "unsupported expression")
            }
        }
    }
}

fn literal_value(e: &Expression) -> Option<Value> {
    if let Expression::Term(f) = e
        && let Factor::Value(ct) = f.as_ref()
    {
        return ct.get_value().ok().cloned();
    }
    None
}

fn const_value(e: &Expression) -> Option<Value> {
    if let Some(v) = literal_value(e) {
        return Some(v);
    }
    let ct = e.comptime();
    if !ct.is_const {
        return None;
    }
    e.eval_value(&mut Context::default()).filter(|v| !v.is_xz())
}

fn stmt_token(s: &Statement) -> Option<TokenRange> {
    match s {
        Statement::Assign(a) => Some(a.token),
        Statement::If(x) => Some(x.token),
        Statement::IfReset(x) => Some(x.token),
        Statement::Case(x) => Some(x.token),
        Statement::For(x) => Some(x.token),
        _ => None,
    }
}

fn bit_ranges(bits: &[usize]) -> String {
    let mut out = Vec::new();
    let mut k = 0;
    while k < bits.len() {
        let start = bits[k];
        while k + 1 < bits.len() && bits[k + 1] == bits[k] + 1 {
            k += 1;
        }
        let end = bits[k];
        out.push(if start == end {
            format!("[{start}]")
        } else {
            format!("[{end}:{start}]")
        });
        k += 1;
    }
    out.join(", ")
}

fn type_width(e: &Expression) -> usize {
    e.comptime().r#type.total_width().unwrap_or(0)
}

fn ctx_width(e: &Expression) -> usize {
    e.comptime().expr_context.width.max(1)
}

fn self_width(e: &Expression) -> usize {
    match e.comptime().expr_context.width {
        0 => type_width(e).max(1),
        w => w,
    }
}

fn is_signed(e: &Expression) -> bool {
    e.comptime().expr_context.signed
}

fn collect_assigned(stmt: &Statement, out: &mut Vec<VarId>) {
    let all = |stmts: &[Statement], out: &mut Vec<VarId>| {
        for s in stmts {
            collect_assigned(s, out);
        }
    };
    match stmt {
        Statement::Assign(a) => out.extend(a.dst.iter().map(|d| d.id)),
        Statement::If(x) => {
            all(&x.true_side, out);
            all(&x.false_side, out);
        }
        Statement::IfReset(x) => {
            all(&x.true_side, out);
            all(&x.false_side, out);
        }
        Statement::Case(x) => {
            for arm in &x.arms {
                all(&arm.body, out);
            }
            all(&x.default, out);
        }
        Statement::For(x) => all(&x.body, out),
        Statement::FunctionCall(call) => {
            for (_, dsts) in &call.outputs {
                out.extend(dsts.iter().map(|d| d.id));
            }
        }
        _ => {}
    }
}
