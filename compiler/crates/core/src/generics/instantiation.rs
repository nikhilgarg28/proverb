//! Conservative G4 finite-instantiation checking. Unlike G8, unchanged
//! recursion is permitted and a cycle carrying constructor growth is not.
use super::matching::{self, Pattern};
use crate::intern::FxMap;
use crate::syntax::*;
use std::collections::BTreeSet;

#[derive(PartialEq, Eq, Hash)]
enum Operation {
    Function(String),
    Member(String, String),
    Default(String, String),
    Aggregate(String),
    Associated(String, String),
}
struct Query {
    operation: Operation,
    arguments: Vec<Ty>,
}
struct Node {
    parameters: Vec<TypeParameter>,
    operation: Operation,
    head: Vec<Ty>,
    queries: Vec<Query>,
}
fn parameter(name: String) -> TypeParameter {
    TypeParameter {
        name,
        copy: false,
        discard: false,
    }
}
fn parameters(ps: &[TypeParameter]) -> Vec<Ty> {
    ps.iter().map(|p| Ty::Param(p.name.clone())).collect()
}
fn types(t: &Ty, out: &mut Vec<Query>) {
    match t {
        Ty::Apply(n, ts, _) => {
            out.push(Query {
                operation: Operation::Aggregate(n.clone()),
                arguments: ts.clone(),
            });
            for t in ts {
                types(t, out);
            }
        }
        Ty::Assoc(n, s, ts, _, m, _) => {
            out.push(Query {
                operation: Operation::Associated(n.clone(), m.clone()),
                arguments: std::iter::once(*s.clone()).chain(ts.clone()).collect(),
            });
            types(s, out);
            for t in ts {
                types(t, out);
            }
        }
        Ty::Ptr(t) | Ty::Array(t, _) | Ty::Slice(t) | Ty::Ref(_, _, t) => types(t, out),
        Ty::FnPtr(ps, r) => {
            types(r, out);
            for (_, t) in ps {
                types(t, out);
            }
        }
        Ty::ExternFn(ps, r) => {
            types(r, out);
            for t in ps {
                types(t, out);
            }
        }
        _ => {}
    }
}
fn target(t: &CallTarget, out: &mut Vec<Query>) {
    let q = match t {
        CallTarget::Function(n, ts, _) => Query {
            operation: Operation::Function(n.clone()),
            arguments: ts.clone(),
        },
        CallTarget::Member(a, n, ts, _) => Query {
            operation: Operation::Member(a.name.clone(), n.clone()),
            arguments: std::iter::once(a.receiver.clone())
                .chain(a.types.clone())
                .chain(ts.clone())
                .collect(),
        },
    };
    for t in &q.arguments {
        types(t, out);
    }
    out.push(q);
}
fn operand(o: &Operand, out: &mut Vec<Query>) {
    if let Operand::FnInstance(t) = o {
        target(t, out);
    }
}
fn args(args: &[Arg], out: &mut Vec<Query>) {
    for a in args {
        if let Arg::Val(o) = a {
            operand(o, out);
        }
    }
}
fn rval(r: &RVal, out: &mut Vec<Query>) {
    match r {
        RVal::Instance(t, as_, _, _) => {
            target(t, out);
            args(as_, out);
        }
        RVal::Call(n, as_, _, _) => {
            out.push(Query {
                operation: Operation::Function(n.clone()),
                arguments: vec![],
            });
            args(as_, out);
        }
        RVal::Use(o) | RVal::Unary(_, o) => operand(o, out),
        RVal::Prim(_, a, b) => {
            operand(a, out);
            operand(b, out);
        }
        RVal::Construct(t, fs) => {
            types(t, out);
            for (_, o) in fs {
                operand(o, out);
            }
        }
        RVal::Variant(t, _, os) => {
            types(t, out);
            for o in os {
                operand(o, out);
            }
        }
        RVal::Struct(_, fs) => {
            for (_, o) in fs {
                operand(o, out);
            }
        }
        RVal::Enum(_, _, os) | RVal::Array(os) => {
            for o in os {
                operand(o, out);
            }
        }
        RVal::EmptyArray(t) => types(t, out),
        RVal::ArrayRepeat(o, _) => operand(o, out),
        RVal::CallPtr(o, as_) => {
            operand(o, out);
            args(as_, out);
        }
        _ => {}
    }
}
fn statement(s: &Stmt, out: &mut Vec<Query>) {
    match s {
        Stmt::Block(ss) => {
            for s in ss {
                statement(s, out);
            }
        }
        Stmt::Var(_, t) => types(t, out),
        Stmt::Assign(_, r) => rval(r, out),
        Stmt::Ite(o, a, b) => {
            operand(o, out);
            statement(a, out);
            statement(b, out);
        }
        Stmt::LogicalIf(_, yes, no) => {
            statement(yes, out);
            statement(no, out);
        }
        Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
            if let Stmt::CaseE(o, _) = s {
                operand(o, out);
            }
            for a in arms {
                statement(&a.body, out);
            }
        }
        Stmt::Loop(_, b) => statement(b, out),
        Stmt::StepInstance(call, ..) => target(call, out),
        Stmt::DeedStep(step) => match step.as_ref() {
            crate::DeedStep::CallInstance(call, ..) => target(call, out),
            crate::DeedStep::RuntimeReturn(value, ..) => operand(value, out),
            crate::DeedStep::RuntimeCallInstance(_, call, arguments, ..) => {
                target(call, out);
                args(arguments, out);
            }
            crate::DeedStep::RuntimeCall(_, name, arguments, ..) => {
                out.push(Query {
                    operation: Operation::Function(name.clone()),
                    arguments: vec![],
                });
                args(arguments, out);
            }
            _ => {}
        },
        Stmt::HoldCallInstance(_, call, args, _, _) => {
            target(call, out);
            for arg in args {
                if let Arg::Val(o) = arg {
                    operand(o, out);
                }
            }
        }
        Stmt::EnterInstance(_, enter, exit, _, _) => {
            target(enter, out);
            target(exit, out);
        }
        Stmt::Ret(o, _) | Stmt::Assert(o) | Stmt::Store(_, o, _) => operand(o, out),
        Stmt::HoldCall(_, n, as_, _, _) => {
            out.push(Query {
                operation: Operation::Function(n.clone()),
                arguments: vec![],
            });
            args(as_, out);
        }
        Stmt::Step(n, _, _) => out.push(Query {
            operation: Operation::Function(n.clone()),
            arguments: vec![],
        }),
        _ => {}
    }
}
fn function(f: &FnDecl) -> Vec<Query> {
    let mut out = vec![];
    for t in std::iter::once(&f.ret)
        .chain(f.params.iter().chain(&f.needs).map(|p| &p.ty))
        .chain(f.gives.iter().map(|(_, t)| t))
    {
        types(t, &mut out);
    }
    if let Some(s) = &f.body {
        statement(s, &mut out);
    }
    out
}
fn nodes(p: &Program) -> Vec<Node> {
    // A function with no ordinary parameters cannot carry an edge in the
    // size-change graph, including when other functions call through it.
    let mut ns = Vec::new();
    for f in &p.generics.functions {
        if f.parameters.is_empty() {
            continue;
        }
        ns.push(Node {
            parameters: f.parameters.clone(),
            operation: Operation::Function(f.definition.name.clone()),
            head: parameters(&f.parameters),
            queries: function(&f.definition),
        });
    }
    for t in &p.generics.traits {
        for m in &t.members {
            if m.definition.body.is_some() {
                let ps: Vec<_> = std::iter::once(parameter("Self".into()))
                    .chain(t.parameters.clone())
                    .chain(m.parameters.clone())
                    .collect();
                ns.push(Node {
                    head: parameters(&ps),
                    parameters: ps,
                    operation: Operation::Default(t.name.clone(), m.definition.name.clone()),
                    queries: function(&m.definition),
                });
            }
        }
    }
    for d in &p.generics.impls {
        let head: Vec<_> = std::iter::once(d.application.receiver.clone())
            .chain(d.application.types.clone())
            .collect();
        for a in &d.associated {
            let mut queries = vec![];
            types(&a.value, &mut queries);
            ns.push(Node {
                parameters: d.parameters.clone(),
                operation: Operation::Associated(d.application.name.clone(), a.name.clone()),
                head: head.clone(),
                queries,
            });
        }
        if let Some(t) = p
            .generics
            .traits
            .iter()
            .find(|t| t.name == d.application.name)
        {
            for declared in &t.members {
                let (own, queries) = if let Some(m) = d
                    .members
                    .iter()
                    .find(|m| m.definition.name == declared.definition.name)
                {
                    (m.parameters.clone(), function(&m.definition))
                } else if declared.definition.body.is_some() {
                    let own: Vec<_> = declared
                        .parameters
                        .iter()
                        .enumerate()
                        .map(|(i, _)| {
                            let mut n = format!("$method {i}");
                            while d.parameters.iter().any(|p| p.name == n) {
                                n.push('\'');
                            }
                            parameter(n)
                        })
                        .collect();
                    let arguments = head.iter().cloned().chain(parameters(&own)).collect();
                    (
                        own,
                        vec![Query {
                            operation: Operation::Default(
                                t.name.clone(),
                                declared.definition.name.clone(),
                            ),
                            arguments,
                        }],
                    )
                } else {
                    continue;
                };
                ns.push(Node {
                    head: head.iter().cloned().chain(parameters(&own)).collect(),
                    parameters: d.parameters.iter().cloned().chain(own).collect(),
                    operation: Operation::Member(t.name.clone(), declared.definition.name.clone()),
                    queries,
                });
            }
        }
    }
    for d in &p.generics.structs {
        let mut queries = vec![];
        for (_, t) in &d.definition.fields {
            types(t, &mut queries);
        }
        ns.push(Node {
            parameters: d.parameters.clone(),
            operation: Operation::Aggregate(d.definition.name.clone()),
            head: parameters(&d.parameters),
            queries,
        });
    }
    for d in &p.generics.enums {
        let mut queries = vec![];
        for (_, ts) in &d.definition.variants {
            for t in ts {
                types(t, &mut queries);
            }
        }
        ns.push(Node {
            parameters: d.parameters.clone(),
            operation: Operation::Aggregate(d.definition.name.clone()),
            head: parameters(&d.parameters),
            queries,
        });
    }
    ns
}
fn patterns(ts: &[Ty], ps: &[TypeParameter], side: usize) -> (Vec<Pattern>, bool) {
    let mut unknown = false;
    let patterns = ts
        .iter()
        .enumerate()
        .map(|(i, t)| {
            matching::pattern(t, ps, side).unwrap_or_else(|| {
                unknown = true;
                Pattern::Variable(2 * (ps.len() + i) + side)
            })
        })
        .collect();
    (patterns, unknown)
}
fn contains(part: &Pattern, whole: &Pattern) -> bool {
    part == whole
        || match whole {
            Pattern::Variable(_) => false,
            Pattern::Constructor(_, cs) => cs.iter().any(|c| contains(part, c)),
        }
}
fn variables(p: &Pattern, out: &mut BTreeSet<usize>) {
    match p {
        Pattern::Variable(v) => {
            out.insert(*v);
        }
        Pattern::Constructor(_, cs) => {
            for c in cs {
                variables(c, out);
            }
        }
    }
}
/// Reachability is a graph computation, with no specialization-depth budget.
pub fn check(p: &Program) -> Result<(), String> {
    let ns = nodes(p);
    let mut count = 0;
    let offsets: Vec<_> = ns
        .iter()
        .map(|n| {
            let offset = count;
            count += n.parameters.len();
            offset
        })
        .collect();
    let mut flows = vec![];
    let mut destinations: FxMap<_, Vec<_>> = FxMap::default();
    for (j, dst) in ns.iter().enumerate() {
        if !dst.parameters.is_empty() {
            destinations
                .entry((&dst.operation, dst.head.len()))
                .or_default()
                .push(j);
        }
    }
    for (i, src) in ns.iter().enumerate() {
        if src.parameters.is_empty() {
            continue;
        }
        for q in &src.queries {
            let candidates = destinations.get(&(&q.operation, q.arguments.len()));
            for &j in candidates.into_iter().flatten() {
                let dst = &ns[j];
                let (sp, unknown) = patterns(
                    &q.arguments
                        .iter()
                        .cloned()
                        .chain(parameters(&src.parameters))
                        .collect::<Vec<_>>(),
                    &src.parameters,
                    0,
                );
                let (tp, _) = patterns(
                    &dst.head
                        .iter()
                        .cloned()
                        .chain(parameters(&dst.parameters))
                        .collect::<Vec<_>>(),
                    &dst.parameters,
                    1,
                );
                let split = q.arguments.len();
                let observations: Vec<_> =
                    sp[split..].iter().chain(&tp[split..]).cloned().collect();
                parameter_flows(
                    &sp[..split],
                    &tp[..split],
                    &observations,
                    src.parameters.len(),
                    unknown,
                    |a, b, grows| flows.push((offsets[i] + a, offsets[j] + b, grows)),
                );
            }
        }
    }
    if growing_edge(count, &flows).is_some() {
        return Err("recursive instantiation can grow an ordinary type parameter".into());
    }
    Ok(())
}

/// Unify a call with a candidate head, observing both sets of parameters
/// under the same solution. A strict subterm is decreasing. Disjoint
/// variables carry no dependency. Unresolved projections are conservative.
pub(crate) fn parameter_flows(
    actual: &[Pattern],
    formal: &[Pattern],
    observations: &[Pattern],
    caller_count: usize,
    unknown: bool,
    mut emit: impl FnMut(usize, usize, bool),
) {
    let Some(observed) = matching::solve_observed(
        actual.iter().cloned().zip(formal.iter().cloned()).collect(),
        observations,
    ) else {
        return;
    };
    for (a, caller) in observed[..caller_count].iter().enumerate() {
        for (b, callee) in observed[caller_count..].iter().enumerate() {
            let grows = if unknown {
                true
            } else if contains(callee, caller) {
                false
            } else {
                let mut av = BTreeSet::new();
                let mut bv = BTreeSet::new();
                variables(caller, &mut av);
                variables(callee, &mut bv);
                if av.is_disjoint(&bv) {
                    continue;
                }
                true
            };
            emit(a, b, grows);
        }
    }
}

/// Return the first growing edge on a cycle, retaining its source location
/// through the caller's parallel list of origins.
pub(crate) fn growing_edge(count: usize, flows: &[(usize, usize, bool)]) -> Option<usize> {
    let mut adjacency = vec![vec![]; count];
    for &(a, b, _) in flows {
        adjacency[a].push(b);
    }
    let mut visited = vec![0; count];
    let mut pending = Vec::new();
    for (i, &(a, b, grows)) in flows.iter().enumerate() {
        if !grows {
            continue;
        }
        pending.push(b);
        while let Some(at) = pending.pop() {
            if at == a {
                return Some(i);
            }
            if visited[at] != i + 1 {
                visited[at] = i + 1;
                pending.extend(&adjacency[at]);
            }
        }
    }
    None
}
