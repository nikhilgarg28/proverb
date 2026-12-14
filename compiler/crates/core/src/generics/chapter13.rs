//! Finite instantiation of generic calls before any choice of runtime
//! representation. The dependency graph is on parameters, not functions.
//! Each edge retains the call site that introduced it.
use super::{
    instantiation::{growing_edge, parameter_flows},
    matching::Pattern,
};
use crate::chapter13::{Arg, Callee, FnSig, Operand, Program, RVal, Stmt, Ty, TyParam, erase};
use std::collections::HashMap;

fn variable(i: usize, side: usize) -> Pattern {
    Pattern::Variable(2 * i + side)
}

fn pattern(t: &Ty, params: &[TyParam], side: usize) -> Option<Pattern> {
    let nested = |t: &Ty| pattern(t, params, side);
    let all = |ts: &[Ty]| ts.iter().map(nested).collect::<Option<Vec<_>>>();
    let (head, children) = match t {
        Ty::Param { name }
        | Ty::ConstLen {
            len: crate::chapter13::Len::Param { name },
        } => {
            return params
                .iter()
                .position(|p| p.name == *name)
                .map(|i| variable(i, side));
        }
        Ty::Named { name, args, .. } => (format!("named:{name}"), all(args)?),
        Ty::Tuple { elems } => ("tuple".into(), all(elems)?),
        Ty::ConstLen { len } => (format!("length:{len:?}"), vec![]),
        Ty::Array { elem, len } => (
            "array".into(),
            vec![nested(elem)?, nested(&Ty::ConstLen { len: len.clone() })?],
        ),
        Ty::Slice { elem } => ("slice".into(), vec![nested(elem)?]),
        Ty::Ptr { target } => ("ptr".into(), vec![nested(target)?]),
        Ty::FnPtr { modes, params, ret } => {
            let mut ts = all(params)?;
            ts.push(nested(ret)?);
            (format!("fn:{modes:?}"), ts)
        }
        Ty::ExternFn { params, ret } => {
            let mut ts = all(params)?;
            ts.push(nested(ret)?);
            ("extern".into(), ts)
        }
        Ty::Assoc { .. } | Ty::Any { .. } => return None,
        Ty::Logical { .. } => ("logical".into(), vec![]),
        Ty::Int { .. } | Ty::Bool | Ty::Str | Ty::Never | Ty::Float { .. } | Ty::Char => {
            (format!("{t:?}"), vec![])
        }
    };
    Some(Pattern::Constructor(head, children))
}

#[derive(Clone, Copy)]
struct Function<'a> {
    start: usize,
    sig: &'a FnSig,
}

impl Function<'_> {
    fn vars(&self, side: usize) -> impl Iterator<Item = Pattern> {
        (0..self.sig.type_params.len()).map(move |i| variable(i, side))
    }
}

/// The parameter and source location of a strict edge in a recursive cycle.
pub struct Growth<'a> {
    pub function: &'a str,
    pub parameter: &'a str,
    pub path: Vec<u32>,
}

struct Member<'a> {
    function: Function<'a>,
    // An implementation's receiver and trait arguments, or a default.
    head: Option<&'a crate::chapter13::Impl>,
}

/// The two sides of a call have disjoint variables. Match member heads
/// before relating parameters, so an implementation on an unrelated
/// receiver cannot introduce a cycle.
pub fn growing_call(p: &Program) -> Option<Growth<'_>> {
    let mut count = 0;
    let mut functions = HashMap::new();
    for (name, sig) in &p.fns {
        if !sig.type_params.is_empty() {
            functions.insert(name.as_str(), Function { start: count, sig });
            count += sig.type_params.len();
        }
    }
    let mut members: HashMap<_, Vec<Member<'_>>> = HashMap::new();
    for imp in &p.impls {
        for (member, name) in &imp.members {
            if let Some(&function) = functions.get(name.as_str()) {
                members
                    .entry((&imp.r#trait, member))
                    .or_default()
                    .push(Member {
                        function,
                        head: Some(imp),
                    });
            }
        }
    }
    for tr in &p.traits {
        for (member, name) in &tr.defaults {
            if let Some(&function) = functions.get(name.as_str()) {
                members.entry((&tr.name, member)).or_default().push(Member {
                    function,
                    head: None,
                });
            }
        }
    }
    let mut flows = vec![];
    let mut origins = vec![];
    for (name, body) in &p.bodies {
        let Some(src) = functions.get(name.as_str()) else {
            continue;
        };
        erase::statements(body, |s, path| {
            let mut edge = |dst: Function<'_>,
                            head: Option<&crate::chapter13::Impl>,
                            args: &[Ty],
                            types: &[Ty]| {
                let ps = &src.sig.type_params;
                let mut unknown = false;
                let actual: Vec<_> = args
                    .iter()
                    .chain(types)
                    .enumerate()
                    .map(|(i, t)| {
                        pattern(t, ps, 0).unwrap_or_else(|| {
                            unknown = true;
                            variable(ps.len() + i, 0)
                        })
                    })
                    .collect();
                let formal: Vec<_> = match head {
                    None => dst.vars(1).collect(),
                    Some(imp) => std::iter::once(&imp.ty)
                        .chain(&imp.args)
                        .enumerate()
                        .map(|(i, t)| {
                            pattern(t, &imp.type_params, 1).unwrap_or_else(|| {
                                unknown = true;
                                variable(dst.sig.type_params.len() + i, 1)
                            })
                        })
                        .chain(dst.vars(1).skip(imp.type_params.len()))
                        .collect(),
                };
                if actual.len() != formal.len() {
                    return;
                }
                let observed: Vec<_> = src.vars(0).chain(dst.vars(1)).collect();
                parameter_flows(
                    &actual,
                    &formal,
                    &observed,
                    ps.len(),
                    unknown,
                    |a, b, grows| {
                        flows.push((src.start + a, dst.start + b, grows));
                        origins.push(grows.then(|| Growth {
                            function: name,
                            parameter: &ps[a].name,
                            path: path.to_vec(),
                        }));
                    },
                );
            };
            if let Some(target) = erase::target(s) {
                match &target.callee {
                    Callee::Fn { g } => {
                        if let Some(&dst) = functions.get(g.as_str()) {
                            edge(dst, None, &[], &target.types);
                        }
                    }
                    Callee::Member {
                        r#trait, args, m, ..
                    } => {
                        for candidate in members.get(&(r#trait, m)).into_iter().flatten() {
                            edge(candidate.function, candidate.head, args, &target.types);
                        }
                    }
                }
            }
            // Taking an address also asks for an instance.
            let mut address = |o: &Operand| {
                if let Operand::FnAddr { g, types, .. } = o
                    && let Some(&dst) = functions.get(g.as_str())
                {
                    edge(dst, None, &[], types);
                }
            };
            match s {
                Stmt::Ret { o, .. } => address(o),
                Stmt::Assign { r, .. } => match r {
                    RVal::Use { o }
                    | RVal::Partible { o, .. }
                    | RVal::SlotArray { o, .. }
                    | RVal::Repeated { o, .. }
                    | RVal::Replace { o, .. }
                    | RVal::AnyMk { o, .. } => address(o),
                    RVal::Call { args, .. } | RVal::CallPtr { args, .. } => {
                        if let RVal::CallPtr { o, .. } = r {
                            address(o);
                        }
                        for a in args {
                            if let Arg::Val { o } = a {
                                address(o);
                            }
                        }
                    }
                    RVal::Struct { fields, .. } => fields.iter().for_each(|(_, o)| address(o)),
                    RVal::Tuple { elems }
                    | RVal::Array { elems, .. }
                    | RVal::Variant { fields: elems, .. } => elems.iter().for_each(address),
                    RVal::PartialEmpty { .. } | RVal::ConstLen { .. } | RVal::Len { .. } => {}
                },
                _ => {}
            }
        });
    }
    growing_edge(count, &flows).and_then(|i| origins[i].take())
}
