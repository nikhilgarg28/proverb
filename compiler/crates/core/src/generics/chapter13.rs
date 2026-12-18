//! Finite instantiation of generic calls before any choice of runtime
//! representation. The dependency graph is on parameters, not functions.
//! Each edge retains the call site that introduced it.
use super::flow::{Query, growing_edge, variable};
use crate::chapter13::{Arg, Callee, FnSig, Operand, Program, RVal, Stmt, Ty, TyParam, erase};
use crate::chapter13::{Impl, TraitDecl};
use crate::intern::FxSet;
use crate::layered::LayeredVec;
use proverb_unify::Pattern;
use std::collections::HashMap;
use std::sync::Arc;

fn pattern(t: &Ty, params: &[TyParam], side: usize) -> Option<Pattern> {
    let nested = |t: &Ty| pattern(t, params, side);
    let all = |ts: &[Ty]| ts.iter().map(nested).collect::<Option<Vec<_>>>();
    let (head, children) = match t {
        Ty::Param { name } => {
            return params
                .iter()
                .position(|p| p.name == *name)
                .map(|i| variable(i, side));
        }
        Ty::Named { name, args, .. } => (format!("named:{name}"), all(args)?),
        Ty::Tuple { elems, .. } => ("tuple".into(), all(elems)?),
        Ty::Array { elem, len } => (format!("array:{len:?}"), vec![nested(elem)?]),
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

/// Successful finite-instantiation check for one target or batch.
/// The graph below reads only generic signatures and their bodies, plus
/// the member candidate tables. Even unreachable generic bodies matter.
/// Keep complete rows, including address-taking, and their source order.
/// No store is consulted by this check.
#[derive(Default)]
pub struct GrowthSession(Option<Arc<Finite>>);

struct Finite {
    names: FxSet<String>,
    functions: LayeredVec<(String, FnSig)>,
    bodies: LayeredVec<(String, Stmt)>,
    traits: LayeredVec<TraitDecl>,
    impls: LayeredVec<Impl>,
}

impl GrowthSession {
    /// Reuse only a negative result. A growing edge always has the current
    /// function, parameter and path, and never replaces a successful entry.
    pub fn check<'p>(&mut self, p: &'p Program) -> (Option<Growth<'p>>, bool) {
        self.check_with(p, None)
    }

    /// Try the target's own result first, then the preceding target's.
    /// Both must answer exactly the same dependency comparison. Share
    /// the immutable snapshot so a later miss remains local to its owner.
    pub fn check_with<'p>(
        &mut self,
        p: &'p Program,
        sibling: Option<&mut Self>,
    ) -> (Option<Growth<'p>>, bool) {
        let generic = |row: &(String, FnSig)| !row.1.type_params.is_empty();
        let matches = |old: &&Arc<Finite>| {
            old.functions.matches_clients(&p.fns, generic)
                && old.traits == p.traits
                && old.impls == p.impls
                && old
                    .bodies
                    .matches_clients(&p.bodies, |(name, _)| old.names.contains(name))
        };
        let prior = self
            .0
            .as_ref()
            .filter(matches)
            .or_else(|| sibling.as_ref()?.0.as_ref().filter(matches));
        let reused = prior.is_some();
        self.0 = Some(if let Some(old) = prior {
            old.clone()
        } else {
            if let Some(edge) = growing_call(p) {
                return (Some(edge), false);
            }
            let names: FxSet<_> = p
                .fns
                .iter()
                .filter(|row| generic(row))
                .map(|(n, _)| n.clone())
                .collect();
            Arc::new(Finite {
                functions: p.fns.select_clients(generic),
                bodies: p.bodies.select_clients(|(name, _)| names.contains(name)),
                names,
                traits: p.traits.clone(),
                impls: p.impls.clone(),
            })
        });
        if let Some(peer) = sibling {
            peer.0.clone_from(&self.0);
        }
        (None, reused)
    }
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
    let mut solved = crate::intern::FxMap::default();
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
                // Many member candidates can fail to unify. Bound even the
                // negative entries independently of the size of the graph.
                if solved.len() >= 1024 {
                    solved.clear();
                }
                let query = Query {
                    actual,
                    formal,
                    callers: ps.len(),
                    callees: dst.sig.type_params.len(),
                    unknown,
                };
                for &(a, b, grows) in solved.entry(query).or_insert_with_key(Query::solve).iter() {
                    flows.push((src.start + a, dst.start + b, grows));
                    origins.push(grows.then(|| Growth {
                        function: name,
                        parameter: &ps[a].name,
                        path: path.to_vec(),
                    }));
                }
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
            fn arguments(args: &[Arg], mut address: impl FnMut(&Operand)) {
                for arg in args {
                    if let Arg::Val { o } = arg {
                        address(o);
                    }
                }
            }
            match s {
                Stmt::Ret { o, .. } | Stmt::Case { o, .. } | Stmt::SelectVal { o, .. } => {
                    address(o)
                }
                Stmt::HoldCall { args, .. } => arguments(args, &mut address),
                Stmt::Assign { r, .. } => match r {
                    RVal::Use { o }
                    | RVal::Repeated { o, .. }
                    | RVal::Replace { o, .. }
                    | RVal::Transport { o, .. }
                    | RVal::AnyMk { o, .. } => address(o),
                    RVal::Call { args, .. } | RVal::CallPtr { args, .. } => {
                        if let RVal::CallPtr { o, .. } = r {
                            address(o);
                        }
                        arguments(args, &mut address);
                    }
                    RVal::Struct { fields, .. } => fields.iter().for_each(|(_, o)| address(o)),
                    RVal::Tuple { elems, .. }
                    | RVal::Array { elems, .. }
                    | RVal::Variant { fields: elems, .. } => elems.iter().for_each(address),
                    RVal::Term { .. } | RVal::Len { .. } => {}
                },
                _ => {}
            }
        });
    }
    growing_edge(count, &flows).and_then(|i| origins[i].take())
}
