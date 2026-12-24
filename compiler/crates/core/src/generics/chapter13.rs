//! Finite instantiation of generic calls before any choice of runtime
//! representation. The dependency graph is on parameters, not functions.
//! Each edge retains the call site that introduced it.
use crate::chapter13::{
    Arg, Callee, FnSig, Len, LogicalTy, Operand, Program, RVal, Stmt, Ty, TyParam, erase,
};
use crate::chapter13::{Impl, Target, TraitDecl};
use crate::intern::FxSet;
use crate::layered::LayeredVec;
use proverb_unify::Pattern;
use proverb_unify::flow::{Query, growing_edge, variable};
use std::collections::HashMap;
use std::sync::Arc;

/// What the types on one side of a call are read with.
#[derive(Clone, Copy)]
struct Scope<'a> {
    types: &'a [TyParam],
    /// among them the lengths of arrays
    indices: &'a [(String, LogicalTy)],
    side: usize,
    /// how many variables the types have
    count: usize,
}

impl Scope<'_> {
    /// A variable that stands for no parameter.
    fn unknown(&self, i: usize) -> Pattern {
        variable(self.count + self.indices.len() + i, self.side)
    }

    /// A length that is a parameter matches any other.
    fn length(&self, len: &Len) -> Option<Pattern> {
        let Some(x) = len.param() else {
            return Some(Pattern::Constructor(format!("{len:?}"), vec![]));
        };
        let i = self.indices.iter().position(|(y, _)| y == x)?;
        Some(variable(self.count + i, self.side))
    }
}

fn pattern(t: &Ty, scope: Scope<'_>) -> Option<Pattern> {
    let nested = |t: &Ty| pattern(t, scope);
    let all = |ts: &[Ty]| ts.iter().map(nested).collect::<Option<Vec<_>>>();
    let (head, children) = match t {
        Ty::Param { name } => {
            return scope
                .types
                .iter()
                .position(|p| p.name == *name)
                .map(|i| variable(i, scope.side));
        }
        Ty::Named { name, args, .. } => (format!("named:{name}"), all(args)?),
        Ty::Tuple { elems, .. } => ("tuple".into(), all(elems)?),
        Ty::Array { elem, len } => ("array".into(), vec![nested(elem)?, scope.length(len)?]),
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
/// A successful graph needs the requests made by each generic function.
/// Diagnostic paths matter only on failure, which is never retained.
/// No store is consulted by this check.
#[derive(Default)]
pub struct GrowthSession(Option<Arc<Finite>>);

struct Finite {
    names: FxSet<String>,
    functions: LayeredVec<(String, FnSig)>,
    library: Arc<Vec<(String, Stmt)>>,
    bodies: Vec<(String, Vec<SavedUse>)>,
    traits: LayeredVec<TraitDecl>,
    impls: LayeredVec<Impl>,
}

enum SavedUse {
    Call(Target),
    Address(String, Vec<Ty>),
}

impl Finite {
    fn matches_bodies(&self, p: &Program) -> bool {
        let (library, clients) = p.bodies.layers();
        if !Arc::ptr_eq(&self.library, library) {
            return false;
        }
        let mut saved = self.bodies.iter();
        for (name, body) in clients {
            if !self.names.contains(name) {
                continue;
            }
            let Some((old, calls)) = saved.next() else {
                return false;
            };
            if name != old {
                return false;
            }
            let mut expected = calls.iter();
            let mut same = true;
            instance_uses(body, |request, _| {
                same &= match (expected.next(), request) {
                    (Some(SavedUse::Call(a)), InstanceUse::Call(b)) => a == b,
                    (Some(SavedUse::Address(a, ts)), InstanceUse::Address(b, us)) => {
                        a == b && ts == us
                    }
                    _ => false,
                };
            });
            if !same || expected.next().is_some() {
                return false;
            }
        }
        saved.next().is_none()
    }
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
                && old.matches_bodies(p)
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
            let (library, clients) = p.bodies.layers();
            let mut bodies = Vec::new();
            for (name, body) in clients {
                if names.contains(name) {
                    let mut calls = vec![];
                    instance_uses(body, |request, _| {
                        calls.push(match request {
                            InstanceUse::Call(t) => SavedUse::Call(t.clone()),
                            InstanceUse::Address(g, types) => {
                                SavedUse::Address(g.to_owned(), types.to_vec())
                            }
                        })
                    });
                    bodies.push((name.clone(), calls));
                }
            }
            Arc::new(Finite {
                functions: p.fns.select_clients(generic),
                library: library.clone(),
                bodies,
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

/// A direct or dispatched call, or a function address that asks for
/// an instance even if the resulting pointer is never invoked.
pub enum InstanceUse<'a> {
    Call(&'a Target),
    Address(&'a str, &'a [Ty]),
}

/// The common inputs to finite-instantiation analysis and ABI selection.
/// Keep the original path for diagnostics. Indices do not affect which
/// runtime instance is needed for an address.
pub fn instance_uses<'a>(body: &'a Stmt, mut visit: impl FnMut(InstanceUse<'a>, &[u32])) {
    erase::statements(body, |s, path| {
        if let Some(target) = erase::target(s) {
            visit(InstanceUse::Call(target), path);
        }
        let mut address = |o: &'a Operand| {
            if let Operand::FnAddr { g, types, .. } = o {
                visit(InstanceUse::Address(g, types), path);
            }
        };
        fn arguments<'b>(args: &'b [Arg], mut address: impl FnMut(&'b Operand)) {
            for arg in args {
                if let Arg::Val { o } = arg {
                    address(o);
                }
            }
        }
        match s {
            Stmt::Ret { o, .. } | Stmt::Case { o, .. } | Stmt::SelectVal { o, .. } => address(o),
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
        instance_uses(body, |request, path| {
            let mut edge = |dst: Function<'_>,
                            head: Option<&crate::chapter13::Impl>,
                            args: &[Ty],
                            types: &[Ty]| {
                let ps = &src.sig.type_params;
                let mut unknown = false;
                let caller = Scope {
                    types: ps,
                    indices: &src.sig.generic,
                    side: 0,
                    count: ps.len(),
                };
                let actual: Vec<_> = args
                    .iter()
                    .chain(types)
                    .enumerate()
                    .map(|(i, t)| {
                        pattern(t, caller).unwrap_or_else(|| {
                            unknown = true;
                            caller.unknown(i)
                        })
                    })
                    .collect();
                let formal: Vec<_> = match head {
                    None => dst.vars(1).collect(),
                    Some(imp) => {
                        let member = Scope {
                            types: &imp.type_params,
                            indices: &imp.indices,
                            side: 1,
                            count: dst.sig.type_params.len(),
                        };
                        std::iter::once(&imp.ty)
                            .chain(&imp.args)
                            .enumerate()
                            .map(|(i, t)| {
                                pattern(t, member).unwrap_or_else(|| {
                                    unknown = true;
                                    member.unknown(i)
                                })
                            })
                            .chain(dst.vars(1).skip(imp.type_params.len()))
                            .collect()
                    }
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
            match request {
                InstanceUse::Call(target) => match &target.callee {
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
                },
                InstanceUse::Address(g, types) => {
                    if let Some(&dst) = functions.get(g) {
                        edge(dst, None, &[], types);
                    }
                }
            }
        });
    }
    growing_edge(count, &flows).and_then(|i| origins[i].take())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A call at `[[T; 2]; 2]` may reach an implementation for `[U; N]`,
    /// whose `U` is then larger than `T`, and no implementation for
    /// `[U; 3]`.
    #[test]
    fn a_generic_length_matches_every_length() {
        let param = |name: &str| TyParam {
            name: name.into(),
            bounds: vec![],
            maybe_linear: false,
            copy: false,
            phantom: false,
        };
        let of = |elem: Ty, len| Ty::Array {
            elem: Box::new(elem),
            len,
        };
        let var = |name: &str| Ty::Param { name: name.into() };
        let index = LogicalTy::None;
        let indices = [("N".to_owned(), index)];
        let (caller, member) = ([param("T")], [param("U")]);
        let edges = |len| {
            let scope = |types, side| Scope {
                types,
                indices: &indices,
                side,
                count: 1,
            };
            let two = || Len::Lit { n: 2 };
            let actual = of(of(var("T"), two()), two());
            Query {
                actual: vec![pattern(&actual, scope(&caller, 0)).unwrap()],
                formal: vec![pattern(&of(var("U"), len), scope(&member, 1)).unwrap()],
                callers: 1,
                callees: 1,
                unknown: false,
            }
            .solve()
        };
        let any = [
            Len::Param { name: "N".into() },
            Len::Word {
                name: "N".into(),
                width: 64,
            },
        ];
        for len in any {
            assert_eq!(edges(len), [(0, 0, true)]);
        }
        assert_eq!(edges(Len::Lit { n: 2 }), [(0, 0, true)]);
        assert_eq!(edges(Len::Lit { n: 3 }), []);
    }
}
