//! Finite instantiation of generic calls before any choice of runtime
//! representation. The dependency graph is on parameters, not functions.
//! Each edge retains the call site that introduced it.
use crate::chapter13::{
    Arg, Callee, FnSig, Len, LogicalTy, Operand, Program, RVal, Stmt, Ty, TyParam, erase,
};
use crate::chapter13::{Bodies, Impl, Signatures, Target, TraitDecl};
use crate::intern::{FxMap, FxSet};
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
#[derive(Default, Clone)]
pub struct GrowthSession {
    finite: Option<Arc<Finite>>,
    // Always paired with the last successful comparison, including when
    // another target supplies the original finite graph.
    pages: Option<Pages>,
}

#[derive(Clone)]
struct Pages {
    functions: Signatures,
    bodies: Bodies,
    traits: LayeredVec<TraitDecl>,
    impls: LayeredVec<Impl>,
}

/// The rows at these places of a revision, and of another one, that matter.
struct Changed<'a, T>([Vec<&'a T>; 2]);

impl<'a, T: PartialEq> Changed<'a, T> {
    fn new(
        places: &[usize],
        old: impl Fn(usize) -> Option<&'a T>,
        new: impl Fn(usize) -> Option<&'a T>,
        matters: impl Fn(&T) -> bool,
    ) -> Self {
        let matters = |row: &&T| matters(row);
        let old = places.iter().filter_map(|&i| old(i)).filter(matters);
        let new = places.iter().filter_map(|&i| new(i)).filter(matters);
        Self([old.collect(), new.collect()])
    }

    /// Whether the revisions have the same ones, wherever these stand.
    fn same(&self, equal: impl Fn(&T, &T) -> bool) -> bool {
        let [old, new] = &self.0;
        old.len() == new.len() && new.iter().all(|a| old.iter().any(|b| equal(b, a)))
    }
}

impl Pages {
    fn of(p: &Program) -> Self {
        Self {
            functions: p.fns.clone(),
            bodies: p.bodies.clone(),
            traits: p.traits.clone(),
            impls: p.impls.clone(),
        }
    }

    /// Whether the graph of the program is that of these. None if not every
    /// row that differs can be told.
    fn preserves(&self, p: &Program, old: &Finite) -> Option<bool> {
        let places = self.functions.client_changes(&p.fns)?;
        let rows = |i| self.functions.get(i);
        let functions = Changed::new(&places, rows, |i| p.fns.get(i), generic);
        let places = self.bodies.client_changes(&p.bodies)?;
        let named = |body: &(String, Stmt)| old.names.contains(&body.0);
        let bodies = Changed::new(&places, |i| self.bodies.get(i), |i| p.bodies.get(i), named);
        let places = self.traits.client_changes(&p.traits)?;
        let rows = |i| self.traits.get(i);
        let traits = Changed::new(&places, rows, |i| p.traits.get(i), |t| old.dispatches(t));
        let places = self.impls.client_changes(&p.impls)?;
        let rows = |i| self.impls.get(i);
        let impls = Changed::new(&places, rows, |i| p.impls.get(i), |t| old.dispatches(t));
        Some(
            functions.same(PartialEq::eq)
                && traits.same(PartialEq::eq)
                && impls.same(PartialEq::eq)
                && bodies.same(|a, b| a.0 == b.0)
                && bodies.0[1].iter().all(|body| old.requests(body)),
        )
    }
}

struct Finite {
    names: FxSet<String>,
    functions: Signatures,
    library: Arc<Vec<crate::chapter13::bodies::Row>>,
    /// What each generic function of the program asks for.
    bodies: FxMap<String, Vec<SavedUse>>,
    /// The members that can be one of these functions.
    traits: LayeredVec<TraitDecl>,
    impls: LayeredVec<Impl>,
}

/// A table of members that a call can choose.
trait Dispatch {
    fn functions(&self) -> impl Iterator<Item = &String>;
}
impl Dispatch for TraitDecl {
    fn functions(&self) -> impl Iterator<Item = &String> {
        self.defaults.iter().map(|(_, function)| function)
    }
}
impl Dispatch for Impl {
    fn functions(&self) -> impl Iterator<Item = &String> {
        self.members.iter().map(|(_, function)| function)
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) enum SavedUse {
    Call(Target),
    Address(String, Vec<Ty>),
    Lends(Option<Target>, Vec<usize>),
}

impl From<InstanceUse<'_>> for SavedUse {
    fn from(request: InstanceUse<'_>) -> Self {
        match request {
            InstanceUse::Call(t) => Self::Call(t.clone()),
            InstanceUse::Address(g, types) => Self::Address(g.to_owned(), types.to_vec()),
            InstanceUse::Lends(t, parts) => Self::Lends(t.cloned(), parts),
        }
    }
}

fn generic(row: &(String, FnSig)) -> bool {
    !row.1.type_params.is_empty()
}

impl Finite {
    fn capture(p: &Program, threads: usize) -> Arc<Self> {
        let names: FxSet<_> = p.fns.generic_names().cloned().collect();
        let (library, clients) = p.bodies.layers();
        let clients: Vec<_> = clients.filter(|(name, _)| names.contains(name)).collect();
        let bodies = proverb_work::map_items(clients.len(), threads, |i| {
            let (name, body) = clients[i];
            let mut calls = vec![];
            instance_uses(body, |request, _| calls.push(request.into()));
            (name.clone(), calls)
        });
        let mut finite = Finite {
            functions: p.fns.select_clients(generic),
            library: library.clone(),
            bodies: bodies.into_iter().collect(),
            names,
            traits: LayeredVec::new(),
            impls: LayeredVec::new(),
        };
        finite.traits = p.traits.select_clients(|t| finite.dispatches(t));
        finite.impls = p.impls.select_clients(|i| finite.dispatches(i));
        Arc::new(finite)
    }

    /// Whether a call of a member can come to a generic function.
    fn dispatches(&self, table: &impl Dispatch) -> bool {
        table.functions().any(|name| self.names.contains(name))
    }

    /// Whether this body of a generic function asks for what it asked for.
    fn requests(&self, (name, body): &(String, Stmt)) -> bool {
        let Some(calls) = self.bodies.get(name) else {
            return false;
        };
        let mut expected = calls.iter();
        let mut same = true;
        instance_uses(body, |request, _| {
            same &= match (expected.next(), request) {
                (Some(SavedUse::Call(a)), InstanceUse::Call(b)) => a == b,
                (Some(SavedUse::Address(a, ts)), InstanceUse::Address(b, us)) => a == b && ts == us,
                (Some(SavedUse::Lends(a, ps)), InstanceUse::Lends(b, qs)) => {
                    a.as_ref() == b && *ps == qs
                }
                _ => false,
            };
        });
        same && expected.next().is_none()
    }

    /// Whether the graph of a program that shares no tables with this one's
    /// is the same.
    fn matches(&self, p: &Program) -> bool {
        let (library, clients) = p.bodies.layers();
        let mut clients = clients.filter(|(name, _)| self.names.contains(name));
        let mut count = 0;
        Arc::ptr_eq(&self.library, library)
            && self.functions.matches_clients(&p.fns, generic)
            && (self.traits).matches_clients(&p.traits, |t| self.dispatches(t))
            && (self.impls).matches_clients(&p.impls, |i| self.dispatches(i))
            && clients.all(|body| {
                count += 1;
                self.requests(body)
            })
            && count == self.bodies.len()
    }
}

impl GrowthSession {
    /// Restore the result for the frozen, compiler-stamped standard
    /// library. The sysroot producer must check growing_call before
    /// publishing. Never use for a project snapshot or a source override.
    /// Reconstruct the dependencies against the actual loaded tables.
    pub fn from_checked_library(p: &Program) -> Self {
        assert!(!p.fns.has_clients() && p.bodies.layers().1.next().is_none());
        Self {
            finite: Some(Finite::capture(p, 1)),
            pages: None,
        }
    }

    /// Reuse only a negative result. A growing edge always has the current
    /// function, parameter and path, and never replaces a successful entry.
    pub fn check<'p>(&mut self, p: &'p Program, threads: usize) -> (Option<Growth<'p>>, bool) {
        self.check_with(p, None, threads)
    }

    /// Try the target's own result first, then the preceding target's.
    /// Both must answer exactly the same dependency comparison. Share
    /// the immutable snapshot so a later miss remains local to its owner.
    pub fn check_with<'p>(
        &mut self,
        p: &'p Program,
        sibling: Option<&mut Self>,
        threads: usize,
    ) -> (Option<Growth<'p>>, bool) {
        let matches = |session: &Self| {
            let old = session.finite.as_ref()?;
            let pages = session.pages.as_ref();
            let same = pages.and_then(|pages| pages.preserves(p, old));
            same.unwrap_or_else(|| old.matches(p)).then(|| old.clone())
        };
        let prior = matches(self).or_else(|| matches(sibling.as_deref()?));
        let reused = prior.is_some();
        debug_assert!(!reused || growing_call(p, threads).is_none());
        self.finite = Some(if let Some(old) = prior {
            old
        } else {
            if let Some(edge) = growing_call(p, threads) {
                return (Some(edge), false);
            }
            Finite::capture(p, threads)
        });
        let shared = p.fns.shared_clients() && p.bodies.shared_clients();
        self.pages = shared.then(|| Pages::of(p));
        if let Some(peer) = sibling {
            peer.finite.clone_from(&self.finite);
            peer.pages.clone_from(&self.pages);
        }
        (None, reused)
    }
}

/// A direct or dispatched call, or a function address that asks for
/// an instance even if the resulting pointer is never invoked.
#[derive(Debug)]
pub enum InstanceUse<'a> {
    Call(&'a Target),
    Address(&'a str, &'a [Ty]),
    /// The arguments of a call that are tuples of places
    /// (`values.place.tuple`), by position; no target for a call through a
    /// pointer.
    Lends(Option<&'a Target>, Vec<usize>),
}

/// The common inputs to finite-instantiation analysis and ABI selection.
/// Keep the original path for diagnostics. Indices do not affect which
/// runtime instance is needed for an address.
pub fn instance_uses<'a>(body: &'a Stmt, mut visit: impl FnMut(InstanceUse<'a>, &[u32])) {
    erase::statements(body, |s, path| {
        if let Some(target) = erase::target(s) {
            visit(InstanceUse::Call(target), path);
        }
        if let Stmt::HoldCall { args, .. }
        | Stmt::Assign {
            r: RVal::Call { args, .. } | RVal::CallPtr { args, .. },
            ..
        } = s
        {
            let apart =
                |a: &Arg| matches!(a, Arg::Shrs { .. } | Arg::Muts { .. } | Arg::Group { .. });
            let parts: Vec<_> = (args.iter().enumerate())
                .filter_map(|(i, a)| apart(a).then_some(i))
                .collect();
            if !parts.is_empty() {
                visit(InstanceUse::Lends(erase::target(s), parts), path);
            }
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
pub fn growing_call(p: &Program, threads: usize) -> Option<Growth<'_>> {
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
    let bodies = p.bodies.iter();
    let bodies: Vec<_> = bodies
        .filter_map(|(name, body)| Some((name, functions.get(name.as_str())?, body)))
        .collect();
    // Every group of functions solves its calls with its own table.
    let groups: Vec<_> = bodies.chunks(64).collect();
    let found = proverb_work::map_items(groups.len(), threads, |group| {
        let mut solved = crate::intern::FxMap::default();
        let mut found = vec![];
        for &(name, src, body) in groups[group] {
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
                    for &(a, b, grows) in
                        solved.entry(query).or_insert_with_key(Query::solve).iter()
                    {
                        let origin = grows.then(|| Growth {
                            function: name,
                            parameter: &ps[a].name,
                            path: path.to_vec(),
                        });
                        found.push(((src.start + a, dst.start + b, grows), origin));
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
                    InstanceUse::Lends(..) => {}
                }
            });
        }
        found
    });
    let (flows, mut origins): (Vec<_>, Vec<_>) = found.into_iter().flatten().unzip();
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
