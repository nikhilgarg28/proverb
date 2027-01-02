//! G7a: declaration identity and ordinary type structure determine overlap.
//! This is not instance application: bounds and logical equalities are not
//! discharged here. Unsupported head types return None, never a fake type.
use crate::{
    ImplId, codes,
    items::{GenericKind, ImplSig, Reader, Sigs},
    revise::Row,
    ty::{FastMap, IntTy, Kind, Std, Store, Ty},
};
use proverb_resolve::{Def, FileId, ItemId};
use proverb_syntax::Diagnostic;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Pattern {
    Var(usize),
    Node(Head, Vec<Pattern>),
}

/// A pattern's outer constructor: equal heads, the same constructor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Head {
    Int(IntTy),
    Float(u8),
    Bool,
    Char,
    Str,
    Never,
    Tuple,
    Array,
    Number(u64),
    Slice,
    Nat,
    LogicInt,
    Prop,
    Proof,
    Arrow,
    FnPtr(bool),
    Lent(bool),
    Std(Std),
    StructuralModel,
    Adt(ItemId),
    /// a type parameter of the actual receiver, which is no other type
    Abstract(usize),
}

fn pattern(sigs: &Sigs, i: &impl Store, t: Ty) -> Option<Pattern> {
    let (name, parts) = match i.kind(t) {
        Kind::Param(n) => return Some(Pattern::Var(n as usize)),
        Kind::Int(n) => (Head::Int(n), vec![]),
        Kind::Float(n) => (Head::Float(n), vec![]),
        Kind::Bool => (Head::Bool, vec![]),
        Kind::Char => (Head::Char, vec![]),
        Kind::Str => (Head::Str, vec![]),
        Kind::Never => (Head::Never, vec![]),
        Kind::Tuple(l) => (Head::Tuple, (0..i.len(l)).map(|n| i.at(l, n)).collect()),
        Kind::Array(t, n) => (Head::Array, vec![t, n]),
        Kind::Numeral(n) => (Head::Number(n), vec![]),
        Kind::Slice(t) => (Head::Slice, vec![t]),
        Kind::Nat => (Head::Nat, vec![]),
        Kind::LogicInt => (Head::LogicInt, vec![]),
        Kind::Prop => (Head::Prop, vec![]),
        Kind::Proof => (Head::Proof, vec![]),
        Kind::Arrow(a, b) => (Head::Arrow, vec![a, b]),
        // One implementation for `fn(&P)` and one for `fn() needs(&P)` would
        // be for one type of the core, whose pointers have the entries as
        // their last parameters and results.
        Kind::FnPtr(l, r, ext) => {
            let mut inputs = Vec::with_capacity(i.len(l) + 1);
            let mut results = vec![pattern(sigs, i, r)?];
            for t in (0..i.len(l)).map(|n| i.at(l, n)) {
                match i.kind(t) {
                    Kind::Entry(t, true) => results.push(pattern(sigs, i, t)?),
                    Kind::Entry(t, false) => inputs.push(pattern(sigs, i, t)?),
                    _ => inputs.push(pattern(sigs, i, t)?),
                }
            }
            inputs.push(match results.len() {
                1 => results.remove(0),
                _ => Pattern::Node(Head::Tuple, results),
            });
            return Some(Pattern::Node(Head::FnPtr(ext), inputs));
        }
        Kind::Lent(t, m) => (Head::Lent(m), vec![t]),
        Kind::Std(s, l) => (Head::Std(s), (0..i.len(l)).map(|n| i.at(l, n)).collect()),
        Kind::Associated(tr, _, l, _) if Some(tr) == sigs.model_trait && i.len(l) == 1 => {
            (Head::StructuralModel, vec![i.at(l, 0)])
        }
        Kind::Adt(id, l) => {
            let a = sigs.adts.get(&id)?;
            let args: Vec<_> = (0..i.len(l)).map(|n| i.at(l, n)).collect();
            if a.generics.len() != args.len() {
                return None;
            }
            (
                Head::Adt(id),
                a.generics
                    .iter()
                    .zip(&args)
                    .filter_map(|(g, t)| (g.kind != GenericKind::Logical).then_some(*t))
                    .collect(),
            )
        }
        _ => return None,
    };
    Some(Pattern::Node(
        name,
        parts
            .into_iter()
            .map(|t| pattern(sigs, i, t))
            .collect::<Option<_>>()?,
    ))
}

fn scoped(p: &Pattern, side: usize) -> Pattern {
    match p {
        Pattern::Var(n) => Pattern::Var(n * 2 + side),
        Pattern::Node(k, args) => Pattern::Node(*k, args.iter().map(|p| scoped(p, side)).collect()),
    }
}
fn resolved<'a>(mut p: &'a Pattern, bindings: &'a FastMap<usize, Pattern>) -> &'a Pattern {
    while let Pattern::Var(n) = p {
        match bindings.get(n) {
            Some(t) => p = t,
            None => break,
        }
    }
    p
}
/// Whether the variable `n` stands in `p`. Where `logical` is not set, a type
/// made by `Snap` or `ModelOf` is not looked into: it may not depend on what
/// it is applied to, so `T` can be `Tag<ModelOf<S<T>>>`.
fn occurs(n: usize, p: &Pattern, bindings: &FastMap<usize, Pattern>, logical: bool) -> bool {
    match resolved(p, bindings) {
        Pattern::Var(v) => n == *v,
        Pattern::Node(head, _) if !logical && head.of_type() => false,
        Pattern::Node(_, args) => args.iter().any(|p| occurs(n, p, bindings, logical)),
    }
}

impl Head {
    /// `Snap` or `ModelOf`, a type of the logic made from another type.
    fn of_type(self) -> bool {
        matches!(self, Head::Std(Std::Snap) | Head::StructuralModel)
    }

    /// Whether types with this head are types of the logic.
    fn logical(self, sigs: &Sigs) -> bool {
        match self {
            Head::Nat | Head::LogicInt | Head::Prop | Head::Proof | Head::Arrow => true,
            Head::Adt(id) => sigs.adts.get(&id).is_some_and(|a| a.logical),
            _ => self.of_type(),
        }
    }
}

/// The type that `p` is to the logic, with `Snap` of a type that is known
/// applied (`types.logical.snapshot`): `Snap<usize>` and `Snap<u64>` are one
/// type where an address has 64 bits. A head names `ModelOf` only of a struct
/// or enum whose model is a type of its own. A `Static<T>` has the snapshots
/// of `T`.
fn applied(sigs: &Sigs, p: &Pattern, bindings: &FastMap<usize, Pattern>) -> Pattern {
    let p = resolved(p, bindings);
    let Pattern::Node(snap @ Head::Std(Std::Snap), args) = p else {
        return p.clone();
    };
    let arg = applied(sigs, &args[0], bindings);
    match arg {
        Pattern::Node(Head::Bool, _) => arg,
        Pattern::Node(Head::Std(Std::Static), args) => {
            applied(sigs, &Pattern::Node(*snap, args), bindings)
        }
        Pattern::Node(head, _) if head.logical(sigs) => arg,
        Pattern::Node(Head::Int(int), _) => {
            let same = |t: &IntTy| {
                !matches!(t, IntTy::Usize | IntTy::Isize)
                    && t.signed() == int.signed()
                    && t.bits(sigs.target) == int.bits(sigs.target)
            };
            let int = IntTy::ALL.into_iter().find(same).unwrap_or(int);
            Pattern::Node(*snap, vec![Pattern::Node(Head::Int(int), vec![])])
        }
        _ => Pattern::Node(*snap, vec![arg]),
    }
}

/// Whether nothing is known yet of what an [`applied`] type is: it is `Snap`
/// of a variable.
fn open(p: &Pattern) -> bool {
    matches!(p, Pattern::Node(Head::Std(Std::Snap), args) if matches!(args[..], [Pattern::Var(_)]))
}

/// Whether some types for the variables make both one, as the types are
/// written.
fn overlap(a: &[Pattern], b: &[Pattern]) -> bool {
    meet(a, b, None)
}

/// Whether some types for the variables make both one, as types are compared
/// (`gen.impl.coherence`).
fn share_a_type(sigs: &Sigs, a: &[Pattern], b: &[Pattern]) -> bool {
    meet(a, b, Some(sigs))
}

fn meet(a: &[Pattern], b: &[Pattern], sigs: Option<&Sigs>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let snap = |head: &Head| sigs.is_some() && *head == Head::Std(Std::Snap);
    // Most disjoint concrete applications differ at an outer constructor.
    // Avoid allocating renamed equations for those pairs.
    if a.iter().zip(b).any(|(a, b)| {
        matches!((a,b),
        (Pattern::Node(x,xs),Pattern::Node(y,ys))
            if (x != y || xs.len() != ys.len()) && !snap(x) && !snap(y))
    }) {
        return false;
    }
    let mut pending: Vec<_> = a
        .iter()
        .zip(b)
        .map(|(a, b)| (scoped(a, 0), scoped(b, 1)))
        .collect();
    let mut bindings = FastMap::default();
    // the pairs with an open side, and how many variables were known when
    // they were last looked at
    let mut later: Vec<(Pattern, Pattern)> = vec![];
    let mut known = 0;
    loop {
        let Some((a, b)) = pending.pop() else {
            let Some(sigs) = sigs else { return true };
            if known == bindings.len() {
                // `Snap<T>` is every type of the logic for some `T`
                return later.iter().all(|(a, b)| {
                    [a, b].into_iter().all(|p| match p {
                        Pattern::Node(head, _) => *head == Head::Bool || head.logical(sigs),
                        Pattern::Var(_) => true,
                    })
                });
            }
            known = bindings.len();
            pending.append(&mut later);
            continue;
        };
        let at = |p: &Pattern| match sigs {
            Some(sigs) => applied(sigs, p, &bindings),
            None => resolved(p, &bindings).clone(),
        };
        let (a, b) = (at(&a), at(&b));
        if a == b {
            continue;
        }
        match (a, b) {
            (Pattern::Var(n), p) | (p, Pattern::Var(n)) => {
                if occurs(n, &p, &bindings, sigs.is_none()) {
                    return false;
                }
                // only a type of the logic can depend on the variable still
                if !occurs(n, &p, &bindings, true) {
                    bindings.insert(n, p);
                }
            }
            (a, b) if sigs.is_some() && (open(&a) || open(&b)) => later.push((a, b)),
            (Pattern::Node(n, xs), Pattern::Node(m, ys)) => {
                if n != m || xs.len() != ys.len() {
                    return false;
                }
                pending.extend(xs.into_iter().zip(ys));
            }
        }
    }
}

fn rigid(p: Pattern) -> Pattern {
    match p {
        Pattern::Var(n) => Pattern::Node(Head::Abstract(n), vec![]),
        Pattern::Node(k, xs) => Pattern::Node(k, xs.into_iter().map(rigid).collect()),
    }
}

/// Match a qualified trait application's ordinary arguments as one
/// system of equations, so repeated head variables stay linked. The
/// actual side is rigid and shared by all candidates. If either side
/// cannot be represented, keep the candidate for full selection. The
/// result is how many implementations may apply, two for any more, and the
/// one where there is one.
pub(crate) fn candidates(
    sigs: &Sigs,
    store: &impl Store,
    interface: ItemId,
    actual: impl Iterator<Item = Ty>,
) -> (usize, Option<ImplId>) {
    let mut actual = actual.peekable();
    let receiver = (actual.peek()).map_or(Kind::Unknown, |&t| store.kind(t));
    let actual = actual
        .map(|t| pattern(sigs, store, t).map(rigid))
        .collect::<Option<Vec<_>>>();
    let may_apply = |id: &ImplId| {
        let imp = &sigs.impls[id.0 as usize];
        let Some(args) = &imp.interface_args else {
            return false;
        };
        let Some(actual) = &actual else {
            return true;
        };
        let head = std::iter::once(imp.self_ty)
            .chain(args.iter().copied())
            .map(|t| pattern(sigs, store, t))
            .collect::<Option<Vec<_>>>();
        head.is_none_or(|head| overlap(&head, actual))
    };
    let mut found = (sigs.impls_of_trait.get(&interface).into_iter())
        .flat_map(|all| all.for_receiver(receiver))
        .filter(may_apply);
    // Selection only distinguishes none, unique and ambiguous.
    match (found.next(), found.next()) {
        (Some(_), Some(_)) => (2, None),
        (only, _) => (usize::from(only.is_some()), only),
    }
}

/// Filter only provably incompatible ordinary receiver shapes. This does
/// not establish the implementation's bounds or logical index obligations.
pub(crate) fn receiver_may_match(sigs: &Sigs, store: &impl Store, head: Ty, actual: Ty) -> bool {
    match (pattern(sigs, store, head), pattern(sigs, store, actual)) {
        (Some(a), Some(b)) => overlap(&[a], &[rigid(b)]),
        // an argument that is not known yet leaves the head as it is
        _ => match (store.kind(head), store.kind(actual)) {
            (Kind::Adt(a, _), Kind::Adt(b, _)) => a == b,
            (Kind::Std(a, _), Kind::Std(b, _)) => a == b,
            (Kind::Adt(..), Kind::Std(..)) | (Kind::Std(..), Kind::Adt(..)) => false,
            _ => true,
        },
    }
}

/// Whether a trait could have an implementation for this receiver, at some
/// arguments. One that is not known may have any.
pub(crate) fn may_implement(
    sigs: &Sigs,
    store: &impl Store,
    interface: ItemId,
    receiver: Ty,
) -> bool {
    let kind = store.kind(receiver);
    let impls = sigs.impls_of_trait.get(&interface).into_iter();
    pattern(sigs, store, receiver).is_none()
        || impls
            .flat_map(|all| all.for_receiver(kind))
            .any(|id| receiver_may_match(sigs, store, sigs.impls[id.0 as usize].self_ty, receiver))
}

/// Manifest crates use normalized type heads so an alias cannot give an
/// implementation ownership of a foreign declaration.
fn orphan(
    reader: &Reader<'_>,
    sigs: &Sigs,
    index: usize,
    imp: &ImplSig,
    trait_id: ItemId,
) -> Option<Diagnostic> {
    // The derive places the implementation beside the receiver. The
    // template may be private to a separate dependency.
    let site = sigs
        .generated_impl(ImplId(index as u32))
        .and_then(|key| sigs.generated_source(&key))
        .map_or(imp.file, |origin| reader.item(origin.subject).file);
    let owning_crate = reader.package(site);
    let trait_item = reader.item(trait_id);
    let package = |id| reader.package(reader.item(id).file);
    if !reader.organized(site) || owning_crate == package(trait_id) {
        return None;
    }

    let args = imp.interface_args.as_ref()?;
    let mut uncovered = None;
    let mut local = None;
    for ty in std::iter::once(imp.self_ty).chain(args.iter().copied()) {
        // the structural model of `S` is local exactly when `S` is, and
        // covers parameters as `S` does
        let ty = crate::projection::structural_source(sigs, &sigs.interner, ty).unwrap_or(ty);
        match sigs.interner.global_kind(ty) {
            Kind::Adt(id, _) if package(id) == owning_crate => {
                local = Some(&reader.item(id).name);
                break;
            }
            Kind::Param(index) if uncovered.is_none() => {
                uncovered = imp.generics.get(index as usize).map(|g| &g.name);
            }
            Kind::Unknown => return None,
            _ => {}
        }
    }

    let message = match (local, uncovered) {
        (Some(_), None) => return None,
        (Some(ty), Some(parameter)) => {
            format!("uncovered type parameter {parameter} precedes local type {ty}")
        }
        (None, _) => format!(
            "implementation has no local trait or local type anchor for `{}`",
            trait_item.name
        ),
    };
    let node = reader.node(imp.file, imp.node);
    let span = node
        .child(proverb_syntax::Kind::Impl)
        .unwrap_or(node)
        .span();
    Some(Diagnostic::new(
        proverb_resolve::codes::INCOHERENT_IMPL,
        message,
        span,
        "this implementation is outside the owning crate",
    ).help("Define the trait in this crate, or use a local receiver or ordinary trait type argument before any uncovered type parameter."))
}

/// Overlap is local to one resolved trait. When checking beside a
/// library, replay its earlier heads in declaration order on the first
/// client implementation of that trait. The prefix already owns its
/// diagnostics. Full collection and spec folding with a detached table
/// have no frozen layer and visit every row as before. A live session
/// visits those that could overlap one that it still has to go through.
fn inputs(sigs: &Sigs) -> Box<dyn Iterator<Item = (usize, &ImplSig)> + '_> {
    let impls = sigs.impls.unrecorded();
    if let Some(pending) = &sigs.pending {
        let mut rows = pending.impls.clone();
        for imp in pending.impls.iter().map(|&i| &impls[i]) {
            if let Some((Def::Item(id), _)) = &imp.interface
                && let Some(all) = sigs.impls_of_trait.get(id)
            {
                let near = all.for_receiver(sigs.interner.global_kind(imp.self_ty));
                rows.extend(near.map(|id| id.0 as usize));
            }
        }
        rows.sort_unstable();
        rows.dedup();
        return Box::new(rows.into_iter().map(|i| (i, &impls[i])));
    }
    let (library, clients) = sigs.impls.unrecorded().layers();
    let mut seeded = FastMap::default();
    Box::new(clients.enumerate().flat_map(move |(i, imp)| {
        let earlier = match &imp.interface {
            Some((Def::Item(id), _)) if !library.is_empty() && seeded.insert(*id, ()).is_none() => {
                &sigs.impls_of_trait[id][..]
            }
            _ => &[],
        };
        earlier
            .iter()
            .map(|id| id.0 as usize)
            .take_while(|&index| index < library.len())
            .map(|index| (index, &library[index]))
            .chain(std::iter::once((library.len() + i, imp)))
    }))
}

pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    // Group by original trait declaration, then discriminate nominal receiver
    // roots. Generic receiver heads are compared against every root.
    #[derive(Default)]
    struct Group {
        heads: Vec<(usize, Vec<Pattern>)>,
        roots: FastMap<Head, Vec<usize>>,
        generic: Vec<usize>,
    }
    impl Group {
        /// The heads whose receiver may be one with the outer constructor
        /// `root`, or any without one.
        fn candidates(&self, root: Option<Head>) -> impl Iterator<Item = &(usize, Vec<Pattern>)> {
            let (all, some) = match root {
                Some(root) => (
                    &[][..],
                    self.roots
                        .get(&root)
                        .into_iter()
                        .flatten()
                        .chain(&self.generic),
                ),
                None => (&self.heads[..], None.into_iter().flatten().chain(&[])),
            };
            all.iter().chain(some.map(|i| &self.heads[*i]))
        }
    }
    // no type implements a trait of one side and one of the other
    // (`ops.using.period`)
    let world = &reader.resolved().world;
    let sides = [["scope", "scope_mut"], ["during", "during_mut"]]
        .map(|side| side.map(|item| world.lang_item(item)));
    let rivals = |id: ItemId| -> Vec<ItemId> {
        match sides.iter().position(|side| side.contains(&Some(id))) {
            Some(side) => sides[1 - side].iter().copied().flatten().collect(),
            None => Vec::new(),
        }
    };
    let mut groups: FastMap<ItemId, Group> = FastMap::default();
    for (index, imp) in inputs(sigs) {
        let _row = sigs.report_reads.note(Row::Impl(index));
        let Some((Def::Item(trait_id), name)) = &imp.interface else {
            continue;
        };
        if let Some(error) = orphan(reader, sigs, index, imp, *trait_id) {
            out.push((imp.file, error));
            continue;
        }
        if matches!(sigs.interner.global_kind(imp.self_ty), Kind::Param(_)) && !imp.derived {
            let decl = reader.item(*trait_id);
            if reader.module(imp.file) != reader.module(decl.file) {
                let message = if reader.package(imp.file) != reader.package(decl.file) {
                    format!(
                        "the uncovered receiver parameter precedes any local argument of `{name}`"
                    )
                } else {
                    format!(
                        "a blanket implementation of `{name}` must be in the module declaring the trait"
                    )
                };
                out.push((imp.file, Diagnostic::new(codes::BLANKET_IMPL,message,
                    crate::founded::header(reader,imp.file,imp.node),"this implementation covers a type parameter")
                    .help("move the implementation to the trait's module or use a local receiver type")));
                continue;
            }
        }
        let Some(args) = &imp.interface_args else {
            continue;
        };
        let Some(parts) = std::iter::once(imp.self_ty)
            .chain(args.iter().copied())
            .map(|t| pattern(sigs, &sigs.interner, t))
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        let receiver = applied(sigs, &parts[0], &FastMap::default());
        let root = match &receiver {
            Pattern::Node(root, _) if !open(&receiver) => Some(*root),
            _ => None,
        };
        // a done implementation's overlaps are with done ones, found then
        let earlier = |of: ItemId| {
            let group = groups
                .get(&of)
                .filter(|_| sigs.pending.is_some() || index >= sigs.done_impls)?;
            group
                .candidates(root)
                .find(|(_, ps)| share_a_type(sigs, ps, &parts))
                .map(|(old, _)| (*old, of))
        };
        let same = earlier(*trait_id);
        let rival = || rivals(*trait_id).into_iter().find_map(earlier);
        if let Some((old, of)) = same.or_else(rival) {
            let old = &sigs.impls[old];
            let node = reader.node(imp.file, imp.node);
            let old_node = reader.node(old.file, old.node);
            // The impl token alone keeps labels short, even with large bodies.
            let span = node
                .children()
                .find(|n| n.kind() == proverb_syntax::Kind::Impl)
                .unwrap_or(node)
                .span();
            let old_span = old_node
                .children()
                .find(|n| n.kind() == proverb_syntax::Kind::Impl)
                .unwrap_or(old_node)
                .span();
            let blanket = [imp, old]
                .iter()
                .any(|i| matches!(sigs.interner.global_kind(i.self_ty), Kind::Param(_)));
            let span = if blanket {
                crate::founded::header(reader, imp.file, imp.node)
            } else {
                span
            };
            let old_span = if blanket {
                crate::founded::header(reader, old.file, old.node)
            } else {
                old_span
            };
            let message = if of == *trait_id {
                format!("overlapping implementations of `{name}`")
            } else {
                let other = &world.item(of).name;
                format!("a type cannot implement both `{other}` and `{name}`")
            };
            let mut d = Diagnostic::new(
                codes::IMPL_OVERLAP,
                message,
                span,
                "this head has an instance in common with an earlier implementation",
            );
            d = if old.file == imp.file {
                d.also(old_span, "the earlier implementation")
            } else {
                let file = reader.resolved().world.file(old.file);
                d.related(&file.source(), old_span, "the earlier implementation")
            };
            d = if of == *trait_id {
                d.note("bounds, associated outputs and logical indices do not distinguish implementation heads")
                    .help("use disjoint ordinary receiver or trait type arguments, or remove the duplicate implementation")
            } else {
                d.note("a `using` block enters a scope for a key of its own, or for the one its block has begun")
                    .help("remove one of the two implementations")
            };
            out.push(sigs.impl_diagnostic(reader, index, (imp.file, d)));
        }
        let group = groups.entry(*trait_id).or_default();
        let at = group.heads.len();
        match root {
            Some(root) => group.roots.entry(root).or_default().push(at),
            None => group.generic.push(at),
        }
        group.heads.push((index, parts));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_client_traits_pull_library_heads_and_keep_the_first_overlap() {
        use proverb_resolve::{PackageSource, StdPrefix, parse_all, resolve_beside};
        let target = proverb_target::Target::host();
        let std = StdPrefix::new(target, 1);
        let prefix = crate::TypesPrefix::new(&std, 1);
        let run = |text, resolution_errors| {
            let sources = PackageSource::from_example(text);
            let parsed = parse_all(&sources, 1);
            let r = resolve_beside(&std, sources, parsed, 1);
            assert_eq!(r.errors(), resolution_errors, "{}", r.render());
            let checked = crate::check_beside_prefix(&prefix, &r, 1, false, target);
            let sigs = &checked.sigs;
            let rows: Vec<_> = inputs(sigs)
                .filter(|(_, imp)| sigs.done(imp.file))
                .collect();
            let requested = sigs
                .impls
                .iter()
                .filter(|imp| !sigs.done(imp.file))
                .find_map(|imp| imp.interface.as_ref().map(|(def, _)| def));
            let expected: Vec<_> = sigs
                .impls
                .iter()
                .enumerate()
                .filter(|(_, imp)| {
                    sigs.done(imp.file)
                        && matches!(&imp.interface, Some((def, _)) if Some(def) == requested)
                })
                .map(|(i, _)| i)
                .collect();
            assert_eq!(rows.iter().map(|(i, _)| *i).collect::<Vec<_>>(), expected);
            let batch = crate::check_beside_checked_std(&r, 1, false, target);
            assert_eq!(checked.render(&r), batch.render(&r));
            (rows.len(), checked.render(&r))
        };
        assert_eq!(run("struct Local {} impl Local {}", 0).0, 0);
        assert!(run("struct Local {} impl Eq for Local {}", 0).0 > 0);
        // Resolution also reports the two foreign implementations. The
        // independent overlap diagnostics must still match full collection.
        let (count, errors) = run("impl Eq for bool {} impl Eq for char {}", 2);
        assert!(count > 0);
        assert_eq!(errors.matches("P0235").count(), 2, "{errors}");
    }

    fn n(k: Head, args: Vec<Pattern>) -> Pattern {
        Pattern::Node(k, args)
    }
    #[test]
    fn independent_scopes_repetitions_and_occurs_check() {
        let x = Pattern::Var(0);
        let u = n(Head::Int(IntTy::U32), vec![]);
        let b = n(Head::Bool, vec![]);
        assert!(overlap(&[x.clone(), u.clone()], &[b.clone(), x.clone()]));
        assert!(!overlap(&[x.clone(), x.clone()], &[u.clone(), b]));
        assert!(overlap(&[x.clone(), x.clone()], &[u.clone(), u]));
        assert!(!overlap(
            &[x.clone(), n(Head::Slice, vec![x.clone()])],
            &[n(Head::Slice, vec![x.clone()]), x]
        ));
    }
}
