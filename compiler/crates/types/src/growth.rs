//! `gen.recursion` for the types that declarations use: a struct, enum or
//! union never leads back to itself at ever larger types, as `struct
//! Grow<T> { next: Ptr<Grow<(T, T)>> }` does, which would need a layout
//! for each of an endless family of types. Checked once per package over
//! the declarations, with no instantiation, by the analysis that checks
//! calls once they are elaborated (`proverb_unify::flow`).

use crate::codes;
use crate::items::{Generic, GenericKind, Reader, Sigs};
use crate::ty::{ArrayLen, Kind, List, Ty};
use proverb_resolve::{Def, FileId, ItemId};
use proverb_syntax::{Diagnostic, Kind as K};
use proverb_unify::Pattern;
use proverb_unify::flow::{Query, growing_edges, variable};
use std::collections::{BTreeMap, HashMap};

/// What a type is asked of.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Operation {
    /// the parts of a struct, enum or union
    Adt(ItemId),
    /// an associated type of a trait, by the trait and the member's token
    Associated(ItemId, u32),
}

/// One answer to an operation: a declaration, or an implementation's
/// definition of an associated type.
struct Node<'a> {
    operation: Operation,
    generics: &'a [Generic],
    /// The receiver and the trait's arguments an implementation is for; a
    /// declaration is for every argument. An argument is `None` where this
    /// stage cannot represent the head.
    head: Option<Vec<Option<Ty>>>,
    /// A trait's default definition is written in the trait's parameters,
    /// `Self` first: what the implementation gives for each.
    scope: Option<Vec<Option<Ty>>>,
    uses: Vec<(Operation, List, Ty)>,
}

/// The struct, enum, union and associated types that values of type `t`
/// are made of or point to, with what they are applied to. A logical type
/// has no values at run time, so it needs no layout.
fn uses(sigs: &Sigs, t: Ty, out: &mut Vec<(Operation, List, Ty)>) {
    let store = &sigs.interner;
    let kind = store.global_kind(t);
    if kind.logical() {
        return;
    }
    let mut all = |l: List| {
        for &part in store.global_list(l) {
            uses(sigs, part, out);
        }
    };
    match kind {
        Kind::Adt(id, l) => {
            if sigs.adts.get(&id).is_some_and(|a| !a.logical) {
                all(l);
                out.push((Operation::Adt(id), l, t));
            }
        }
        Kind::Associated(tr, member, l, ..) => {
            all(l);
            out.push((Operation::Associated(tr, member), l, t));
        }
        Kind::Tuple(l) | Kind::Std(_, l) => all(l),
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => {
            uses(sigs, e, out)
        }
        Kind::FnPtr(l, r, _) => {
            all(l);
            uses(sigs, r, out);
        }
        // the body, and what the bounds fix an associated type to
        Kind::Any(binders, body) => {
            all(binders);
            uses(sigs, body, out);
        }
        Kind::Hidden(entries, _) => all(entries),
        Kind::Equal(_, value) => uses(sigs, value, out),
        _ => {}
    }
}

/// The parameters of one side of a query, and whether its types mention an
/// associated type, whose value is not known here.
struct Side<'a> {
    sigs: &'a Sigs,
    side: usize,
    scope: Option<&'a [Option<Ty>]>,
    /// the next variable that stands for no parameter
    fresh: usize,
    unknown: bool,
}

impl Side<'_> {
    fn unconstrained(&mut self) -> Pattern {
        self.fresh += 1;
        variable(self.fresh - 1, self.side)
    }

    fn pattern(&mut self, t: Ty) -> Pattern {
        let store = &self.sigs.interner;
        let kind = store.global_kind(t);
        let (name, parts) = match kind {
            Kind::Param(i) => {
                let Some(scope) = self.scope else {
                    return variable(i as usize, self.side);
                };
                let Some(Some(given)) = scope.get(i as usize).copied() else {
                    return self.unconstrained();
                };
                let trait_scope = self.scope.take();
                let p = self.pattern(given);
                self.scope = trait_scope;
                return p;
            }
            Kind::Associated(..) => {
                self.unknown = true;
                return self.unconstrained();
            }
            Kind::Adt(id, l) => {
                let generics = self.sigs.adts.get(&id).map_or(&[][..], |a| &a.generics);
                let name = format!("adt:{}", id.0);
                return Pattern::Constructor(name, self.arguments(generics, l));
            }
            Kind::Tuple(l) => ("tuple".into(), store.global_list(l).to_vec()),
            Kind::Std(s, l) => (format!("{s:?}"), store.global_list(l).to_vec()),
            Kind::Array(e, n) => {
                let len = match n {
                    Some(ArrayLen::Lit(n)) => Pattern::Constructor(n.to_string(), vec![]),
                    // any length the declaration is used at
                    Some(ArrayLen::Param(i)) if self.scope.is_none() => {
                        variable(i as usize, self.side)
                    }
                    _ => self.unconstrained(),
                };
                return Pattern::Constructor("array".into(), vec![self.pattern(e), len]);
            }
            Kind::Slice(e) => ("slice".into(), vec![e]),
            Kind::Lent(e, mutable) => (format!("lent:{mutable}"), vec![e]),
            Kind::Entry(e, gives) => (format!("entry:{gives}"), vec![e]),
            Kind::FnPtr(l, r, ext) => {
                let mut parts = store.global_list(l).to_vec();
                parts.push(r);
                (format!("fn:{ext}"), parts)
            }
            Kind::Any(binders, body) => {
                let mut parts = store.global_list(binders).to_vec();
                parts.push(body);
                ("any".into(), parts)
            }
            Kind::Hidden(entries, classes) => (
                format!("hidden:{classes}"),
                store.global_list(entries).to_vec(),
            ),
            Kind::HiddenValue(t) => ("hidden value".into(), vec![t]),
            Kind::Trait(id, l) => (format!("trait:{}", id.0), store.global_list(l).to_vec()),
            // the projection is one of a binder, fixed to the value
            Kind::Equal(_, value) => ("equal".into(), vec![value]),
            other => (format!("{other:?}"), vec![]),
        };
        let parts = parts.into_iter().map(|t| self.pattern(t)).collect();
        Pattern::Constructor(name, parts)
    }

    /// The arguments of a declared type. A logical one is no part of a
    /// type's layout, so it has no flow.
    fn arguments(&mut self, generics: &[Generic], l: List) -> Vec<Pattern> {
        let args = self.sigs.interner.global_list(l);
        args.iter()
            .enumerate()
            .map(|(i, &t)| match generics.get(i).map(|g| g.kind) {
                Some(GenericKind::Logical) => Pattern::Constructor("index".into(), vec![]),
                _ => self.pattern(t),
            })
            .collect()
    }
}

fn nodes(sigs: &Sigs) -> Vec<Node<'_>> {
    let mut adts: Vec<ItemId> = sigs
        .adts
        .iter()
        .filter(|(_, a)| !a.logical)
        .map(|(id, _)| *id)
        .collect();
    adts.sort_by_key(|id| id.0);
    let mut out = Vec::new();
    for id in adts {
        let a = &sigs.adts[&id];
        let mut found = Vec::new();
        for f in a.fields.iter().filter(|f| !f.logical) {
            uses(sigs, f.ty, &mut found);
        }
        for &t in a.variants.iter().flat_map(|v| &v.payload) {
            uses(sigs, t, &mut found);
        }
        out.push(Node {
            operation: Operation::Adt(id),
            generics: &a.generics,
            head: None,
            scope: None,
            uses: found,
        });
    }
    for imp in &sigs.impls {
        let Some((Def::Item(id), _)) = &imp.interface else {
            continue;
        };
        let Some(tr) = sigs.traits.get(id) else {
            continue;
        };
        for member in tr.associated.iter().filter(|m| !m.logical) {
            let own = imp.associated.iter().find(|a| a.name == member.name);
            let Some(value) = own.map_or(member.value, |a| a.value) else {
                continue;
            };
            let ordinary = |g: &&Generic| g.kind != GenericKind::Logical;
            let count = tr.generics.iter().filter(ordinary).count();
            let mut head = vec![Some(imp.self_ty)];
            match &imp.interface_args {
                Some(args) => head.extend(args.iter().copied().map(Some)),
                None => head.resize(1 + count, None),
            }
            let scope = own.is_none().then(|| {
                let mut args = head.iter().skip(1).copied();
                let parameters = tr
                    .generics
                    .iter()
                    .map(|g| ordinary(&g).then(|| args.next().flatten()).flatten());
                std::iter::once(Some(imp.self_ty))
                    .chain(parameters)
                    .collect()
            });
            let mut found = Vec::new();
            uses(sigs, value, &mut found);
            out.push(Node {
                operation: Operation::Associated(*id, member.token),
                generics: &imp.generics,
                head: Some(head),
                scope,
                uses: found,
            });
        }
    }
    out
}

/// Which operations are on a cycle with a declared type, by component.
/// An associated type that leads back only to associated types is known to
/// end: each implementation's definition is checked to (RFC 0044).
fn components(nodes: &[Node<'_>]) -> HashMap<Operation, usize> {
    let mut index = HashMap::new();
    let mut operations = Vec::new();
    let mut edges: Vec<Vec<usize>> = Vec::new();
    let mut of = |operation, edges: &mut Vec<Vec<usize>>| {
        *index.entry(operation).or_insert_with(|| {
            operations.push(operation);
            edges.push(Vec::new());
            operations.len() - 1
        })
    };
    for node in nodes {
        let from = of(node.operation, &mut edges);
        for &(to, ..) in &node.uses {
            let to = of(to, &mut edges);
            edges[from].push(to);
        }
    }
    let mut out = HashMap::new();
    proverb_work::graph::components(&edges, |members| {
        let declared = members
            .iter()
            .any(|&m| matches!(operations[m], Operation::Adt(_)));
        let cyclic = members.len() > 1 || edges[members[0]].contains(&members[0]);
        if declared && cyclic {
            for &m in members {
                out.insert(operations[m], members[0]);
            }
        }
    });
    out
}

/// The P0237 errors of every declared type on a cycle that grows.
pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut nodes = nodes(sigs);
    let component = components(&nodes);
    if component.is_empty() {
        return Vec::new();
    }
    // Only a use within a cycle can grow without end.
    nodes.retain_mut(|node| {
        let Some(own) = component.get(&node.operation) else {
            return false;
        };
        node.uses.retain(|(to, ..)| component.get(to) == Some(own));
        true
    });
    let mut count = 0;
    let mut answers: HashMap<Operation, Vec<(usize, usize)>> = HashMap::new();
    let mut owners = Vec::new();
    for (i, node) in nodes.iter().enumerate() {
        answers.entry(node.operation).or_default().push((i, count));
        count += node.generics.len();
        owners.resize(count, i);
    }
    let mut flows = Vec::new();
    let mut origins = Vec::new();
    let mut start = 0;
    for (from, node) in nodes.iter().enumerate() {
        for &(operation, args, ty) in &node.uses {
            let mut caller = Side {
                sigs,
                side: 0,
                scope: node.scope.as_deref(),
                fresh: node.generics.len(),
                unknown: false,
            };
            let actual = match operation {
                Operation::Adt(id) => caller.arguments(&sigs.adts[&id].generics, args),
                Operation::Associated(..) => caller.arguments(&[], args),
            };
            for &(to, to_start) in answers.get(&operation).into_iter().flatten() {
                let generics = nodes[to].generics.len();
                let mut callee = Side {
                    sigs,
                    side: 1,
                    scope: None,
                    fresh: generics,
                    unknown: false,
                };
                let formal: Vec<_> = match &nodes[to].head {
                    None => (0..generics).map(|i| variable(i, 1)).collect(),
                    Some(head) => head
                        .iter()
                        .map(|t| match t {
                            Some(t) => callee.pattern(*t),
                            None => callee.unconstrained(),
                        })
                        .collect(),
                };
                if formal.len() != actual.len() {
                    continue;
                }
                let query = Query {
                    actual: actual.clone(),
                    formal,
                    callers: node.generics.len(),
                    callees: generics,
                    unknown: caller.unknown || callee.unknown,
                };
                for (a, b, grows) in query.solve() {
                    flows.push((start + a, to_start + b, grows));
                    origins.push((from, ty));
                }
            }
        }
        start += node.generics.len();
    }
    let (root, growing) = growing_edges(count, &flows);
    // Each component of parameters that grows, with its first growing use.
    let mut found = BTreeMap::new();
    for i in growing {
        found.entry(root[flows[i].0]).or_insert(origins[i]);
    }
    let mut out = Vec::new();
    let mut reported = None;
    for (parameter, &owner) in owners.iter().enumerate() {
        let Operation::Adt(id) = nodes[owner].operation else {
            continue;
        };
        let item = reader.resolved().world.item(id);
        if reported == Some(owner) || sigs.done(item.file) {
            continue;
        }
        let Some(&(from, ty)) = root.get(parameter).and_then(|r| found.get(r)) else {
            continue;
        };
        reported = Some(owner);
        let decl = reader.node(item.file, item.node);
        let at = decl.child(K::Ident).map_or(decl.span(), |n| n.span());
        out.push((
            item.file,
            Diagnostic::new(
                codes::GROWING_RECURSION,
                format!("`{}` leads back to itself at ever larger types", item.name),
                at,
                "a value of this type would need types without end",
            )
            .note(growing_use(reader, sigs, &nodes[from], ty))
            .help("use the type at the same arguments where it leads back to itself"),
        ));
    }
    out
}

/// The use that grows, as "`Grow<T>` uses `Grow<(T, T)>`".
fn growing_use(reader: &Reader<'_>, sigs: &Sigs, from: &Node<'_>, ty: Ty) -> String {
    let world = &reader.resolved().world;
    let show = |t| crate::show_in(reader, &sigs.interner, from.generics, t);
    match from.operation {
        Operation::Adt(id) => {
            let generics: Vec<_> = from.generics.iter().map(|g| g.name.as_str()).collect();
            format!(
                "`{}<{}>` uses `{}`",
                world.item(id).name,
                generics.join(", "),
                show(ty)
            )
        }
        Operation::Associated(tr, member) => {
            let item = world.item(tr);
            let name = reader.node(item.file, member).text(reader.text(item.file));
            let receiver = from.head.as_ref().and_then(|h| h[0]);
            let receiver = receiver.map_or("_".into(), show);
            // a default is written in the trait's parameters, not in the
            // implementation's
            let used = match from.scope {
                None => format!("`{}`", show(ty)),
                Some(_) => "a type built from `Self`".into(),
            };
            format!("`<{receiver} as {}>::{name}` uses {used}", item.name)
        }
    }
}
