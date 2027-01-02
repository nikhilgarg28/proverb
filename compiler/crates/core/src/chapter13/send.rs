//! The class `Send` (`types.class.send`): a value of the type may go to
//! another thread. A type has it unless it reaches `OneThread`.

use std::collections::HashMap;
use std::rc::Rc;

use super::kernel::Kernel;
use super::lookup::declared;
use super::{Bound, Ev, Len, Name, Ty, TyParam};
use proverb_store::terms::Store;

/// How many nodes an associated type in the table may have, how many of them
/// a declaration may reach, and how many are looked up one from the other. A
/// declaration that names itself with arguments that grow would go on without
/// end, and counts as one that reaches `OneThread`.
const LIMIT: usize = 64;

/// What every instance of a declaration reaches: `OneThread`, or some of its
/// own type parameters and associated types of what it is given.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct Reached {
    one_thread: bool,
    parts: Vec<Ty>,
}

impl Reached {
    fn add(&mut self, other: Reached) {
        self.one_thread |= other.one_thread;
        for t in other.parts {
            if !self.parts.contains(&t) {
                self.parts.push(t);
            }
        }
    }
}

pub(super) type ReachTable = HashMap<Name, Rc<Reached>>;

/// A struct or an enum as the walk reads it.
struct Declared<'p> {
    params: &'p [TyParam],
    phantom: bool,
    parts: Vec<&'p Ty>,
}

/// The answers a walk knows, and the declarations it still has to look at.
struct Walk {
    known: ReachTable,
    open: Vec<(Name, Reached)>,
}

fn nodes(t: &Ty) -> usize {
    let all = |ts: &[Ty]| ts.iter().map(nodes).sum::<usize>();
    1 + match t {
        Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => nodes(t),
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            all(ts)
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            all(params) + nodes(ret)
        }
        Ty::Any { body, .. } => nodes(body),
        _ => 0,
    }
}

fn len_mentions(n: &Len, a: &str) -> bool {
    matches!(n, Len::Param { name } if name == a)
}

/// The type has the type parameter `a` in it (`CTy.mentions`).
fn mentions(t: &Ty, a: &str) -> bool {
    let all = |ts: &[Ty]| ts.iter().any(|t| mentions(t, a));
    match t {
        Ty::Param { name } => name == a,
        Ty::Ptr { target: t } | Ty::Slice { elem: t } => mentions(t, a),
        Ty::Array { elem, len } => len_mentions(len, a) || mentions(elem, a),
        Ty::Const { arg } => len_mentions(arg, a),
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            all(ts)
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            all(params) || mentions(ret, a)
        }
        Ty::Any { binders, body, .. } => {
            binders.iter().any(|(bs, _)| bs.iter().any(|b| all(&b.1))) || mentions(body, a)
        }
        _ => false,
    }
}

fn types_at(params: &[TyParam], args: &[Ty]) -> Vec<(Name, Ty)> {
    let names = params.iter().map(|q| q.name);
    names.zip(args.iter().cloned()).collect()
}

impl<'p> Kernel<'p> {
    fn declared_parts(&self, name: &str) -> Option<Declared<'p>> {
        let program = self.program;
        if let Some(d) = declared(&program.structs, name) {
            return Some(Declared {
                params: &d.type_params,
                phantom: d.phantom,
                parts: d.parts().collect(),
            });
        }
        let d = declared(&program.enums, name)?;
        Some(Declared {
            params: &d.type_params,
            phantom: d.phantom,
            parts: d.variants.iter().flat_map(|v| &v.1).collect(),
        })
    }

    /// What the struct or enum `name` reaches: the least answer. Each round
    /// but the last adds something, and each declaration has finitely much to
    /// add (`Program.withReached`).
    fn reached(&self, st: &mut Store, name: Name) -> Option<Rc<Reached>> {
        if let Some(r) = self.reached.borrow().get(&name) {
            return Some(Rc::clone(r));
        }
        self.declared_parts(&name)?;
        let empty = self.scoped(vec![]);
        let mut walk = Walk {
            known: self.reached.take(),
            open: vec![(name, Reached::default())],
        };
        loop {
            let before = walk.open.len();
            let mut changed = false;
            let mut at = 0;
            while at < walk.open.len() {
                let (n, r) = walk.open[at].clone();
                let next = empty.reached_by(st, &mut walk, n, r.clone());
                if next != r {
                    walk.open[at].1 = next;
                    changed = true;
                }
                at += 1;
            }
            if !changed && walk.open.len() == before {
                break;
            }
        }
        let found = walk.open.into_iter().map(|(n, r)| (n, Rc::new(r)));
        walk.known.extend(found);
        let r = walk.known.get(&name).cloned();
        self.reached.replace(walk.known);
        r
    }

    fn reached_by(&self, st: &mut Store, walk: &mut Walk, name: Name, mut r: Reached) -> Reached {
        let one = || Reached {
            one_thread: true,
            parts: vec![],
        };
        let Some(d) = self.declared_parts(&name) else {
            return r;
        };
        let seed = if self.checking_roots {
            declared(&self.program.structs, &name).is_some_and(|d| d.root.is_some())
        } else {
            self.program.one_thread.as_deref() == Some(name.as_str())
        };
        if seed {
            return one();
        }
        for t in &d.parts {
            r.add(self.reach(st, walk, d.params, t));
        }
        if d.phantom {
            // a permission is over its type arguments (`types.owner`)
            for q in d.params.iter().filter(|q| !q.r#const) {
                r.add(self.reach(st, walk, d.params, &q.arg()));
            }
        }
        match r.one_thread || r.parts.len() > LIMIT {
            true => one(),
            false => r,
        }
    }

    /// What a type written in a declaration with the type parameters `own`
    /// reaches: parts, components, elements and the target of a pointer. The
    /// binders of the trait value types around it are in scope. A function
    /// and a logical value hold nothing.
    fn reach(&self, st: &mut Store, walk: &mut Walk, own: &[TyParam], t: &Ty) -> Reached {
        let owned = |x: &str| own.iter().any(|q| q.name == x);
        let hidden = || self.scope.iter().filter(|q| !owned(&q.name));
        let part = || Reached {
            one_thread: false,
            parts: vec![t.clone()],
        };
        let one_thread = |one_thread| Reached {
            one_thread,
            parts: vec![],
        };
        match t {
            Ty::Param { name } if owned(name) => part(),
            Ty::Param { name } => one_thread(hidden().any(|q| q.name == *name && q.maybe_local)),
            Ty::Assoc { r#trait, name, .. } => {
                if hidden().any(|q| mentions(t, &q.name)) {
                    let d = declared(&self.program.traits, r#trait);
                    one_thread(d.is_some_and(|d| d.maybe_local_assocs.contains(name)))
                } else if nodes(t) > LIMIT {
                    one_thread(true)
                } else {
                    part()
                }
            }
            Ty::Ptr { target: u } | Ty::Slice { elem: u } | Ty::Array { elem: u, .. } => {
                self.reach(st, walk, own, u)
            }
            Ty::Tuple { elems, .. } => {
                let mut r = Reached::default();
                for u in elems {
                    r.add(self.reach(st, walk, own, u));
                }
                r
            }
            Ty::Any { binders, body, .. } => self
                .scoped(super::any::in_any(&self.scope, binders))
                .reach(st, walk, own, body),
            Ty::Named {
                name,
                args,
                evidence,
                ..
            } => {
                let Some(d) = self.declared_parts(name) else {
                    return Reached::default();
                };
                let there = if let Some(r) = walk.known.get(name) {
                    Rc::clone(r)
                } else if let Some((_, r)) = walk.open.iter().find(|(n, _)| n == name) {
                    Rc::new(r.clone())
                } else {
                    walk.open.push((*name, Reached::default()));
                    Rc::default()
                };
                let mut r = one_thread(there.one_thread);
                let types = types_at(d.params, args);
                for u in &there.parts {
                    let u = self.part_ty(st, d.params, &types, &evidence.0, u);
                    r.add(self.reach(st, walk, own, &u));
                }
                r
            }
            _ => Reached::default(),
        }
    }

    /// A value of the type may go to another thread (`Kernel.isSend`): it
    /// does not reach `OneThread`. A type parameter and an abstract
    /// associated type have `Send` unless they are marked.
    pub fn send(&self, st: &mut Store, t: &Ty) -> bool {
        self.send_in(st, &mut vec![], t)
    }

    /// `seen` has the associated types that are being looked up: one that
    /// leads to itself this way adds nothing.
    fn send_in(&self, st: &mut Store, seen: &mut Vec<Ty>, t: &Ty) -> bool {
        let normal;
        let t = match t {
            Ty::Assoc { .. } => {
                normal = self.norm_ty(st, t);
                &normal
            }
            t => t,
        };
        match t {
            Ty::Param { name } => {
                let q = self.scope.iter().find(|q| q.name == *name);
                q.is_some_and(|q| !q.maybe_local)
            }
            Ty::Assoc { r#trait, name, .. } => {
                let d = declared(&self.program.traits, r#trait);
                d.is_some_and(|d| d.assocs.contains(name) && !d.maybe_local_assocs.contains(name))
            }
            Ty::Ptr { target: u } | Ty::Slice { elem: u } | Ty::Array { elem: u, .. } => {
                self.send_in(st, seen, u)
            }
            Ty::Tuple { elems, .. } => elems.iter().all(|u| self.send_in(st, seen, u)),
            Ty::Any { binders, body, .. } => self
                .scoped(super::any::in_any(&self.scope, binders))
                .send_in(st, seen, body),
            Ty::Named {
                name,
                args,
                evidence,
                ..
            } => {
                let (Some(r), Some(d)) = (self.reached(st, *name), self.declared_parts(name))
                else {
                    return false;
                };
                if r.one_thread {
                    return false;
                }
                if r.parts.is_empty() {
                    return true;
                }
                let types = types_at(d.params, args);
                r.parts.iter().all(|u| {
                    let at = self.part_ty(st, d.params, &types, &evidence.0, u);
                    if matches!(u, Ty::Param { .. }) {
                        return self.send_in(st, seen, &at);
                    }
                    let at = self.norm_ty(st, &at);
                    if seen.contains(&at) {
                        return true;
                    }
                    if nodes(&at) > LIMIT || seen.len() >= LIMIT {
                        return false;
                    }
                    seen.push(at.clone());
                    let ok = self.send_in(st, seen, &at);
                    seen.pop();
                    ok
                })
            }
            _ => true,
        }
    }

    /// The type has the classes the parameter `q` asks for
    /// (`core.check.instance`).
    pub fn has_classes(&self, st: &mut Store, q: &TyParam, t: &Ty) -> bool {
        q.r#const
            || (!q.literal || self.literal(st, t))
                && (!q.copy || self.copy(st, t))
                && (q.maybe_linear || self.discard(st, 64, t))
                && (q.maybe_local || self.send(st, t))
    }

    /// Each type argument in `t` has the classes its parameter asks for
    /// (`Kernel.argumentClasses`, `core.check.instance`), and so has each
    /// that its evidence names. It is asked of every type that a
    /// declaration or a body writes: a value has a type that is written
    /// where it is made, and substitution keeps the classes of an argument.
    pub fn argument_classes(&self, st: &mut Store, t: &Ty) -> bool {
        let p = self.program;
        match t {
            Ty::Named {
                name,
                args,
                evidence,
                ..
            } => {
                let params = declared(&p.structs, name)
                    .map(|d| &d.type_params)
                    .or_else(|| declared(&p.enums, name).map(|d| &d.type_params));
                params
                    .is_none_or(|ps| (ps.iter().zip(args)).all(|(q, t)| self.has_classes(st, q, t)))
                    && evidence.0.iter().all(|e| self.evidence_classes(st, e))
                    && args.iter().all(|t| self.argument_classes(st, t))
            }
            Ty::Assoc { args, evidence, .. } => {
                evidence.0.iter().all(|e| self.evidence_classes(st, e))
                    && args.iter().all(|t| self.argument_classes(st, t))
            }
            Ty::Ptr { target: t }
            | Ty::Static { target: t }
            | Ty::Slice { elem: t }
            | Ty::Array { elem: t, .. } => self.argument_classes(st, t),
            Ty::Tuple { elems, .. } => elems.iter().all(|t| self.argument_classes(st, t)),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                (params.iter().chain([&**ret])).all(|t| self.argument_classes(st, t))
            }
            Ty::Any { binders, body, .. } => {
                let under = self.under_any(binders);
                let mut bounds = binders.iter().flat_map(|b| &b.0);
                bounds.all(|b| b.types().all(|t| under.argument_classes(st, t)))
                    && under.argument_classes(st, body)
            }
            _ => true,
        }
    }

    /// What a struct, enum or union type gives to the parameters its
    /// declaration bounds `Closed` (`Decls.markedArgs`).
    pub fn marked_args(&self, st: &mut Store, t: &Ty, marked: &mut Marked) {
        let Ty::Named {
            name,
            args,
            indices,
            evidence,
        } = &self.norm_ty(st, t)
        else {
            return;
        };
        // its bounds are met by implementations too, which its methods and
        // its destructor run
        for e in &evidence.0 {
            self.marked_evidence(st, e, marked);
        }
        let program = self.program;
        if let Some(d) = declared(&program.structs, name) {
            marked.types(
                &d.closed,
                d.type_params.iter().map(|q| q.name.as_str()),
                args,
            );
            marked.terms(&d.closed, d.indices.iter().map(|q| q.0.as_str()), indices);
        } else if let Some(d) = declared(&program.enums, name) {
            marked.types(
                &d.closed,
                d.type_params.iter().map(|q| q.name.as_str()),
                args,
            );
        }
    }

    /// What evidence gives to the parameters that the implementations it
    /// names bound `Closed`, the implementations under it included
    /// (`Decls.markedEvidence`).
    pub fn marked_evidence(&self, st: &mut Store, e: &Ev, marked: &mut Marked) {
        let Ev::Impl {
            name,
            types,
            indices,
            reqs,
        } = e
        else {
            return;
        };
        if let Some(i) = self.impls().impl_named(st, name) {
            marked.types(
                &i.closed,
                i.type_params.iter().map(|q| q.name.as_str()),
                types,
            );
            marked.terms(&i.closed, i.indices.iter().map(|q| q.0.as_str()), indices);
        }
        for r in reqs.iter() {
            self.marked_evidence(st, r, marked);
        }
    }

    /// The types an evidence gives to the parameters of the implementations
    /// it names have the classes those ask for (`core.check.evidence`).
    fn evidence_classes(&self, st: &mut Store, e: &Ev) -> bool {
        let Ev::Impl {
            name, types, reqs, ..
        } = e
        else {
            return true;
        };
        let known = match self.impls().impl_named(st, name) {
            Some(i) => (i.type_params.iter().zip(types)).all(|(q, t)| self.has_classes(st, q, t)),
            None => true,
        };
        known && reqs.iter().all(|r| self.evidence_classes(st, r))
    }

    /// The evidence proves the bound, and the types in it have the classes
    /// they need (`Kernel.provesBound`).
    pub fn proves_bound(&self, st: &mut Store, e: &Ev, t: &Ty, b: &Bound) -> bool {
        self.impls().check_evidence(st, e, t, b) && self.evidence_classes(st, e)
    }
}

/// The types and terms given for `Closed` parameters.
#[derive(Default)]
pub struct Marked {
    pub types: Vec<Ty>,
    pub terms: Vec<super::Tm>,
}

impl Marked {
    fn types<'a>(&mut self, closed: &[String], names: impl Iterator<Item = &'a str>, xs: &[Ty]) {
        if !closed.is_empty() {
            let marked = names.zip(xs).filter(|(n, _)| closed.iter().any(|c| c == n));
            self.types.extend(marked.map(|(_, x)| x.clone()));
        }
    }

    fn terms<'a>(
        &mut self,
        closed: &[String],
        names: impl Iterator<Item = &'a str>,
        xs: &[super::Tm],
    ) {
        if !closed.is_empty() {
            let marked = names.zip(xs).filter(|(n, _)| closed.iter().any(|c| c == n));
            self.terms.extend(marked.map(|(_, x)| *x));
        }
    }
}
