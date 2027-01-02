//! Core terms in the shared store (`Proverb.CoreSpec.TermStore` in the Lean
//! model).
//!
//! A Core term ([`TmId`]) is a node of the same [`Store`] as kernel terms,
//! so a kernel term inside a Core term is the kernel term's own node. The
//! forms Core adds, and the snapshot shapes ([`ShapeId`]) they name, have
//! tags of their own (`proverb_store::terms::tag`). [`View`] reads a
//! term's head with the variants and fields of [`Tm`]; [`ShapeView`] reads
//! a shape's.
//!
//! [`intern`] puts a tree in a store and [`unfold`] gives it back. The order
//! things are put in is fixed, here and in the model: a term's parts before
//! the term, left to right as the fields of [`Tm`] and [`Shape`] are
//! written, and a list's items before the list. A shape's named part is a
//! node of its name and its shape.

use super::snaps::SnapDecl;
use super::{ShapeTree as Shape, TmTree as Tm};
use crate::layered::LayeredVec;
use crate::shared::{Shared, Tree};
use proverb_store::terms::{
    Args, Few, Id, Info, List, Numeral, PAYLOADS, Sort, Store, Sym, View as Kernel, is_numeral, tag,
};
use std::collections::HashMap;
use std::sync::Arc;

/// A Core term: the id of its node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TmId(pub Id);

impl From<Id> for TmId {
    fn from(i: Id) -> TmId {
        TmId(i)
    }
}

/// A few terms, such as the arguments of a call read from the store.
pub type TmIds = Few<TmId>;

/// A snapshot shape: the id of its node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ShapeId(pub Id);

/// A list of terms: the items of a stored list from `skip` on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Tms {
    pub list: List,
    pub skip: u32,
}

/// The named parts of a struct or enum shape: its fields or its variants.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Parts(pub List);

/// A Core term's head. The variants and fields are those of [`Tm`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum View {
    Var {
        x: Sym,
    },
    Bound {
        i: u32,
    },
    Sort {
        u: u32,
    },
    Const {
        name: Sym,
        levels: List,
    },
    /// A call: a function that is not a call itself, with all the arguments
    /// it is given ([`Terms::args_items`]).
    App {
        f: TmId,
        args: Args,
    },
    Lam {
        domain: TmId,
        body: TmId,
    },
    Pi {
        domain: TmId,
        body: TmId,
    },
    LetE {
        ty: TmId,
        value: TmId,
        body: TmId,
    },
    Nat {
        n: Numeral,
    },
    Field {
        t: TmId,
        f: Sym,
    },
    SetField {
        t: TmId,
        f: Sym,
        v: TmId,
    },
    Record {
        s: ShapeId,
        values: Tms,
    },
    Variant {
        s: ShapeId,
        v: Sym,
        values: Tms,
    },
    IsBool {
        t: TmId,
        value: bool,
    },
    ShapeTy {
        s: ShapeId,
    },
    Cases {
        s: ShapeId,
        t: TmId,
        r: TmId,
        u: u32,
        arms: Tms,
    },
    Model {
        t: TmId,
        r: TmId,
    },
    Unrepresented {
        what: Sym,
    },
    Hole {
        id: u32,
    },
    Now {
        id: u32,
        x: Sym,
    },
    /// A variable in the scope of the proof kernel (`tag::LOCAL`): only in
    /// what is lowered for it, never in a term of a program.
    Local {
        level: u32,
        ty: TmId,
        value: Option<TmId>,
    },
}

/// A shape's head. The variants and fields are those of [`Shape`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShapeView {
    Scalar { r#type: TmId },
    Proof { prop: TmId },
    Record { name: Sym, fields: Parts },
    Named { name: Sym, args: Tms },
}

/// Core terms and shapes in a [`Store`].
pub trait Terms {
    /// The term whose head is `v`.
    fn tm(&mut self, v: View) -> TmId;
    /// The head of `t`.
    fn tm_view(&self, t: TmId) -> View;
    /// The shape whose head is `v`.
    fn shape(&mut self, v: ShapeView) -> ShapeId;
    /// The head of `s`.
    fn shape_view(&self, s: ShapeId) -> ShapeView;
    /// The arguments of a call.
    fn args_items(&self, args: Args) -> TmIds;
    /// The list of `items`.
    fn tms(&mut self, items: &[TmId]) -> Tms;
    /// The terms of `l`.
    fn tms_items(&self, l: Tms) -> Vec<TmId>;
    /// The parts `items`, each a name and a shape.
    fn parts(&mut self, items: &[(Sym, ShapeId)]) -> Parts;
    /// The parts of `p`.
    fn parts_items(&self, p: Parts) -> Vec<(Sym, ShapeId)>;
}

impl Terms for Store {
    fn tm(&mut self, v: View) -> TmId {
        TmId(match v {
            View::Var { x } => self.var(x),
            View::Bound { i } => self.bound(i),
            View::Sort { u } => self.sort(u),
            View::Const { name, levels } => self.constant_at(name, levels),
            View::App { f, args } => self.mk(Kernel::App { r#fn: f.0, args }),
            View::Lam { domain, body } => self.lam(domain.0, body.0),
            View::Pi { domain, body } => self.pi(domain.0, body.0),
            View::LetE { ty, value, body } => self.let_e(ty.0, value.0, body.0),
            View::Nat { n } => self.mk(Kernel::Nat { value: n }),
            View::Field { t, f } => self.mk_node(tag::FIELD, &[t.0.0, f.0]),
            View::SetField { t, f, v } => self.mk_node(tag::SET_FIELD, &[t.0.0, f.0, v.0.0]),
            View::Record { s, values } => {
                let l = self.whole(values);
                self.mk_node(tag::RECORD, &[s.0.0, l.0])
            }
            View::Variant { s, v, values } => {
                let l = self.whole(values);
                self.mk_node(tag::VARIANT, &[s.0.0, v.0, l.0])
            }
            View::IsBool { t, value } => self.mk_node(tag::IS_BOOL, &[t.0.0, u32::from(value)]),
            View::ShapeTy { s } => self.mk_node(tag::SHAPE_TY, &[s.0.0]),
            View::Cases { s, t, r, u, arms } => {
                let mut items = vec![TmId(self.sort(u)), r];
                items.extend(self.tms_items(arms));
                let l = self.tms(&items);
                self.mk_node(tag::CASES, &[s.0.0, t.0.0, l.list.0])
            }
            View::Model { t, r } => self.mk_node(tag::MODEL, &[t.0.0, r.0.0]),
            View::Unrepresented { what } => self.mk_node(tag::UNREPRESENTED, &[what.0]),
            View::Hole { id } => self.hole(id),
            View::Now { id, x } => self.mk_node(tag::NOW, &[id, x.0]),
            View::Local { level, ty, value } => self.mk(Kernel::Local {
                level,
                r#type: ty.0,
                value: value.map(|v| v.0),
            }),
        })
    }

    fn tm_view(&self, t: TmId) -> View {
        if let Some(v) = self.kernel_view(t.0) {
            return View::of(v);
        }
        if let Some(x) = t.0.var() {
            return View::Var { x };
        }
        if let Some(id) = t.0.hole() {
            return View::Hole { id };
        }
        let id = |x: u32| TmId(Id(x));
        let all = |x: u32| Tms {
            list: List(x),
            skip: 0,
        };
        let shape = |x: u32| ShapeId(Id(x));
        match self.form(t.0).expect("the other leaves are above") {
            (tag::FIELD, &[t, f]) => View::Field {
                t: id(t),
                f: Sym(f),
            },
            (tag::SET_FIELD, &[t, f, v]) => View::SetField {
                t: id(t),
                f: Sym(f),
                v: id(v),
            },
            (tag::RECORD, &[s, values]) => View::Record {
                s: shape(s),
                values: all(values),
            },
            (tag::VARIANT, &[s, v, values]) => View::Variant {
                s: shape(s),
                v: Sym(v),
                values: all(values),
            },
            (tag::IS_BOOL, &[t, value]) => View::IsBool {
                t: id(t),
                value: value == 1,
            },
            (tag::SHAPE_TY, &[s]) => View::ShapeTy { s: shape(s) },
            (tag::CASES, &[s, t, items]) => {
                let [sort, r, ..] = *self.items(List(items)) else {
                    panic!("a stored case analysis has its sort and family")
                };
                let Some(Kernel::Sort { level: u }) = self.kernel_view(Id(sort)) else {
                    panic!("the sort of a stored case analysis is one")
                };
                View::Cases {
                    s: shape(s),
                    t: id(t),
                    r: id(r),
                    u,
                    arms: Tms {
                        list: List(items),
                        skip: 2,
                    },
                }
            }
            (tag::MODEL, &[t, r]) => View::Model { t: id(t), r: id(r) },
            (tag::UNREPRESENTED, &[what]) => View::Unrepresented { what: Sym(what) },
            (tag::NOW, &[id, x]) => View::Now { id, x: Sym(x) },
            (t, _) => unreachable!("a term id names a term, not a node of tag {t:#x}"),
        }
    }

    fn shape(&mut self, v: ShapeView) -> ShapeId {
        ShapeId(match v {
            ShapeView::Scalar { r#type } => self.mk_node(tag::SHAPE_SCALAR, &[r#type.0.0]),
            ShapeView::Proof { prop } => self.mk_node(tag::SHAPE_PROOF, &[prop.0.0]),
            ShapeView::Record { name, fields } => {
                self.mk_node(tag::SHAPE_RECORD, &[name.0, fields.0.0])
            }
            ShapeView::Named { name, args } => {
                let args = self.whole(args);
                self.mk_node(tag::SHAPE_NAMED, &[name.0, args.0])
            }
        })
    }

    fn shape_view(&self, s: ShapeId) -> ShapeView {
        match self.form(s.0).expect("a shape is a node") {
            (tag::SHAPE_SCALAR, &[ty]) => ShapeView::Scalar {
                r#type: TmId(Id(ty)),
            },
            (tag::SHAPE_PROOF, &[prop]) => ShapeView::Proof {
                prop: TmId(Id(prop)),
            },
            (tag::SHAPE_RECORD, &[name, fields]) => ShapeView::Record {
                name: Sym(name),
                fields: Parts(List(fields)),
            },
            (tag::SHAPE_NAMED, &[name, args]) => ShapeView::Named {
                name: Sym(name),
                args: Tms {
                    list: List(args),
                    skip: 0,
                },
            },
            (t, _) => unreachable!("a shape id names a shape, not a node of tag {t:#x}"),
        }
    }

    fn args_items(&self, args: Args) -> TmIds {
        self.args_as(args, TmId)
    }

    fn tms(&mut self, items: &[TmId]) -> Tms {
        let raw: Few<u32> = items.iter().map(|t| t.0.0).collect();
        Tms {
            list: self.list(&raw),
            skip: 0,
        }
    }

    fn tms_items(&self, l: Tms) -> Vec<TmId> {
        let items = &self.items(l.list)[l.skip as usize..];
        items.iter().map(|&i| TmId(Id(i))).collect()
    }

    fn parts(&mut self, items: &[(Sym, ShapeId)]) -> Parts {
        let raw: Vec<u32> = items
            .iter()
            .map(|(f, s)| self.mk_node(tag::SHAPE_PART, &[f.0, s.0.0]).0)
            .collect();
        Parts(self.list(&raw))
    }

    fn parts_items(&self, p: Parts) -> Vec<(Sym, ShapeId)> {
        let part = |&i: &u32| match self.form(Id(i)) {
            Some((tag::SHAPE_PART, &[f, s])) => (Sym(f), ShapeId(Id(s))),
            _ => unreachable!("a part of a shape is one"),
        };
        self.items(p.0).iter().map(part).collect()
    }
}

impl View {
    /// The head `v` of a kernel term.
    #[inline]
    fn of(v: Kernel) -> View {
        match v {
            Kernel::Sort { level } => View::Sort { u: level },
            Kernel::Bound { index } => View::Bound { i: index },
            Kernel::Constant { name, levels } => View::Const { name, levels },
            Kernel::App { r#fn, args } => View::App {
                f: TmId(r#fn),
                args,
            },
            Kernel::Lam { domain, body } => View::Lam {
                domain: TmId(domain),
                body: TmId(body),
            },
            Kernel::Pi { domain, body } => View::Pi {
                domain: TmId(domain),
                body: TmId(body),
            },
            Kernel::LetE {
                r#type,
                value,
                body,
            } => View::LetE {
                ty: TmId(r#type),
                value: TmId(value),
                body: TmId(body),
            },
            Kernel::Nat { value } => View::Nat { n: value },
            Kernel::Local {
                level,
                r#type,
                value,
            } => View::Local {
                level,
                ty: TmId(r#type),
                value: value.map(TmId),
            },
        }
    }
}

trait Whole {
    /// The stored list holding exactly `l`'s terms.
    fn whole(&mut self, l: Tms) -> List;
}

impl Whole for Store {
    fn whole(&mut self, l: Tms) -> List {
        if l.skip == 0 {
            l.list
        } else {
            self.tms(&self.tms_items(l)).list
        }
    }
}

/// Building Core terms in a store, one function for each form of
/// [`View`], and reading the commonest heads back.
pub mod mk {
    use super::*;
    use proverb_store::terms::Ids;

    pub fn var(st: &mut Store, x: &str) -> TmId {
        let x = st.sym(x);
        st.tm(View::Var { x })
    }
    pub fn bound(st: &mut Store, i: u32) -> TmId {
        st.tm(View::Bound { i })
    }
    pub fn sort(st: &mut Store, u: u32) -> TmId {
        st.tm(View::Sort { u })
    }
    pub fn c(st: &mut Store, name: &str, levels: &[u32]) -> TmId {
        let (name, levels) = (st.sym(name), st.list(levels));
        st.tm(View::Const { name, levels })
    }
    pub fn app(st: &mut Store, f: TmId, a: TmId) -> TmId {
        apps(st, f, [a])
    }
    /// The call of `f` with `xs`, after its own where it is a call.
    pub fn apps(st: &mut Store, f: TmId, xs: impl IntoIterator<Item = TmId>) -> TmId {
        let xs: Ids = xs.into_iter().map(|x| x.0).collect();
        TmId(st.call(f.0, &xs))
    }
    pub fn lam(st: &mut Store, domain: TmId, body: TmId) -> TmId {
        st.tm(View::Lam { domain, body })
    }
    pub fn pi(st: &mut Store, domain: TmId, body: TmId) -> TmId {
        st.tm(View::Pi { domain, body })
    }
    pub fn let_e(st: &mut Store, ty: TmId, value: TmId, body: TmId) -> TmId {
        st.tm(View::LetE { ty, value, body })
    }
    /// The numeral `n`.
    pub fn nat(st: &mut Store, n: impl ToString) -> TmId {
        TmId(st.nat(&n.to_string()))
    }
    pub fn field(st: &mut Store, t: TmId, f: &str) -> TmId {
        let f = st.sym(f);
        st.tm(View::Field { t, f })
    }
    pub fn set_field(st: &mut Store, t: TmId, f: &str, v: TmId) -> TmId {
        let f = st.sym(f);
        st.tm(View::SetField { t, f, v })
    }
    pub fn record(st: &mut Store, s: ShapeId, values: &[TmId]) -> TmId {
        let values = st.tms(values);
        st.tm(View::Record { s, values })
    }
    pub fn variant(st: &mut Store, s: ShapeId, v: &str, values: &[TmId]) -> TmId {
        let (v, values) = (st.sym(v), st.tms(values));
        st.tm(View::Variant { s, v, values })
    }
    pub fn is_bool(st: &mut Store, t: TmId, value: bool) -> TmId {
        st.tm(View::IsBool { t, value })
    }
    pub fn shape_ty(st: &mut Store, s: ShapeId) -> TmId {
        st.tm(View::ShapeTy { s })
    }
    pub fn cases(st: &mut Store, s: ShapeId, t: TmId, r: TmId, u: u32, arms: &[TmId]) -> TmId {
        let arms = st.tms(arms);
        st.tm(View::Cases { s, t, r, u, arms })
    }
    pub fn model(st: &mut Store, t: TmId, r: TmId) -> TmId {
        st.tm(View::Model { t, r })
    }
    pub fn unrepresented(st: &mut Store, what: &str) -> TmId {
        let what = st.sym(what);
        st.tm(View::Unrepresented { what })
    }
    pub fn hole(st: &mut Store, id: u32) -> TmId {
        st.tm(View::Hole { id })
    }
    pub fn now(st: &mut Store, id: u32, x: &str) -> TmId {
        let x = st.sym(x);
        st.tm(View::Now { id, x })
    }

    pub fn scalar(st: &mut Store, r#type: TmId) -> ShapeId {
        st.shape(ShapeView::Scalar { r#type })
    }
    pub fn record_shape(st: &mut Store, name: &str, fields: &[(String, ShapeId)]) -> ShapeId {
        let name = st.sym(name);
        let items: Vec<(Sym, ShapeId)> = fields.iter().map(|(f, s)| (st.sym(f), *s)).collect();
        let fields = st.parts(&items);
        st.shape(ShapeView::Record { name, fields })
    }
    pub fn named_shape(st: &mut Store, name: &str, args: &[TmId]) -> ShapeId {
        let name = st.sym(name);
        let args = st.tms(args);
        st.shape(ShapeView::Named { name, args })
    }

    /// The name of variable `t`, if it is one.
    pub fn as_var(st: &Store, t: TmId) -> Option<&str> {
        match st.tm_view(t) {
            View::Var { x } => Some(st.name(x)),
            _ => None,
        }
    }
    /// The name of constant `t`, if it is one.
    pub fn as_const(st: &Store, t: TmId) -> Option<&str> {
        match st.tm_view(t) {
            View::Const { name, .. } => Some(st.name(name)),
            _ => None,
        }
    }
    /// The function that `t` calls and all its arguments, or `t` and none.
    pub fn spine(st: &Store, t: TmId) -> (TmId, TmIds) {
        match st.called(t.0) {
            Some((f, args)) => (TmId(f), st.args_as(args, TmId)),
            None => (t, TmIds::new()),
        }
    }
    /// The arguments of `t` where it is the constant `name`, at any universe
    /// levels, given `N` of them.
    pub fn args_of<const N: usize>(st: &Store, t: TmId, name: &str) -> Option<[TmId; N]> {
        let View::App { f, args } = st.tm_view(t) else {
            return None;
        };
        if args.len() != N || as_const(st, f) != Some(name) {
            return None;
        }
        st.args_items(args)[..].try_into().ok()
    }
    /// The named parts of a shape: its fields or variants, by name.
    pub fn parts_named(st: &Store, p: Parts) -> Vec<(String, ShapeId)> {
        st.parts_items(p)
            .into_iter()
            .map(|(f, s)| (st.name(f).to_string(), s))
            .collect()
    }
}

/// The id of `t` in `s`, putting in what `s` lacks. A numeral that is not
/// decimal digits is refused, and so is a number past [`PAYLOADS`].
///
/// A part that the tree holds in several places is read once: a proof can be
/// exponentially larger written out than as the parts it shares.
pub fn intern(s: &mut Store, t: &Tm) -> Result<TmId, String> {
    intern_in(s, t, &mut Seen::default())
}

/// The ids of the shared parts of one tree, by where each is.
type Seen = HashMap<*const Tm, TmId>;

fn intern_part(s: &mut Store, t: &Arc<Tm>, seen: &mut Seen) -> Result<TmId, String> {
    intern_held(s, t, Arc::strong_count(t) > 1, seen)
}

/// [`intern_part`], where `shared` says that the tree may reach `t` again.
fn intern_held(s: &mut Store, t: &Arc<Tm>, shared: bool, seen: &mut Seen) -> Result<TmId, String> {
    if !shared {
        return intern_in(s, t, seen);
    }
    if let Some(&id) = seen.get(&Arc::as_ptr(t)) {
        return Ok(id);
    }
    let id = intern_in(s, t, seen)?;
    seen.insert(Arc::as_ptr(t), id);
    Ok(id)
}

fn intern_in(s: &mut Store, t: &Tm, seen: &mut Seen) -> Result<TmId, String> {
    Ok(match t {
        Tm::Var { x } => {
            let x = s.sym(x);
            s.tm(View::Var { x })
        }
        Tm::Bound { i } => s.tm(View::Bound { i: fits(*i)? }),
        Tm::Sort { u } => {
            let u = u.intern(s)?;
            s.tm(View::Sort { u })
        }
        Tm::Const { name, levels } => {
            let name = s.sym(name);
            let us = crate::proof_kernel::Level::intern_list(s, levels)?;
            let levels = s.list(&us);
            s.tm(View::Const { name, levels })
        }
        Tm::App { .. } => {
            // the call is one node, with all its arguments
            // (`t` is an application, so both loops have a first step)
            // The calls inside this one are not nodes of their own: where
            // one is shared, so are its function and arguments.
            let (mut f, mut given) = (None, vec![]);
            let (mut at, mut shared) = (t, false);
            while let Tm::App { f: of, a } = at {
                given.push((a, shared || Arc::strong_count(a) > 1));
                shared |= Arc::strong_count(of) > 1;
                f = Some(of);
                at = of;
            }
            let f = f.expect("an application");
            let f = intern_held(s, f, shared, seen)?;
            let mut args = TmIds::new();
            for (a, shared) in given.into_iter().rev() {
                args.push(intern_held(s, a, shared, seen)?);
            }
            mk::apps(s, f, args)
        }
        Tm::Lam { domain, body } => {
            let (domain, body) = (intern_part(s, domain, seen)?, intern_part(s, body, seen)?);
            s.tm(View::Lam { domain, body })
        }
        Tm::Pi { domain, body } => {
            let (domain, body) = (intern_part(s, domain, seen)?, intern_part(s, body, seen)?);
            s.tm(View::Pi { domain, body })
        }
        Tm::LetE { ty, value, body } => {
            let (ty, value, body) = (
                intern_part(s, ty, seen)?,
                intern_part(s, value, seen)?,
                intern_part(s, body, seen)?,
            );
            s.tm(View::LetE { ty, value, body })
        }
        Tm::Nat { n } if is_numeral(n) => TmId(s.nat(n)),
        Tm::Nat { .. } => return Err("invalid natural literal".into()),
        Tm::Field { t, f } => {
            let t = intern_part(s, t, seen)?;
            let f = s.sym(f);
            s.tm(View::Field { t, f })
        }
        Tm::SetField { t, f, v } => {
            let t = intern_part(s, t, seen)?;
            let f = s.sym(f);
            let v = intern_part(s, v, seen)?;
            s.tm(View::SetField { t, f, v })
        }
        Tm::Record { s: sh, values } => {
            let sh = shape_in(s, sh, seen)?;
            let values = intern_all(s, values, seen)?;
            s.tm(View::Record { s: sh, values })
        }
        Tm::Variant { s: sh, v, values } => {
            let sh = shape_in(s, sh, seen)?;
            let v = s.sym(v);
            let values = intern_all(s, values, seen)?;
            s.tm(View::Variant { s: sh, v, values })
        }
        Tm::IsBool { t, value } => {
            let t = intern_part(s, t, seen)?;
            s.tm(View::IsBool { t, value: *value })
        }
        Tm::ShapeTy { s: sh } => {
            let sh = shape_in(s, sh, seen)?;
            s.tm(View::ShapeTy { s: sh })
        }
        Tm::Cases {
            s: sh,
            t,
            r,
            u,
            arms,
        } => {
            let sh = shape_in(s, sh, seen)?;
            let (t, r) = (intern_part(s, t, seen)?, intern_part(s, r, seen)?);
            let u = u.intern(s)?;
            let mut items = vec![TmId(s.sort(u)), r];
            for a in arms {
                items.push(intern_in(s, a, seen)?);
            }
            let list = s.tms(&items).list;
            s.tm(View::Cases {
                s: sh,
                t,
                r,
                u,
                arms: Tms { list, skip: 2 },
            })
        }
        Tm::Model { t, r } => {
            let (t, r) = (intern_part(s, t, seen)?, intern_part(s, r, seen)?);
            s.tm(View::Model { t, r })
        }
        Tm::Unrepresented { what } => {
            let what = s.sym(what);
            s.tm(View::Unrepresented { what })
        }
        Tm::Hole { id } => s.tm(View::Hole { id: fits(*id)? }),
        Tm::Now { id, x } => {
            let x = s.sym(x);
            s.tm(View::Now { id: *id, x })
        }
    })
}

/// The number `n` of a universe, a bound variable or a hole, which an id has
/// room for.
fn fits(n: u32) -> Result<u32, String> {
    (n < PAYLOADS)
        .then_some(n)
        .ok_or_else(|| format!("{n} is too large"))
}

fn intern_all(s: &mut Store, ts: &[Tm], seen: &mut Seen) -> Result<Tms, String> {
    let items = ts
        .iter()
        .map(|t| intern_in(s, t, seen))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(s.tms(&items))
}

/// The id of shape `sh` in `s`, putting in what `s` lacks.
pub fn intern_shape(s: &mut Store, sh: &Shape) -> Result<ShapeId, String> {
    shape_in(s, sh, &mut Seen::default())
}

fn shape_in(s: &mut Store, sh: &Shape, seen: &mut Seen) -> Result<ShapeId, String> {
    Ok(match sh {
        Shape::Scalar { r#type } => {
            let r#type = intern_part(s, r#type, seen)?;
            s.shape(ShapeView::Scalar { r#type })
        }
        Shape::Proof { prop } => {
            let prop = intern_part(s, prop, seen)?;
            s.shape(ShapeView::Proof { prop })
        }
        Shape::Record { name, fields } => {
            let name = s.sym(name);
            let fields = intern_parts(s, fields, seen)?;
            s.shape(ShapeView::Record { name, fields })
        }
        Shape::Named { name, args } => {
            let name = s.sym(name);
            let args = intern_all(s, args, seen)?;
            s.shape(ShapeView::Named { name, args })
        }
    })
}

fn intern_parts(
    s: &mut Store,
    parts: &[(String, Shape)],
    seen: &mut Seen,
) -> Result<Parts, String> {
    let mut items = vec![];
    for (f, sh) in parts {
        let f = s.sym(f);
        let sh = shape_in(s, sh, seen)?;
        items.push(s.mk_node(tag::SHAPE_PART, &[f.0, sh.0.0]).0);
    }
    Ok(Parts(s.list(&items)))
}

/// The term `t` names in `s`, as a tree.
pub fn unfold(s: &Store, t: TmId) -> Tm {
    let bx = |t| Arc::new(unfold(s, t));
    let all = |l| s.tms_items(l).into_iter().map(|t| unfold(s, t)).collect();
    let name = |x: Sym| s.name(x).to_owned();
    match s.tm_view(t) {
        View::Var { x } => Tm::Var { x: name(x) },
        View::Bound { i } => Tm::Bound { i },
        View::Local { .. } => unreachable!("a program's terms name their variables"),
        View::Sort { u } => Tm::Sort {
            u: crate::proof_kernel::Level::read(s, u),
        },
        View::Const { name: n, levels } => Tm::Const {
            name: name(n),
            levels: crate::proof_kernel::Level::read_list(s, levels),
        },
        View::App { f, args } => {
            (s.args_items(args).into_iter()).fold(unfold(s, f), |f, a| Tm::App {
                f: Arc::new(f),
                a: bx(a),
            })
        }
        View::Lam { domain, body } => Tm::Lam {
            domain: bx(domain),
            body: bx(body),
        },
        View::Pi { domain, body } => Tm::Pi {
            domain: bx(domain),
            body: bx(body),
        },
        View::LetE { ty, value, body } => Tm::LetE {
            ty: bx(ty),
            value: bx(value),
            body: bx(body),
        },
        View::Nat { n } => Tm::Nat {
            n: s.digits(n).into_owned(),
        },
        View::Field { t, f } => Tm::Field {
            t: bx(t),
            f: name(f),
        },
        View::SetField { t, f, v } => Tm::SetField {
            t: bx(t),
            f: name(f),
            v: bx(v),
        },
        View::Record { s: sh, values } => Tm::Record {
            s: Arc::new(unfold_shape(s, sh)),
            values: all(values),
        },
        View::Variant { s: sh, v, values } => Tm::Variant {
            s: Arc::new(unfold_shape(s, sh)),
            v: name(v),
            values: all(values),
        },
        View::IsBool { t, value } => Tm::IsBool { t: bx(t), value },
        View::ShapeTy { s: sh } => Tm::ShapeTy {
            s: Arc::new(unfold_shape(s, sh)),
        },
        View::Cases {
            s: sh,
            t,
            r,
            u,
            arms,
        } => Tm::Cases {
            s: Arc::new(unfold_shape(s, sh)),
            t: bx(t),
            r: bx(r),
            u: crate::proof_kernel::Level::read(s, u),
            arms: all(arms),
        },
        View::Model { t, r } => Tm::Model { t: bx(t), r: bx(r) },
        View::Unrepresented { what } => Tm::Unrepresented { what: name(what) },
        View::Hole { id } => Tm::Hole { id },
        View::Now { id, x } => Tm::Now { id, x: name(x) },
    }
}

/// The shape `sh` names in `s`, as a tree.
pub fn unfold_shape(s: &Store, sh: ShapeId) -> Shape {
    let parts = |p| {
        s.parts_items(p)
            .into_iter()
            .map(|(f, sh)| (s.name(f).to_owned(), unfold_shape(s, sh)))
            .collect()
    };
    match s.shape_view(sh) {
        ShapeView::Scalar { r#type } => Shape::Scalar {
            r#type: Arc::new(unfold(s, r#type)),
        },
        ShapeView::Proof { prop } => Shape::Proof {
            prop: Arc::new(unfold(s, prop)),
        },
        ShapeView::Record { name, fields } => Shape::Record {
            name: s.name(name).to_owned(),
            fields: parts(fields),
        },
        ShapeView::Named { name, args } => Shape::Named {
            name: s.name(name).to_owned(),
            args: (s.tms_items(args).into_iter())
                .map(|a| unfold(s, a))
                .collect(),
        },
    }
}

/// `t` with each variable `x` that `s` names replaced by its term
/// (`Tm::subst`). Binders are indices, so nothing is captured. A subterm
/// with no variable is kept as it is.
pub fn subst(st: &mut Store, t: TmId, s: &[(Sym, TmId)]) -> TmId {
    subst_with_values(st, t, s, &[])
}

/// The first set of bindings is shared by all terms in a signature.
/// The remaining values change as the call consumes its arguments.
/// Match them only for variables not supplied by the type arguments.
pub(super) fn subst_with_values(
    st: &mut Store,
    t: TmId,
    s: &[(Sym, TmId)],
    values: &[(String, TmId)],
) -> TmId {
    if s.is_empty() && values.is_empty() {
        return t;
    }
    let mut memo = Default::default();
    TmId(st.rewrite(
        t.0,
        &|i| !i.has_var(),
        &mut |st, id| {
            let x = id.var()?;
            s.iter()
                .find(|(y, _)| *y == x)
                .map(|(_, v)| v.0)
                .or_else(|| {
                    let name = st.name(x);
                    values.iter().find(|(y, _)| y == name).map(|(_, v)| v.0)
                })
        },
        &mut memo,
    ))
}

/// The hole that `t` is, alone or applied to its request (`Tm::hole`).
pub fn hole(st: &Store, t: TmId) -> Option<u32> {
    if !st.info(t.0).has_hole() {
        return None;
    }
    let hole = match st.tm_view(t) {
        View::App { f, .. } => f,
        _ => t,
    };
    match st.tm_view(hole) {
        View::Hole { id } => Some(id),
        _ => None,
    }
}

/// The term and the field that `id` reads, if it reads one.
fn read(st: &Store, id: Id) -> Option<(TmId, Sym)> {
    match st.form(id)? {
        (tag::FIELD, &[t, f]) => Some((TmId(Id(t)), Sym(f))),
        _ => None,
    }
}

/// `t` with each component `x.f` of a variable that `s` gives a record read
/// as that record's component. The elaborator writes types with it, which
/// are compared as written; a judgment never uses it.
pub fn read_parts(st: &mut Store, t: TmId, s: &[(Sym, TmId)]) -> TmId {
    fn component(st: &Store, s: &[(Sym, TmId)], id: Id) -> Option<TmId> {
        let (of, f) = read(st, id)?;
        let base = match of.0.var() {
            Some(x) => s.iter().find(|(y, _)| *y == x)?.1,
            None => component(st, s, of.0)?,
        };
        let View::Record { s, values } = st.tm_view(base) else {
            return None;
        };
        let ShapeView::Record { fields, .. } = st.shape_view(s) else {
            return None;
        };
        (st.parts_items(fields).iter())
            .zip(st.tms_items(values))
            .find(|((name, _), _)| *name == f)
            .map(|(_, t)| t)
    }
    if s.is_empty() {
        return t;
    }
    let mut memo = Default::default();
    TmId(st.rewrite(
        t.0,
        &|i| !i.has_var(),
        &mut |st, id| component(st, s, id).map(|t| t.0),
        &mut memo,
    ))
}

/// `t` with each `hole i` and `now i x` whose `i` has an entry in `fs`
/// replaced by its term, a hole with its request (`Tm::fill`,
/// `elab.hole`). A field of a current value `fs` gives as a tuple, or as a
/// struct whose snapshot type is among `snaps`, is that component.
pub fn fill(st: &mut Store, t: TmId, snaps: &LayeredVec<SnapDecl>, fs: &[(u32, TmId)]) -> TmId {
    if fs.is_empty() {
        return t;
    }
    fill_by(st, t, snaps, &|i| fs.iter().find(|e| e.0 == i).map(|e| e.1))
}

/// [`fill`] with what `of` gives for each number.
pub fn fill_by(
    st: &mut Store,
    t: TmId,
    snaps: &LayeredVec<SnapDecl>,
    of: &dyn Fn(u32) -> Option<TmId>,
) -> TmId {
    let mut memo = Default::default();
    TmId(st.rewrite(
        t.0,
        &|i| !i.has_hole() && !i.has_now(),
        &mut |st, id| {
            // Read the component of a known current value directly, like
            // Kernel::part. A dependent sibling can mention fields which
            // cannot be reconstructed as a standalone product in logic.
            // Only a checked current value qualifies, never a written term.
            if let Some((read, f)) = read(st, id)
                && let Some(now) = now(st, read.0)
                && let Some(value) = of(now)
                && let View::Record { s, values } = st.tm_view(value)
                && let Some(i) = super::snaps::field_index(snaps, st, s, f)
            {
                return st.tms_items(values).get(i).map(|t| t.0);
            }
            let asked = match st.called(id) {
                Some((f, _)) => f.hole(),
                None => id.hole().or_else(|| now(st, id)),
            };
            let asked = asked?;
            of(asked).map(|v| v.0)
        },
        &mut memo,
    ))
}

/// The number of the current value that `id` is, if it is one.
fn now(st: &Store, id: Id) -> Option<u32> {
    match st.form(id)? {
        (tag::NOW, &[id, _]) => Some(id),
        _ => None,
    }
}

/// The holes (`None`) and captures (`Some(x)`) of `t`, by id, in order,
/// as often as each occurs in the term unfolded to a tree, without the
/// holes of a request (`Tm::holes`).
pub fn holes(st: &Store, t: TmId) -> Vec<(u32, Option<Sym>)> {
    fn walk(st: &Store, t: Id, request: bool, out: &mut Vec<(u32, Option<Sym>)>) {
        let info = st.info(t);
        if !info.has_now() && (request || !info.has_hole()) {
            return;
        }
        if let Some(id) = t.hole() {
            return out.push((id, None));
        }
        if !request
            && let Some((f, args)) = st.called(t)
            && let Some(id) = f.hole()
        {
            out.push((id, None));
            return (st.args_in_place(args)).for_each(|a| walk(st, a, true, out));
        }
        match st.form(t) {
            Some((tag::NOW, &[id, x])) => out.push((id, Some(Sym(x)))),
            _ => st.children(t, &mut |c| walk(st, c, request, out)),
        }
    }
    let mut out = vec![];
    walk(st, t.0, false, &mut out);
    out
}

/// Whether a variable whose name `p` accepts occurs in `t` (`Tm::any_var`).
pub fn any_var(st: &Store, t: TmId, p: &dyn Fn(&str) -> bool) -> bool {
    let mut seen = proverb_store::fx::FxMap::<Id, ()>::default();
    any_var_in(st, t.0, p, &mut seen)
}

fn any_var_in(
    st: &Store,
    id: Id,
    p: &dyn Fn(&str) -> bool,
    seen: &mut proverb_store::fx::FxMap<Id, ()>,
) -> bool {
    if !st.info(id).has_var() || seen.insert(id, ()).is_some() {
        return false;
    }
    if let Some(x) = id.var() {
        return p(st.name(x));
    }
    let mut found = false;
    st.children(id, &mut |c| found = found || any_var_in(st, c, p, seen));
    found
}

/// Whether part of `t` stands for something that has no term
/// (`KTm.anyUnrepresented`).
pub fn any_unrepresented(st: &Store, t: TmId) -> bool {
    fn go(st: &Store, id: Id, seen: &mut proverb_store::fx::FxMap<Id, ()>) -> bool {
        if seen.insert(id, ()).is_some() {
            return false;
        }
        // `id` may be a shape's node, which has no view as a term
        if matches!(st.form(id), Some((tag::UNREPRESENTED, _))) {
            return true;
        }
        let mut found = false;
        st.children(id, &mut |c| found = found || go(st, c, seen));
        found
    }
    go(st, t.0, &mut Default::default())
}

/// Each variable of `t`, once per occurrence, left to right, and the
/// number of constants it writes, each occurrence counted (`KTm.vars`,
/// `KTm.constCount`). Unlike [`any_var`], a part the term shares is walked
/// each time it occurs.
pub fn name_occurrences(st: &Store, t: TmId, out: &mut Vec<String>) -> usize {
    fn go(st: &Store, id: Id, out: &mut Vec<String>, consts: &mut usize) {
        match id.kind() {
            tag::VAR => out.extend(id.var().map(|x| st.name(x).to_string())),
            tag::CONSTANT | tag::FAR_CONSTANT => *consts += 1,
            _ => st.children(id, &mut |c| go(st, c, out, consts)),
        }
    }
    let mut consts = 0;
    go(st, t.0, out, &mut consts);
    consts
}

/// `t` rebuilt from its parts, each part `p` replaced by `f(st, p,
/// under)`, `under` whether `p` is the body of a binder of `t` (a `Lam`,
/// `Pi` or `LetE` body). The parts are visited left to right; the first
/// error stops the walk.
pub fn map_children<E>(
    st: &mut Store,
    t: TmId,
    f: &mut dyn FnMut(&mut Store, TmId, bool) -> Result<TmId, E>,
) -> Result<TmId, E> {
    let v = st.tm_view(t);
    let all =
        |st: &mut Store, ts: Tms, f: &mut dyn FnMut(&mut Store, TmId, bool) -> Result<TmId, E>| {
            let items = st.tms_items(ts);
            let mut out = Vec::with_capacity(items.len());
            for x in items {
                out.push(f(st, x, false)?);
            }
            Ok::<_, E>(st.tms(&out))
        };
    let w = match v {
        View::App { f: g, args } => {
            let g = f(st, g, false)?;
            let mut args = st.args_items(args);
            for a in &mut args {
                *a = f(st, *a, false)?;
            }
            return Ok(mk::apps(st, g, args));
        }
        View::Lam { domain, body } => {
            let domain = f(st, domain, false)?;
            View::Lam {
                domain,
                body: f(st, body, true)?,
            }
        }
        View::Pi { domain, body } => {
            let domain = f(st, domain, false)?;
            View::Pi {
                domain,
                body: f(st, body, true)?,
            }
        }
        View::LetE { ty, value, body } => {
            let ty = f(st, ty, false)?;
            let value = f(st, value, false)?;
            View::LetE {
                ty,
                value,
                body: f(st, body, true)?,
            }
        }
        View::Field { t, f: n } => View::Field {
            t: f(st, t, false)?,
            f: n,
        },
        View::SetField { t, f: n, v } => {
            let t = f(st, t, false)?;
            View::SetField {
                t,
                f: n,
                v: f(st, v, false)?,
            }
        }
        View::Record { s, values } => View::Record {
            s,
            values: all(st, values, f)?,
        },
        View::Variant { s, v, values } => View::Variant {
            s,
            v,
            values: all(st, values, f)?,
        },
        View::IsBool { t, value } => View::IsBool {
            t: f(st, t, false)?,
            value,
        },
        View::Cases { s, t, r, u, arms } => {
            let t = f(st, t, false)?;
            let r = f(st, r, false)?;
            View::Cases {
                s,
                t,
                r,
                u,
                arms: all(st, arms, f)?,
            }
        }
        View::Model { t, r } => {
            let t = f(st, t, false)?;
            View::Model {
                t,
                r: f(st, r, false)?,
            }
        }
        _ => return Ok(t),
    };
    Ok(if w == v { t } else { st.tm(w) })
}

/// `t` with each index `i` free at binder depth `d` (`i >= d`) replaced
/// by `f(i - d, d)`. A part with no index free there is kept as it is. A
/// part `t` shares is rewritten once for each depth it occurs at, so what
/// `f` gives must depend on its arguments only.
pub fn map_free(
    st: &mut Store,
    t: TmId,
    d: u32,
    f: &mut dyn FnMut(&mut Store, u32, u32) -> TmId,
) -> TmId {
    TmId(map_free_in(st, t.0, d, f, &mut Default::default()))
}

/// [`map_free`] in a shape: a record's field is under a binder for each
/// field before it.
pub fn map_free_shape(
    st: &mut Store,
    s: ShapeId,
    d: u32,
    f: &mut dyn FnMut(&mut Store, u32, u32) -> TmId,
) -> ShapeId {
    ShapeId(map_free_in(st, s.0, d, f, &mut Default::default()))
}

fn map_free_in(
    st: &mut Store,
    id: Id,
    d: u32,
    f: &mut dyn FnMut(&mut Store, u32, u32) -> TmId,
    memo: &mut proverb_store::fx::FxMap<(Id, u32), Id>,
) -> Id {
    if st.info(id).loose() <= d {
        return id;
    }
    if let Some(i) = id.bound() {
        return f(st, i - d, d).0;
    }
    if let Some(&r) = memo.get(&(id, d)) {
        return r;
    }
    let r = st.map_children(id, &mut |st, c, under| {
        map_free_in(st, c, d + under, f, memo)
    });
    memo.insert((id, d), r);
    r
}

/// The shape `s`, found under `by` binders, outside them: none where it
/// names one of them.
pub fn unshift_shape(st: &mut Store, s: ShapeId, by: u32) -> Option<ShapeId> {
    if by == 0 {
        return Some(s);
    }
    let mut inner = false;
    let out = map_free_shape(st, s, 0, &mut |st, j, d| {
        if j < by {
            inner = true;
        }
        mk::bound(st, j.saturating_sub(by) + d)
    });
    (!inner).then_some(out)
}

/// The shape `s` moved under `by` more binders.
pub fn shift_shape(st: &mut Store, s: ShapeId, by: u32) -> ShapeId {
    if by == 0 {
        return s;
    }
    map_free_shape(st, s, 0, &mut |st, j, d| mk::bound(st, j + by + d))
}

/// `t`, `d` binders in, moved under `by` more binders outside those.
pub fn shift_at(st: &mut Store, t: TmId, by: u32, d: u32) -> TmId {
    if by == 0 {
        return t;
    }
    map_free(st, t, d, &mut |st, j, d| mk::bound(st, j + by + d))
}

/// `t` moved under `by` more binders.
pub fn shift(st: &mut Store, t: TmId, by: u32) -> TmId {
    shift_at(st, t, by, 0)
}

/// `t`, found under `by` binders, outside them: none where it names one
/// of them.
pub fn unshift(st: &mut Store, t: TmId, by: u32) -> Option<TmId> {
    let mut inner = false;
    let out = map_free(st, t, 0, &mut |st, j, d| {
        if j < by {
            inner = true;
        }
        mk::bound(st, j.saturating_sub(by) + d)
    });
    (!inner).then_some(out)
}

/// The body `t` of a binder with its variable replaced by `v`.
pub fn instantiate(st: &mut Store, t: TmId, v: TmId) -> TmId {
    map_free(st, t, 0, &mut |st, j, d| match j {
        0 => shift(st, v, d),
        j => mk::bound(st, j - 1 + d),
    })
}

/// `t`, `d` binders in, with each variable that `names` lists replaced by
/// the bound variable that many binders out: a record's field read as the
/// bound variable of a field before it (`types.logical.snapshot`).
pub fn bind_names(st: &mut Store, t: TmId, names: &[(Sym, u32)], d: u32) -> TmId {
    TmId(bind_names_in(st, t.0, names, d, &mut Default::default()))
}

/// [`bind_names`] in a shape: a record's field is under a binder for each
/// field before it.
pub fn bind_names_shape(st: &mut Store, s: ShapeId, names: &[(Sym, u32)], d: u32) -> ShapeId {
    ShapeId(bind_names_in(st, s.0, names, d, &mut Default::default()))
}

fn bind_names_in(
    st: &mut Store,
    id: Id,
    names: &[(Sym, u32)],
    d: u32,
    memo: &mut proverb_store::fx::FxMap<(Id, u32), Id>,
) -> Id {
    if names.is_empty() || !st.info(id).has_var() {
        return id;
    }
    if let Some(x) = id.var() {
        return match names.iter().find(|(y, _)| *y == x) {
            Some((_, k)) => mk::bound(st, k + d).0,
            None => id,
        };
    }
    if let Some(&r) = memo.get(&(id, d)) {
        return r;
    }
    let r = st.map_children(id, &mut |st, c, under| {
        bind_names_in(st, c, names, d + under, memo)
    });
    memo.insert((id, d), r);
    r
}

/// The shape `s` with each variable that `names` lists replaced by its term,
/// moved under the binders the variable is under.
pub fn inst_names_shape(st: &mut Store, s: ShapeId, names: &[(Sym, TmId)]) -> ShapeId {
    fn at(
        st: &mut Store,
        id: Id,
        names: &[(Sym, TmId)],
        d: u32,
        memo: &mut proverb_store::fx::FxMap<(Id, u32), Id>,
    ) -> Id {
        if !st.info(id).has_var() {
            return id;
        }
        if let Some(x) = id.var() {
            return match names.iter().find(|(y, _)| *y == x) {
                Some((_, t)) => shift(st, *t, d).0,
                None => id,
            };
        }
        if let Some(&r) = memo.get(&(id, d)) {
            return r;
        }
        let r = st.map_children(id, &mut |st, c, under| at(st, c, names, d + under, memo));
        memo.insert((id, d), r);
        r
    }
    if names.is_empty() {
        return s;
    }
    ShapeId(at(st, s.0, names, 0, &mut Default::default()))
}

/// Whether `t`, `d` binders in, mentions one of the `n` bound variables
/// nearest outside it.
pub fn bound_below(st: &Store, t: TmId, n: u32, d: u32) -> bool {
    bound_below_in(st, t.0, n, d, &mut Default::default())
}

/// [`bound_below`] in a shape: a record's field is under a binder for each
/// field before it.
pub fn shape_bound_below(st: &Store, s: ShapeId, n: u32, d: u32) -> bool {
    bound_below_in(st, s.0, n, d, &mut Default::default())
}

/// `seen` holds the parts already known to mention none, by their depth.
fn bound_below_in(
    st: &Store,
    id: Id,
    n: u32,
    d: u32,
    seen: &mut proverb_store::fx::FxMap<(Id, u32), ()>,
) -> bool {
    if n == 0 || st.info(id).loose() <= d {
        return false;
    }
    if let Some(i) = id.bound() {
        return d <= i && i < d + n;
    }
    if seen.insert((id, d), ()).is_some() {
        return false;
    }
    let mut found = false;
    st.children_under(id, &mut |c, under| {
        found = found || bound_below_in(st, c, n, d + under, seen);
    });
    found
}

/// Whether `found` holds of a node of `t`. Each stored node is read once,
/// however often the term repeats it. Stops at the first, and leaves out a
/// node whose [`Info`] `skip` accepts with everything in it.
fn any_node(
    st: &Store,
    t: Id,
    skip: &dyn Fn(Info) -> bool,
    found: &mut dyn FnMut(Id) -> bool,
) -> bool {
    let mut seen = std::collections::HashSet::new();
    let mut todo = vec![t];
    while let Some(id) = todo.pop() {
        if skip(st.info(id)) || !seen.insert(id) {
            continue;
        }
        if found(id) {
            return true;
        }
        st.children(id, &mut |c| todo.push(c));
    }
    false
}

/// The structs and enums whose snapshot types the term or shape `t` writes.
pub fn named_shapes(st: &Store, t: Id) -> std::collections::BTreeSet<Sym> {
    let mut out = std::collections::BTreeSet::new();
    any_node(st, t, &|_| false, &mut |id| {
        out.extend(shape_named(st, id));
        false
    });
    out
}

/// Adds the names of the variables that the term or shape `t` mentions.
pub fn variables(st: &Store, t: Id, out: &mut std::collections::BTreeSet<String>) {
    any_node(st, t, &|i| !i.has_var(), &mut |id| {
        out.extend(id.var().map(|x| st.name(x).to_string()));
        false
    });
}

/// The struct, enum or union whose snapshot type the shape `id` is, if it is
/// one by its name.
fn shape_named(st: &Store, id: Id) -> Option<Sym> {
    match st.form(id)? {
        (tag::SHAPE_NAMED, &[name, _]) => Some(Sym(name)),
        _ => None,
    }
}

/// The constant that `id` is, or the struct, enum or union whose snapshot
/// type it is.
fn named(st: &Store, id: Id) -> Option<Sym> {
    match st.kernel_view(id) {
        Some(Kernel::Constant { name, .. }) => Some(name),
        Some(_) => None,
        None => shape_named(st, id),
    }
}

/// The names of the constants the term `t` mentions, a snapshot type by its
/// struct, enum or union.
pub fn constants(st: &Store, t: Id) -> std::collections::BTreeSet<&str> {
    let mut out = std::collections::BTreeSet::new();
    any_node(st, t, &|_| false, &mut |id| {
        out.extend(named(st, id).map(|s| st.name(s)));
        false
    });
    out
}

/// Whether `name` is one of the [`constants`] of `t`.
pub fn names_constant(st: &Store, t: TmId, name: &str) -> bool {
    any_node(st, t.0, &|_| false, &mut |id| {
        named(st, id).is_some_and(|s| st.name(s) == name)
    })
}

// Reading and writing programs as JSON trees.
//
// Programs travel to and from the Lean model, the corpus and tests as
// JSON in which a term is a tree (`Tm`). Serde gives a value's
// `Serialize` no way to reach a store, so [`with_store`] lends one for
// the length of a single reading or writing, and a term id reads and
// writes itself through it as the tree it is. Nothing else reaches a
// store this way: every other use takes the store as an argument.

thread_local! {
    static SERDE_STORE: std::cell::RefCell<Option<Store>> = const { std::cell::RefCell::new(None) };
    /// Set inside [`with_ids`] and [`Packed`].
    static SERDE_IDS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The sealed store being read from, inside [`with_stored`].
    static SERDE_STORED: std::cell::RefCell<Option<Arc<Store>>> =
        const { std::cell::RefCell::new(None) };
    /// The ids of the value that a [`Packed`] writes or reads.
    static SERDE_PACKED: std::cell::RefCell<Option<Listed>> =
        const { std::cell::RefCell::new(None) };
}

/// The term ids and the shape ids of a value, each in the order in which it
/// writes them, with the place of the next one to read. They are apart
/// because an id has no bit left to say which it is.
#[derive(Default)]
struct Listed {
    terms: (Vec<TmId>, usize),
    shapes: (Vec<ShapeId>, usize),
}

/// A value in little memory: its bytes, and apart from them its term and
/// shape ids, so that these can be replaced without reading it.
#[derive(Clone, PartialEq, Eq)]
pub struct Packed {
    bytes: std::sync::Arc<[u8]>,
    terms: Box<[TmId]>,
    shapes: Box<[ShapeId]>,
}

impl Packed {
    pub fn new(value: &impl serde::Serialize) -> Self {
        let write = || postcard::to_allocvec(value);
        let (bytes, listed) = Self::with(Listed::default(), write);
        Self {
            bytes: bytes.expect("any value can be written").into(),
            terms: listed.terms.0.into(),
            shapes: listed.shapes.0.into(),
        }
    }

    pub fn read<T: serde::de::DeserializeOwned>(&self) -> T {
        let listed = Listed {
            terms: (self.terms.to_vec(), 0),
            shapes: (self.shapes.to_vec(), 0),
        };
        let (value, _) = Self::with(listed, || postcard::from_bytes(&self.bytes));
        value.expect("it was written so")
    }

    /// Replace every term and shape id of the value.
    pub fn ids(&mut self, m: &mut dyn super::ids::Ids) {
        self.terms.iter_mut().for_each(|t| *t = m.tm(*t));
        self.shapes.iter_mut().for_each(|s| *s = m.shape(*s));
    }

    /// Run `f` with these ids to read, or none and those it writes.
    fn with<R>(ids: Listed, f: impl FnOnce() -> R) -> (R, Listed) {
        struct Before(bool);
        impl Drop for Before {
            fn drop(&mut self) {
                SERDE_IDS.set(self.0);
                SERDE_PACKED.set(None);
            }
        }
        let _before = Before(SERDE_IDS.replace(true));
        assert!(SERDE_PACKED.replace(Some(ids)).is_none());
        let value = f();
        let ids = SERDE_PACKED.take().expect("nothing else takes them");
        (value, ids)
    }

    /// The ids of the value that is being written or read, if one is.
    fn listed<R>(f: impl FnOnce(&mut Listed) -> R) -> Option<R> {
        SERDE_PACKED.with_borrow_mut(|listed| listed.as_mut().map(f))
    }

    fn next<T: Copy>((ids, next): &mut (Vec<T>, usize)) -> T {
        *next += 1;
        ids[*next - 1]
    }
}

/// Runs `f` with `st` lent as [`with_store`] does, but a term or shape id
/// reads and writes itself as its number in `st`, and every field is
/// written, empty ones too: the stored form of a program over a stored
/// store (a library's file), in a format that is not self-describing. An
/// id read back must name a node of its sort in `st`.
pub fn with_ids<R>(st: &mut Store, f: impl FnOnce() -> R) -> R {
    lend(st, true, None, f)
}

/// Runs `f`, which reads what [`with_ids`] wrote with a store that is now
/// `st`: a shared term read keeps its place in `st`, and is made a tree
/// only when one is asked for ([`Shared`]).
pub fn with_stored<R>(st: &Arc<Store>, f: impl FnOnce() -> R) -> R {
    let mut over = Store::over_sealed(st.clone());
    lend(&mut over, true, Some(st.clone()), f)
}

/// The name an id's number is written under ([`with_ids`]), for a reader of
/// values that has to tell it from other numbers. Formats leave it out.
pub(super) const STORED_ID: &str = "StoredId";

/// Whether ids are read and written as numbers ([`with_ids`]).
pub fn as_ids() -> bool {
    SERDE_IDS.with(|c| c.get())
}

/// The default universe of a case analysis's family: `Sort 1`, types.
pub fn sort_one() -> crate::proof_kernel::Level {
    1.into()
}

/// Whether a case analysis's universe may be left out when written: it is
/// the default, as [`omit_false`].
pub fn omit_one(u: &crate::proof_kernel::Level) -> bool {
    *u == 1.into() && !as_ids()
}

/// Whether a `false` field may be left out when written: only in the
/// tree form ([`with_ids`] writes every field).
pub fn omit_false(b: &bool) -> bool {
    !*b && !as_ids()
}

/// Whether a missing value may be left out when written, as [`omit_false`].
pub fn omit_none<T>(v: &Option<T>) -> bool {
    v.is_none() && !as_ids()
}

/// Whether scalars aligned to their size may go unsaid when written, as
/// [`omit_false`].
pub fn omit_natural(a: &proverb_target::ScalarAlign) -> bool {
    *a == proverb_target::ScalarAlign::NATURAL && !as_ids()
}

/// Whether an empty list may be left out when written, as [`omit_false`].
pub fn omit_empty<T>(v: &[T]) -> bool {
    v.is_empty() && !as_ids()
}

/// Whether what follows from a program's declarations is left out when
/// written, as [`omit_false`].
pub fn omit_derived<T>(_: &T) -> bool {
    !as_ids()
}

/// The id numbered `n` in the lent store, if it names a node of `sort`.
fn stored_id(n: u32, sort: Sort) -> Result<Id, String> {
    lent(|st| st.find(n, sort)).ok_or_else(|| format!("{n} is not a stored {sort:?} id"))
}

/// Runs `f` with `st` lent to the reading and writing of term ids: the
/// one way a [`TmId`] or [`ShapeId`] serializes (as its tree) or
/// deserializes (interned in `st`). The store moves in for the call and
/// back out after, also when `f` panics.
pub fn with_store<R>(st: &mut Store, f: impl FnOnce() -> R) -> R {
    lend(st, false, None, f)
}

// The encoding belongs to the lent store. In particular, a portable tree
// written while encoding a library must never inherit its numeric ID mode.
fn lend<R>(st: &mut Store, numeric: bool, stored: Option<Arc<Store>>, f: impl FnOnce() -> R) -> R {
    struct Restore<'a> {
        st: &'a mut Store,
        outer: Option<Store>,
        numeric: bool,
        stored: Option<Arc<Store>>,
    }
    impl Drop for Restore<'_> {
        fn drop(&mut self) {
            SERDE_IDS.with(|c| c.set(self.numeric));
            SERDE_STORED.with(|c| c.replace(self.stored.take()));
            let lent = SERDE_STORE.with(|c| c.replace(self.outer.take()));
            *self.st = lent.expect("the lent store is back");
        }
    }
    let outer = SERDE_STORE.with(|c| c.replace(Some(std::mem::take(st))));
    let numeric = SERDE_IDS.with(|c| c.replace(numeric));
    let stored = SERDE_STORED.with(|c| c.replace(stored));
    let _restore = Restore {
        st,
        outer,
        numeric,
        stored,
    };
    f()
}

fn lent<R>(f: impl FnOnce(&mut Store) -> R) -> R {
    SERDE_STORE.with(|c| {
        let mut b = c.borrow_mut();
        f(b.as_mut()
            .expect("a term id read or written outside `with_store`"))
    })
}

impl serde::Serialize for TmId {
    fn serialize<S: serde::Serializer>(&self, ser: S) -> Result<S::Ok, S::Error> {
        if as_ids() {
            return match Packed::listed(|l| l.terms.0.push(*self)) {
                Some(()) => ser.serialize_unit(),
                None => ser.serialize_newtype_struct(STORED_ID, &self.0.0),
            };
        }
        lent(|st| unfold(st, *self)).serialize(ser)
    }
}

impl<'de> serde::Deserialize<'de> for TmId {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<TmId, D::Error> {
        if as_ids() {
            if let Some(t) = Packed::listed(|l| Packed::next(&mut l.terms)) {
                return Ok(t);
            }
            let n = u32::deserialize(de)?;
            return stored_id(n, Sort::Term)
                .map(TmId)
                .map_err(serde::de::Error::custom);
        }
        let t = Tm::deserialize(de)?;
        lent(|st| intern(st, &t)).map_err(serde::de::Error::custom)
    }
}

// A shared term is written as a term id is: as its tree, or as its id in
// the lent store.
impl<T: Tree + serde::Serialize> serde::Serialize for Shared<T> {
    fn serialize<S: serde::Serializer>(&self, ser: S) -> Result<S::Ok, S::Error> {
        if as_ids() {
            let id = lent(|st| self.intern(st));
            let id = id.map_err(serde::ser::Error::custom)?;
            return ser.serialize_newtype_struct(STORED_ID, &id.0);
        }
        (**self).serialize(ser)
    }
}

impl<'de, T: Tree + serde::Deserialize<'de>> serde::Deserialize<'de> for Shared<T> {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Shared<T>, D::Error> {
        if !as_ids() {
            return T::deserialize(de).map(Shared::from);
        }
        let n = u32::deserialize(de)?;
        let id = stored_id(n, Sort::Term).map_err(serde::de::Error::custom)?;
        let stored = SERDE_STORED.with(|c| c.borrow().clone());
        let term = match stored {
            Some(st) => Shared::stored(st, id),
            None => lent(|st| T::is_in(st, id).then(|| T::unfold(st, id).into())),
        };
        term.ok_or_else(|| {
            serde::de::Error::custom(format!("{n} is the id of a term of another kind"))
        })
    }
}

impl serde::Serialize for ShapeId {
    fn serialize<S: serde::Serializer>(&self, ser: S) -> Result<S::Ok, S::Error> {
        if as_ids() {
            return match Packed::listed(|l| l.shapes.0.push(*self)) {
                Some(()) => ser.serialize_unit(),
                None => ser.serialize_newtype_struct(STORED_ID, &self.0.0),
            };
        }
        lent(|st| unfold_shape(st, *self)).serialize(ser)
    }
}

impl<'de> serde::Deserialize<'de> for ShapeId {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<ShapeId, D::Error> {
        if as_ids() {
            if let Some(s) = Packed::listed(|l| Packed::next(&mut l.shapes)) {
                return Ok(s);
            }
            let n = u32::deserialize(de)?;
            return stored_id(n, Sort::Shape)
                .map(ShapeId)
                .map_err(serde::de::Error::custom);
        }
        let sh = Shape::deserialize(de)?;
        lent(|st| intern_shape(st, &sh)).map_err(serde::de::Error::custom)
    }
}

/// Whether `id` is a term's node (not a shape's).
pub fn is_tm(s: &Store, id: Id) -> bool {
    s.sort_of(id) == Sort::Term
}

/// Parse JSON with no nesting limit: a program's statements nest, one
/// inside the next, as deep as the program is long.
pub fn from_json<T: serde::de::DeserializeOwned>(text: &str) -> serde_json::Result<T> {
    let mut de = serde_json::Deserializer::from_str(text);
    de.disable_recursion_limit();
    let value = T::deserialize(&mut de)?;
    de.end()?;
    Ok(value)
}

/// The terms in a JSON value: each object that reads as a term, outermost
/// first, its own subterms not listed again. For tests and differential
/// checks over exported programs.
pub fn terms_in_json(v: &serde_json::Value, out: &mut Vec<Tm>) {
    use serde_json::Value;
    if v.is_object()
        && let Ok(t) = serde_json::from_value::<Tm>(v.clone())
    {
        out.push(t);
        return;
    }
    match v {
        Value::Array(xs) => xs.iter().for_each(|x| terms_in_json(x, out)),
        Value::Object(m) => m.values().for_each(|x| terms_in_json(x, out)),
        _ => {}
    }
}

/// Every term of the exported chapter 13 corpus, for tests.
#[cfg(test)]
pub(crate) fn corpus_terms_for_tests() -> Vec<Tm> {
    tests::corpus_terms()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13::terms::terms_in_json;
    use std::sync::Arc;

    #[test]
    fn current_field_reads_select_a_checked_component_only() {
        let st = &mut Store::new();
        let nat = mk::c(st, "Nat", &[]);
        let scalar = mk::scalar(st, nat);
        let shape = mk::record_shape(st, "Pair", &[("a".into(), scalar), ("b".into(), scalar)]);
        let a = mk::nat(st, 7);
        let b = mk::nat(st, 42);
        let pair = mk::record(st, shape, &[a, b]);
        let now = mk::now(st, 0, "p");
        let read = mk::field(st, now, "b");
        let none = &LayeredVec::new();
        assert_eq!(fill(st, read, none, &[(0, pair)]), b);
        assert_eq!(fill(st, read, none, &[(1, pair)]), read);
        let written = mk::field(st, pair, "b");
        assert_eq!(fill(st, written, none, &[(0, pair)]), written);
        let missing = mk::field(st, now, "missing");
        assert_eq!(
            fill(st, missing, none, &[(0, pair)]),
            mk::field(st, pair, "missing")
        );
    }

    pub(super) fn corpus_terms() -> Vec<Tm> {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../litmus-chapter13");
        let mut out = vec![];
        let mut paths: Vec<_> = std::fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|e| e == "json"))
            .collect();
        paths.sort();
        for p in paths {
            let text = std::fs::read_to_string(&p).unwrap();
            terms_in_json(&from_json(&text).unwrap(), &mut out);
        }
        out
    }

    /// `t` with each variable made a hole or a capture, by its name's
    /// length: what filling then replaces.
    fn holed(t: &Tm) -> Tm {
        let mut vars = vec![];
        collect_vars(t, &mut vars);
        let s: Vec<(String, Tm)> = vars
            .iter()
            .map(|x| {
                let id = x.len() as u32 % 4;
                let h = if x.len() % 2 == 0 {
                    Tm::Hole { id }
                } else {
                    Tm::Now { id, x: x.clone() }
                };
                (x.clone(), h)
            })
            .collect();
        t.subst(&s)
    }

    fn collect_vars(t: &Tm, out: &mut Vec<String>) {
        let found = std::cell::RefCell::new(vec![]);
        let _ = t.any_var(&|x| {
            found.borrow_mut().push(x.to_string());
            false
        });
        out.extend(found.into_inner());
    }

    /// The store's substitution, filling, holes and variables agree with
    /// the tree's on every corpus term.
    #[test]
    fn store_walks_agree_with_tree_walks() {
        let terms = corpus_terms();
        let mut st = Store::new();
        let seven = Tm::Nat { n: "7".into() };
        let seven_id = intern(&mut st, &seven).unwrap();
        let mut checked = 0;
        for t in &terms {
            let id = intern(&mut st, t).unwrap();
            let mut vars = vec![];
            collect_vars(t, &mut vars);
            // substitution of every other variable
            let s: Vec<(String, Tm)> = vars
                .iter()
                .step_by(2)
                .map(|x| (x.clone(), seven.clone()))
                .collect();
            let ss: Vec<(Sym, TmId)> = s.iter().map(|(x, _)| (st.sym(x), seven_id)).collect();
            let got = subst(&mut st, id, &ss);
            assert_eq!(unfold(&st, got), t.subst(&s));
            // variables
            for x in &vars {
                assert!(any_var(&st, id, &|y| y == x));
            }
            assert_eq!(any_var(&st, id, &|_| true), !vars.is_empty());
            // holes, then filling some of them
            let h = holed(t);
            let hid = intern(&mut st, &h).unwrap();
            let want: Vec<(u32, Option<String>)> = h.holes();
            let have: Vec<(u32, Option<String>)> = holes(&st, hid)
                .into_iter()
                .map(|(i, x)| (i, x.map(|x| st.name(x).to_string())))
                .collect();
            assert_eq!(have, want);
            let fs = vec![(1, seven.clone()), (2, seven.clone())];
            let fids = vec![(1, seven_id), (2, seven_id)];
            let got = fill(&mut st, hid, &LayeredVec::new(), &fids);
            assert_eq!(unfold(&st, got), h.fill(&fs));
            checked += 1;
        }
        assert!(checked > 1000);
    }

    /// A hole keeps its request under a new number, while filling it takes
    /// the request away.
    #[test]
    fn a_renumbered_hole_keeps_its_request() {
        let app = |f: Tm, a: Tm| Tm::App {
            f: Arc::new(f),
            a: Arc::new(a),
        };
        let hole = |id| Tm::Hole { id };
        let step = || Tm::Const {
            name: "step".into(),
            levels: vec![],
        };
        // hole 1 asked of `step`, whose own proof is hole 2, beside hole 3
        let asked = |outer, inner| app(hole(outer), app(step(), hole(inner)));
        let t = app(app(step(), asked(1, 2)), hole(3));
        let ids = [(1, 11), (2, 12)];
        assert_eq!(t.renumber(&ids), app(app(step(), asked(11, 12)), hole(3)));
        // a hole that keeps its number still has its request read
        assert_eq!(
            t.renumber(&[(2, 12)]),
            app(app(step(), asked(1, 12)), hole(3))
        );
        assert_eq!(
            t.fill(&[(1, hole(11))]),
            app(app(step(), hole(11)), hole(3))
        );
        let now = |id| Tm::Now { id, x: "x".into() };
        assert_eq!(now(1).renumber(&ids), now(11));
    }

    #[test]
    fn term_ids_read_and_write_as_trees() {
        let t: Tm =
            serde_json::from_str(r#"{"app":{"f":{"var":{"x":"f"}},"a":{"nat":{"n":"3"}}}}"#)
                .unwrap();
        let mut st = Store::new();
        let id = intern(&mut st, &t).unwrap();
        let text = with_store(&mut st, || serde_json::to_string(&vec![id, id]).unwrap());
        assert_eq!(text, serde_json::to_string(&vec![t.clone(), t]).unwrap());
        let back: Vec<TmId> = with_store(&mut st, || serde_json::from_str(&text).unwrap());
        assert_eq!(back, vec![id, id]);
    }

    #[test]
    fn nested_encodings_restore_both_store_and_mode() {
        let mut a = Store::new();
        let mut b = Store::new();
        let first = mk::var(&mut a, "first");
        let second = mk::var(&mut b, "second");
        let encode = |id| serde_json::to_string(&id).unwrap();
        let expected = with_store(&mut b, || encode(second));
        with_ids(&mut a, || {
            let numeric = encode(first);
            assert_ne!(numeric, expected);
            assert_eq!(with_store(&mut b, || encode(second)), expected);
            assert_eq!(encode(first), numeric);
        });
        with_store(&mut a, || {
            let tree = encode(first);
            assert_ne!(tree, expected);
            with_ids(&mut b, || assert!(as_ids()));
            assert_eq!(encode(first), tree);
        });
    }

    #[test]
    fn corpus_terms_come_back_from_a_written_store() {
        let terms = corpus_terms();
        assert!(terms.len() > 1000, "the corpus has terms: {}", terms.len());
        let mut s = Store::new();
        let ids: Vec<TmId> = terms.iter().map(|t| intern(&mut s, t).unwrap()).collect();
        let back = Store::over_sealed(Arc::new(Store::read(&s.write()).unwrap()));
        for (t, id) in terms.iter().zip(&ids) {
            assert_eq!(&unfold(&back, *id), t);
        }
        // equal terms have one id
        let mut again = Store::new();
        for (t, id) in terms.iter().zip(&ids) {
            assert_eq!(intern(&mut again, t).unwrap(), *id);
        }
    }
}
