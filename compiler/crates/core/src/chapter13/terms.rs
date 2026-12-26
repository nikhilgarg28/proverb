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
use proverb_store::terms::{Id, Info, List, Node, Store, Sym, numeral, tag};
use std::sync::Arc;

/// A Core term: the id of its node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TmId(pub Id);

impl From<Id> for TmId {
    fn from(i: Id) -> TmId {
        TmId(i)
    }
}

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
    App {
        f: TmId,
        a: TmId,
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
        n: Sym,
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

fn node(tag: u32, ops: [u32; 3]) -> Node {
    Node { tag, ops }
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
        let n = match v {
            View::Var { x } => node(tag::VAR, [x.0, 0, 0]),
            View::Bound { i } => node(tag::BOUND, [i, 0, 0]),
            View::Sort { u } => node(tag::SORT, [u, 0, 0]),
            View::Const { name, levels } => node(tag::CONSTANT, [name.0, levels.0, 0]),
            View::App { f, a } => node(tag::APP, [f.0.0, a.0.0, 0]),
            View::Lam { domain, body } => node(tag::LAM, [domain.0.0, body.0.0, 0]),
            View::Pi { domain, body } => node(tag::PI, [domain.0.0, body.0.0, 0]),
            View::LetE { ty, value, body } => node(tag::LET_E, [ty.0.0, value.0.0, body.0.0]),
            View::Nat { n } => {
                assert!(numeral(self.name(n)), "a numeral as stored");
                node(tag::NAT, [n.0, 0, 0])
            }
            View::Field { t, f } => node(tag::FIELD, [t.0.0, f.0, 0]),
            View::SetField { t, f, v } => node(tag::SET_FIELD, [t.0.0, f.0, v.0.0]),
            View::Record { s, values } => {
                let l = self.whole(values);
                node(tag::RECORD, [s.0.0, l.0, 0])
            }
            View::Variant { s, v, values } => {
                let l = self.whole(values);
                node(tag::VARIANT, [s.0.0, v.0, l.0])
            }
            View::IsBool { t, value } => node(tag::IS_BOOL, [t.0.0, u32::from(value), 0]),
            View::ShapeTy { s } => node(tag::SHAPE_TY, [s.0.0, 0, 0]),
            View::Cases { s, t, r, u, arms } => {
                let sort = self.tm(View::Sort { u });
                let mut items = vec![sort, r];
                items.extend(self.tms_items(arms));
                let l = self.tms(&items);
                node(tag::CASES, [s.0.0, t.0.0, l.list.0])
            }
            View::Model { t, r } => node(tag::MODEL, [t.0.0, r.0.0, 0]),
            View::Unrepresented { what } => node(tag::UNREPRESENTED, [what.0, 0, 0]),
            View::Hole { id } => node(tag::HOLE, [id, 0, 0]),
            View::Now { id, x } => node(tag::NOW, [id, x.0, 0]),
            View::Local {
                level,
                ty,
                value: None,
            } => node(tag::LOCAL, [level, ty.0.0, 0]),
            View::Local {
                level,
                ty,
                value: Some(value),
            } => node(tag::LOCAL_LET, [level, ty.0.0, value.0.0]),
        };
        TmId(self.mk_node(n))
    }

    fn tm_view(&self, t: TmId) -> View {
        let n = self.node(t.0);
        let [a, b, c] = n.ops;
        let id = |x: u32| TmId(Id(x));
        let all = |x: u32| Tms {
            list: List(x),
            skip: 0,
        };
        match n.tag {
            tag::VAR => View::Var { x: Sym(a) },
            tag::BOUND => View::Bound { i: a },
            tag::SORT => View::Sort { u: a },
            tag::CONSTANT => View::Const {
                name: Sym(a),
                levels: List(b),
            },
            tag::APP => View::App { f: id(a), a: id(b) },
            tag::LAM => View::Lam {
                domain: id(a),
                body: id(b),
            },
            tag::PI => View::Pi {
                domain: id(a),
                body: id(b),
            },
            tag::LET_E => View::LetE {
                ty: id(a),
                value: id(b),
                body: id(c),
            },
            tag::NAT => View::Nat { n: Sym(a) },
            tag::LOCAL | tag::LOCAL_LET => View::Local {
                level: a,
                ty: id(b),
                value: (n.tag == tag::LOCAL_LET).then(|| id(c)),
            },
            tag::FIELD => View::Field {
                t: id(a),
                f: Sym(b),
            },
            tag::SET_FIELD => View::SetField {
                t: id(a),
                f: Sym(b),
                v: id(c),
            },
            tag::RECORD => View::Record {
                s: ShapeId(Id(a)),
                values: all(b),
            },
            tag::VARIANT => View::Variant {
                s: ShapeId(Id(a)),
                v: Sym(b),
                values: all(c),
            },
            tag::IS_BOOL => View::IsBool {
                t: id(a),
                value: b == 1,
            },
            tag::SHAPE_TY => View::ShapeTy { s: ShapeId(Id(a)) },
            tag::CASES => {
                let items = self.items(List(c));
                let [sort, r, ..] = items[..] else {
                    panic!("a stored case analysis has its sort and family")
                };
                View::Cases {
                    s: ShapeId(Id(a)),
                    t: id(b),
                    r: id(r),
                    u: self.node(Id(sort)).ops[0],
                    arms: Tms {
                        list: List(c),
                        skip: 2,
                    },
                }
            }
            tag::MODEL => View::Model { t: id(a), r: id(b) },
            tag::UNREPRESENTED => View::Unrepresented { what: Sym(a) },
            tag::HOLE => View::Hole { id: a },
            tag::NOW => View::Now { id: a, x: Sym(b) },
            t => unreachable!("a term id names a term, not a node of tag {t}"),
        }
    }

    fn shape(&mut self, v: ShapeView) -> ShapeId {
        let n = match v {
            ShapeView::Scalar { r#type } => node(tag::SHAPE_SCALAR, [r#type.0.0, 0, 0]),
            ShapeView::Proof { prop } => node(tag::SHAPE_PROOF, [prop.0.0, 0, 0]),
            ShapeView::Record { name, fields } => node(tag::SHAPE_RECORD, [name.0, fields.0.0, 0]),
            ShapeView::Named { name, args } => {
                let args = self.whole(args);
                node(tag::SHAPE_NAMED, [name.0, args.0, 0])
            }
        };
        ShapeId(self.mk_node(n))
    }

    fn shape_view(&self, s: ShapeId) -> ShapeView {
        let n = self.node(s.0);
        let [a, b, _] = n.ops;
        match n.tag {
            tag::SHAPE_SCALAR => ShapeView::Scalar {
                r#type: TmId(Id(a)),
            },
            tag::SHAPE_PROOF => ShapeView::Proof { prop: TmId(Id(a)) },
            tag::SHAPE_RECORD => ShapeView::Record {
                name: Sym(a),
                fields: Parts(List(b)),
            },
            tag::SHAPE_NAMED => ShapeView::Named {
                name: Sym(a),
                args: Tms {
                    list: List(b),
                    skip: 0,
                },
            },
            t => unreachable!("a shape id names a shape, not a node of tag {t}"),
        }
    }

    fn tms(&mut self, items: &[TmId]) -> Tms {
        let raw: Vec<u32> = items.iter().map(|t| t.0.0).collect();
        Tms {
            list: self.list(&raw),
            skip: 0,
        }
    }

    fn tms_items(&self, l: Tms) -> Vec<TmId> {
        self.items(l.list)
            .into_iter()
            .skip(l.skip as usize)
            .map(|i| TmId(Id(i)))
            .collect()
    }

    fn parts(&mut self, items: &[(Sym, ShapeId)]) -> Parts {
        let raw: Vec<u32> = items
            .iter()
            .map(|(f, s)| self.mk_node(node(tag::SHAPE_PART, [f.0, s.0.0, 0])).0)
            .collect();
        Parts(self.list(&raw))
    }

    fn parts_items(&self, p: Parts) -> Vec<(Sym, ShapeId)> {
        self.items(p.0)
            .into_iter()
            .map(|i| {
                let [f, s, _] = self.node(Id(i)).ops;
                (Sym(f), ShapeId(Id(s)))
            })
            .collect()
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
        st.tm(View::App { f, a })
    }
    pub fn apps(st: &mut Store, f: TmId, xs: impl IntoIterator<Item = TmId>) -> TmId {
        xs.into_iter().fold(f, |f, a| app(st, f, a))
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
        let n = st.sym(&n.to_string());
        st.tm(View::Nat { n })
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
    /// `t`'s head and arguments, the head not an application.
    pub fn spine(st: &Store, t: TmId) -> (TmId, Vec<TmId>) {
        let mut args = vec![];
        let mut h = t;
        while let View::App { f, a } = st.tm_view(h) {
            args.push(a);
            h = f;
        }
        args.reverse();
        (h, args)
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
/// decimal digits, or a number past 32 bits, is refused.
pub fn intern(s: &mut Store, t: &Tm) -> Result<TmId, String> {
    Ok(match t {
        Tm::Var { x } => {
            let x = s.sym(x);
            s.tm(View::Var { x })
        }
        Tm::Bound { i } => s.tm(View::Bound { i: *i }),
        Tm::Sort { u } => s.tm(View::Sort { u: *u }),
        Tm::Const { name, levels } => {
            let (name, levels) = (s.sym(name), s.list(levels));
            s.tm(View::Const { name, levels })
        }
        Tm::App { f, a } => {
            let (f, a) = (intern(s, f)?, intern(s, a)?);
            s.tm(View::App { f, a })
        }
        Tm::Lam { domain, body } => {
            let (domain, body) = (intern(s, domain)?, intern(s, body)?);
            s.tm(View::Lam { domain, body })
        }
        Tm::Pi { domain, body } => {
            let (domain, body) = (intern(s, domain)?, intern(s, body)?);
            s.tm(View::Pi { domain, body })
        }
        Tm::LetE { ty, value, body } => {
            let (ty, value, body) = (intern(s, ty)?, intern(s, value)?, intern(s, body)?);
            s.tm(View::LetE { ty, value, body })
        }
        Tm::Nat { n } if numeral(n) => {
            let n = s.sym(n);
            s.tm(View::Nat { n })
        }
        Tm::Nat { .. } => return Err("invalid natural literal".into()),
        Tm::Field { t, f } => {
            let t = intern(s, t)?;
            let f = s.sym(f);
            s.tm(View::Field { t, f })
        }
        Tm::SetField { t, f, v } => {
            let t = intern(s, t)?;
            let f = s.sym(f);
            let v = intern(s, v)?;
            s.tm(View::SetField { t, f, v })
        }
        Tm::Record { s: sh, values } => {
            let sh = intern_shape(s, sh)?;
            let values = intern_all(s, values)?;
            s.tm(View::Record { s: sh, values })
        }
        Tm::Variant { s: sh, v, values } => {
            let sh = intern_shape(s, sh)?;
            let v = s.sym(v);
            let values = intern_all(s, values)?;
            s.tm(View::Variant { s: sh, v, values })
        }
        Tm::IsBool { t, value } => {
            let t = intern(s, t)?;
            s.tm(View::IsBool { t, value: *value })
        }
        Tm::ShapeTy { s: sh } => {
            let sh = intern_shape(s, sh)?;
            s.tm(View::ShapeTy { s: sh })
        }
        Tm::Cases {
            s: sh,
            t,
            r,
            u,
            arms,
        } => {
            let sh = intern_shape(s, sh)?;
            let (t, r) = (intern(s, t)?, intern(s, r)?);
            let sort = s.tm(View::Sort { u: *u });
            let mut items = vec![sort, r];
            for a in arms {
                items.push(intern(s, a)?);
            }
            let list = s.tms(&items).list;
            s.tm(View::Cases {
                s: sh,
                t,
                r,
                u: *u,
                arms: Tms { list, skip: 2 },
            })
        }
        Tm::Model { t, r } => {
            let (t, r) = (intern(s, t)?, intern(s, r)?);
            s.tm(View::Model { t, r })
        }
        Tm::Unrepresented { what } => {
            let what = s.sym(what);
            s.tm(View::Unrepresented { what })
        }
        Tm::Hole { id } => s.tm(View::Hole { id: *id }),
        Tm::Now { id, x } => {
            let x = s.sym(x);
            s.tm(View::Now { id: *id, x })
        }
    })
}

fn intern_all(s: &mut Store, ts: &[Tm]) -> Result<Tms, String> {
    let items = ts
        .iter()
        .map(|t| intern(s, t))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(s.tms(&items))
}

/// The id of shape `sh` in `s`, putting in what `s` lacks.
pub fn intern_shape(s: &mut Store, sh: &Shape) -> Result<ShapeId, String> {
    Ok(match sh {
        Shape::Scalar { r#type } => {
            let r#type = intern(s, r#type)?;
            s.shape(ShapeView::Scalar { r#type })
        }
        Shape::Proof { prop } => {
            let prop = intern(s, prop)?;
            s.shape(ShapeView::Proof { prop })
        }
        Shape::Record { name, fields } => {
            let name = s.sym(name);
            let fields = intern_parts(s, fields)?;
            s.shape(ShapeView::Record { name, fields })
        }
        Shape::Named { name, args } => {
            let name = s.sym(name);
            let args = intern_all(s, args)?;
            s.shape(ShapeView::Named { name, args })
        }
    })
}

fn intern_parts(s: &mut Store, parts: &[(String, Shape)]) -> Result<Parts, String> {
    let mut items = vec![];
    for (f, sh) in parts {
        let f = s.sym(f);
        let sh = intern_shape(s, sh)?;
        items.push(s.mk_node(node(tag::SHAPE_PART, [f.0, sh.0.0, 0])).0);
    }
    Ok(Parts(s.list(&items)))
}

/// The term `t` names in `s`, as a tree.
pub fn unfold(s: &Store, t: TmId) -> Tm {
    let bx = |t| Box::new(unfold(s, t));
    let all = |l| s.tms_items(l).into_iter().map(|t| unfold(s, t)).collect();
    let name = |x: Sym| s.name(x).to_owned();
    match s.tm_view(t) {
        View::Var { x } => Tm::Var { x: name(x) },
        View::Bound { i } => Tm::Bound { i },
        View::Local { .. } => unreachable!("a program's terms name their variables"),
        View::Sort { u } => Tm::Sort { u },
        View::Const { name: n, levels } => Tm::Const {
            name: name(n),
            levels: s.items(levels),
        },
        View::App { f, a } => Tm::App { f: bx(f), a: bx(a) },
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
        View::Nat { n } => Tm::Nat { n: name(n) },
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
            s: unfold_shape(s, sh),
            values: all(values),
        },
        View::Variant { s: sh, v, values } => Tm::Variant {
            s: unfold_shape(s, sh),
            v: name(v),
            values: all(values),
        },
        View::IsBool { t, value } => Tm::IsBool { t: bx(t), value },
        View::ShapeTy { s: sh } => Tm::ShapeTy {
            s: unfold_shape(s, sh),
        },
        View::Cases {
            s: sh,
            t,
            r,
            u,
            arms,
        } => Tm::Cases {
            s: unfold_shape(s, sh),
            t: bx(t),
            r: bx(r),
            u,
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
            r#type: Box::new(unfold(s, r#type)),
        },
        ShapeView::Proof { prop } => Shape::Proof {
            prop: Box::new(unfold(s, prop)),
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
    if s.is_empty() {
        return t;
    }
    let mut memo = Default::default();
    TmId(st.rewrite(
        t.0,
        &|i| !i.has_var(),
        &mut |_, n| {
            (n.tag == tag::VAR)
                .then(|| s.iter().find(|(x, _)| x.0 == n.ops[0]).map(|(_, v)| v.0.0))
                .flatten()
                .map(Id)
        },
        &mut memo,
    ))
}

/// The hole that `t` is, alone or applied to its request (`Tm::hole`).
pub fn hole(st: &Store, mut t: TmId) -> Option<u32> {
    if !st.info(t.0).has_hole() {
        return None;
    }
    loop {
        t = match st.tm_view(t) {
            View::Hole { id } => return Some(id),
            View::App { f, .. } => f,
            _ => return None,
        };
    }
}

/// `t` with each component `x.f` of a variable that `s` gives a record read
/// as that record's component. The elaborator writes types with it, which
/// are compared as written; a judgment never uses it.
pub fn read_parts(st: &mut Store, t: TmId, s: &[(Sym, TmId)]) -> TmId {
    fn component(st: &Store, s: &[(Sym, TmId)], n: &Node) -> Option<TmId> {
        if n.tag != tag::FIELD {
            return None;
        }
        let base = match st.tm_view(TmId(Id(n.ops[0]))) {
            View::Var { x } => s.iter().find(|(y, _)| *y == x)?.1,
            View::Field { .. } => component(st, s, &st.node(Id(n.ops[0])))?,
            _ => return None,
        };
        let View::Record { s, values } = st.tm_view(base) else {
            return None;
        };
        let ShapeView::Record { fields, .. } = st.shape_view(s) else {
            return None;
        };
        (st.parts_items(fields).iter())
            .zip(st.tms_items(values))
            .find(|((name, _), _)| *name == Sym(n.ops[1]))
            .map(|(_, t)| t)
    }
    if s.is_empty() {
        return t;
    }
    let mut memo = Default::default();
    TmId(st.rewrite(
        t.0,
        &|i| !i.has_var(),
        &mut |st, n| component(st, s, &n).map(|t| t.0),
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
    let mut memo = Default::default();
    TmId(st.rewrite(
        t.0,
        &|i| !i.has_hole() && !i.has_now(),
        &mut |st, n| {
            // Read the component of a known current value directly, like
            // Kernel::part. A dependent sibling can mention fields which
            // cannot be reconstructed as a standalone product in logic.
            // Only a checked current value qualifies, never a written term.
            if n.tag == tag::FIELD
                && let View::Now { id, .. } = st.tm_view(TmId(Id(n.ops[0])))
                && let Some((_, value)) = fs.iter().find(|(i, _)| *i == id)
                && let View::Record { s, values } = st.tm_view(*value)
                && let Some(i) = super::snaps::field_index(snaps, st, s, Sym(n.ops[1]))
            {
                return st.tms_items(values).get(i).map(|t| t.0);
            }
            let id = match n.tag {
                tag::HOLE | tag::NOW => n.ops[0],
                tag::APP => hole(st, TmId(Id(n.ops[0])))?,
                _ => return None,
            };
            fs.iter().find(|(i, _)| *i == id).map(|(_, v)| v.0)
        },
        &mut memo,
    ))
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
        let n = st.node(t);
        match n.tag {
            tag::HOLE => out.push((n.ops[0], None)),
            tag::NOW => out.push((n.ops[0], Some(Sym(n.ops[1])))),
            tag::APP if !request && hole(st, TmId(t)).is_some() => {
                walk(st, Id(n.ops[0]), false, out);
                walk(st, Id(n.ops[1]), true, out);
            }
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
    let n = st.node(id);
    if n.tag == tag::VAR {
        return p(st.name(Sym(n.ops[0])));
    }
    let mut found = false;
    st.children(id, &mut |c| found = found || any_var_in(st, c, p, seen));
    found
}

/// Each variable of `t`, once per occurrence, left to right, and the
/// number of constants it writes, each occurrence counted (`KTm.vars`,
/// `KTm.constCount`). Unlike [`any_var`], a part the term shares is walked
/// each time it occurs.
pub fn name_occurrences(st: &Store, t: TmId, out: &mut Vec<String>) -> usize {
    fn go(st: &Store, id: Id, out: &mut Vec<String>, consts: &mut usize) {
        let n = st.node(id);
        match n.tag {
            tag::VAR => out.push(st.name(Sym(n.ops[0])).to_string()),
            tag::CONSTANT => *consts += 1,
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
        View::App { f: g, a } => {
            let g = f(st, g, false)?;
            View::App {
                f: g,
                a: f(st, a, false)?,
            }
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
    let n = st.node(id);
    if n.tag == tag::BOUND {
        return f(st, n.ops[0] - d, d).0;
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
    let n = st.node(id);
    if n.tag == tag::VAR {
        return match names.iter().find(|(y, _)| y.0 == n.ops[0]) {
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
        let n = st.node(id);
        if n.tag == tag::VAR {
            return match names.iter().find(|(y, _)| y.0 == n.ops[0]) {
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
    let node = st.node(id);
    if node.tag == tag::BOUND {
        return d <= node.ops[0] && node.ops[0] < d + n;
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
    found: &mut dyn FnMut(Node) -> bool,
) -> bool {
    let mut seen = std::collections::HashSet::new();
    let mut todo = vec![t];
    while let Some(id) = todo.pop() {
        if skip(st.info(id)) || !seen.insert(id) {
            continue;
        }
        if found(st.node(id)) {
            return true;
        }
        st.children(id, &mut |c| todo.push(c));
    }
    false
}

/// The structs and enums whose snapshot types the term or shape `t` writes.
pub fn named_shapes(st: &Store, t: Id) -> std::collections::BTreeSet<Sym> {
    let mut out = std::collections::BTreeSet::new();
    any_node(st, t, &|_| false, &mut |n| {
        if n.tag == tag::SHAPE_NAMED {
            out.insert(Sym(n.ops[0]));
        }
        false
    });
    out
}

/// Adds the names of the variables that the term or shape `t` mentions.
pub fn variables(st: &Store, t: Id, out: &mut std::collections::BTreeSet<String>) {
    any_node(st, t, &|i| !i.has_var(), &mut |n| {
        if n.tag == tag::VAR {
            out.insert(st.name(Sym(n.ops[0])).to_string());
        }
        false
    });
}

/// The constant that the node `n` is, or the struct, enum or union whose
/// snapshot type it is.
fn named(n: Node) -> Option<Sym> {
    matches!(n.tag, tag::CONSTANT | tag::SHAPE_NAMED).then_some(Sym(n.ops[0]))
}

/// The names of the constants the term `t` mentions, a snapshot type by its
/// struct, enum or union.
pub fn constants(st: &Store, t: Id) -> std::collections::BTreeSet<&str> {
    let mut out = std::collections::BTreeSet::new();
    any_node(st, t, &|_| false, &mut |n| {
        out.extend(named(n).map(|s| st.name(s)));
        false
    });
    out
}

/// Whether `name` is one of the [`constants`] of `t`.
pub fn names_constant(st: &Store, t: TmId, name: &str) -> bool {
    any_node(st, t.0, &|_| false, &mut |n| {
        named(n).is_some_and(|s| st.name(s) == name)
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

/// The ids of a value in the order in which it writes them, with the place
/// of the next one to read. A shape's has the highest bit.
struct Listed(Vec<u32>, usize);

/// A value in little memory: its bytes, and apart from them its term and
/// shape ids, so that these can be replaced without reading it.
#[derive(Clone, PartialEq, Eq)]
pub struct Packed {
    bytes: std::sync::Arc<[u8]>,
    ids: Box<[u32]>,
}

impl Packed {
    const SHAPE: u32 = 1 << 31;

    pub fn new(value: &impl serde::Serialize) -> Self {
        let (bytes, ids) = Self::with(vec![], || postcard::to_allocvec(value));
        let bytes = bytes.expect("any value can be written").into();
        let ids = ids.into();
        Self { bytes, ids }
    }

    pub fn read<T: serde::de::DeserializeOwned>(&self) -> T {
        let read = || postcard::from_bytes(&self.bytes);
        let (value, _) = Self::with(self.ids.to_vec(), read);
        value.expect("it was written so")
    }

    /// Replace every term and shape id of the value.
    pub fn ids(&mut self, m: &mut dyn super::ids::Ids) {
        for id in &mut self.ids {
            *id = match *id & Self::SHAPE {
                0 => m.tm(TmId(Id(*id))).0.0,
                _ => m.shape(ShapeId(Id(*id & !Self::SHAPE))).0.0 | Self::SHAPE,
            };
        }
    }

    /// Run `f` with these ids to read, or none and those it writes.
    fn with<R>(ids: Vec<u32>, f: impl FnOnce() -> R) -> (R, Vec<u32>) {
        struct Before(bool);
        impl Drop for Before {
            fn drop(&mut self) {
                SERDE_IDS.set(self.0);
                SERDE_PACKED.set(None);
            }
        }
        let _before = Before(SERDE_IDS.replace(true));
        assert!(SERDE_PACKED.replace(Some(Listed(ids, 0))).is_none());
        let value = f();
        let Listed(ids, _) = SERDE_PACKED.take().expect("nothing else takes them");
        (value, ids)
    }

    /// Give away an id of the value that is being written, if one is.
    fn list(id: u32) -> bool {
        SERDE_PACKED.with_borrow_mut(|listed| {
            let listed = listed.as_mut().map(|listed| listed.0.push(id));
            listed.is_some()
        })
    }

    /// The next id of the value that is being read, if one is.
    fn next() -> Option<u32> {
        SERDE_PACKED.with_borrow_mut(|listed| {
            let Listed(ids, next) = listed.as_mut()?;
            *next += 1;
            Some(ids[*next - 1])
        })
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
pub fn sort_one() -> u32 {
    1
}

/// Whether a case analysis's universe may be left out when written: it is
/// the default, as [`omit_false`].
pub fn omit_one(u: &u32) -> bool {
    *u == 1 && !as_ids()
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
fn stored_id(n: u32, sort: proverb_store::terms::Sort) -> Result<Id, String> {
    lent(|st| {
        if n < st.len() && proverb_store::terms::sort(st.node(Id(n)).tag) == Some(sort) {
            Ok(Id(n))
        } else {
            Err(format!("{n} is not a stored {sort:?} id"))
        }
    })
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
            return match Packed::list(self.0.0) {
                true => ser.serialize_unit(),
                false => ser.serialize_newtype_struct(STORED_ID, &self.0.0),
            };
        }
        lent(|st| unfold(st, *self)).serialize(ser)
    }
}

impl<'de> serde::Deserialize<'de> for TmId {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<TmId, D::Error> {
        if as_ids() {
            if let Some(id) = Packed::next() {
                return Ok(TmId(Id(id)));
            }
            let n = u32::deserialize(de)?;
            return stored_id(n, proverb_store::terms::Sort::Term)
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
        let id =
            stored_id(n, proverb_store::terms::Sort::Term).map_err(serde::de::Error::custom)?;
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
            return match Packed::list(self.0.0 | Packed::SHAPE) {
                true => ser.serialize_unit(),
                false => ser.serialize_newtype_struct(STORED_ID, &self.0.0),
            };
        }
        lent(|st| unfold_shape(st, *self)).serialize(ser)
    }
}

impl<'de> serde::Deserialize<'de> for ShapeId {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<ShapeId, D::Error> {
        if as_ids() {
            if let Some(id) = Packed::next() {
                return Ok(ShapeId(Id(id & !Packed::SHAPE)));
            }
            let n = u32::deserialize(de)?;
            return stored_id(n, proverb_store::terms::Sort::Shape)
                .map(ShapeId)
                .map_err(serde::de::Error::custom);
        }
        let sh = Shape::deserialize(de)?;
        lent(|st| intern_shape(st, &sh)).map_err(serde::de::Error::custom)
    }
}

/// Whether `id` is a term's node (not a shape's).
pub fn is_tm(s: &Store, id: Id) -> bool {
    proverb_store::terms::sort(s.node(id).tag) == Some(proverb_store::terms::Sort::Term)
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
    use proverb_store::Bytes;
    use proverb_store::terms::Frozen;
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
            // a program nested past serde_json's limit is left out
            if let Ok(v) = serde_json::from_str::<serde_json::Value>(&text) {
                terms_in_json(&v, &mut out);
            }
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
            f: Box::new(f),
            a: Box::new(a),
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
        let bytes = s.write();
        let n = bytes.len();
        let f = Arc::new(Frozen::open(Bytes::from(bytes), 0..n).unwrap());
        let back = Store::over(f);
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
