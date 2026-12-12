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

use super::{ShapeTree as Shape, TmTree as Tm};
use proverb_store::terms::{Id, List, Node, Store, Sym, numeral, tag};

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
}

/// A shape's head. The variants and fields are those of [`Shape`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShapeView {
    Scalar { r#type: TmId },
    Record { name: Sym, fields: Parts },
    Enum { name: Sym, variants: Parts },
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
            View::Cases { s, t, r, arms } => {
                let mut items = vec![r];
                items.extend(self.tms_items(arms));
                let l = self.tms(&items);
                node(tag::CASES, [s.0.0, t.0.0, l.list.0])
            }
            View::Model { t, r } => node(tag::MODEL, [t.0.0, r.0.0, 0]),
            View::Unrepresented { what } => node(tag::UNREPRESENTED, [what.0, 0, 0]),
            View::Hole { id } => node(tag::HOLE, [id, 0, 0]),
            View::Now { id, x } => node(tag::NOW, [id, x.0, 0]),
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
            tag::CASES => View::Cases {
                s: ShapeId(Id(a)),
                t: id(b),
                r: id(*self
                    .items(List(c))
                    .first()
                    .expect("a stored case analysis has its type")),
                arms: Tms {
                    list: List(c),
                    skip: 1,
                },
            },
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
            ShapeView::Record { name, fields } => node(tag::SHAPE_RECORD, [name.0, fields.0.0, 0]),
            ShapeView::Enum { name, variants } => node(tag::SHAPE_ENUM, [name.0, variants.0.0, 0]),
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
            tag::SHAPE_RECORD => ShapeView::Record {
                name: Sym(a),
                fields: Parts(List(b)),
            },
            tag::SHAPE_ENUM => ShapeView::Enum {
                name: Sym(a),
                variants: Parts(List(b)),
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
    pub fn cases(st: &mut Store, s: ShapeId, t: TmId, r: TmId, arms: &[TmId]) -> TmId {
        let arms = st.tms(arms);
        st.tm(View::Cases { s, t, r, arms })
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
    pub fn enum_shape(st: &mut Store, name: &str, variants: &[(String, ShapeId)]) -> ShapeId {
        let name = st.sym(name);
        let items: Vec<(Sym, ShapeId)> = variants.iter().map(|(f, s)| (st.sym(f), *s)).collect();
        let variants = st.parts(&items);
        st.shape(ShapeView::Enum { name, variants })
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
        Tm::Cases { s: sh, t, r, arms } => {
            let sh = intern_shape(s, sh)?;
            let (t, r) = (intern(s, t)?, intern(s, r)?);
            let mut items = vec![r];
            for a in arms {
                items.push(intern(s, a)?);
            }
            let list = s.tms(&items).list;
            s.tm(View::Cases {
                s: sh,
                t,
                r,
                arms: Tms { list, skip: 1 },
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
        Shape::Record { name, fields } => {
            let name = s.sym(name);
            let fields = intern_parts(s, fields)?;
            s.shape(ShapeView::Record { name, fields })
        }
        Shape::Enum { name, variants } => {
            let name = s.sym(name);
            let variants = intern_parts(s, variants)?;
            s.shape(ShapeView::Enum { name, variants })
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
        View::Cases { s: sh, t, r, arms } => Tm::Cases {
            s: unfold_shape(s, sh),
            t: bx(t),
            r: bx(r),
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
        ShapeView::Record { name, fields } => Shape::Record {
            name: s.name(name).to_owned(),
            fields: parts(fields),
        },
        ShapeView::Enum { name, variants } => Shape::Enum {
            name: s.name(name).to_owned(),
            variants: parts(variants),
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

/// `t` with each `hole i` and `now i x` whose `i` has an entry in `fs`
/// replaced by its term (`Tm::fill`, `elab.hole`).
pub fn fill(st: &mut Store, t: TmId, fs: &[(u32, TmId)]) -> TmId {
    if fs.is_empty() {
        return t;
    }
    let mut memo = Default::default();
    TmId(st.rewrite(
        t.0,
        &|i| !i.has_hole() && !i.has_now(),
        &mut |_, n| {
            (n.tag == tag::HOLE || n.tag == tag::NOW)
                .then(|| fs.iter().find(|(i, _)| *i == n.ops[0]).map(|(_, v)| v.0))
                .flatten()
        },
        &mut memo,
    ))
}

/// The holes (`None`) and captures (`Some(x)`) of `t`, by id, in order,
/// as often as each occurs in the term unfolded to a tree (`Tm::holes`).
pub fn holes(st: &Store, t: TmId) -> Vec<(u32, Option<Sym>)> {
    let mut out = vec![];
    st.visit(
        t.0,
        &|i| !i.has_hole() && !i.has_now(),
        &mut |_, n| match n.tag {
            tag::HOLE => out.push((n.ops[0], None)),
            tag::NOW => out.push((n.ops[0], Some(Sym(n.ops[1])))),
            _ => {}
        },
    );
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
}

/// Runs `f` with `st` lent to the reading and writing of term ids: the
/// one way a [`TmId`] or [`ShapeId`] serializes (as its tree) or
/// deserializes (interned in `st`). The store moves in for the call and
/// back out after, also when `f` panics.
pub fn with_store<R>(st: &mut Store, f: impl FnOnce() -> R) -> R {
    struct Restore<'a> {
        st: &'a mut Store,
        outer: Option<Store>,
    }
    impl Drop for Restore<'_> {
        fn drop(&mut self) {
            let lent = SERDE_STORE.with(|c| c.replace(self.outer.take()));
            *self.st = lent.expect("the lent store is back");
        }
    }
    let outer = SERDE_STORE.with(|c| c.replace(Some(std::mem::take(st))));
    let _restore = Restore { st, outer };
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
        lent(|st| unfold(st, *self)).serialize(ser)
    }
}

impl<'de> serde::Deserialize<'de> for TmId {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<TmId, D::Error> {
        let t = Tm::deserialize(de)?;
        lent(|st| intern(st, &t)).map_err(serde::de::Error::custom)
    }
}

impl serde::Serialize for ShapeId {
    fn serialize<S: serde::Serializer>(&self, ser: S) -> Result<S::Ok, S::Error> {
        lent(|st| unfold_shape(st, *self)).serialize(ser)
    }
}

impl<'de> serde::Deserialize<'de> for ShapeId {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<ShapeId, D::Error> {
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

    /// Every term of the exported chapter 13 corpus.
    pub(crate) fn corpus_terms() -> Vec<Tm> {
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

    /// The tree walks the store's are checked against: the substitution,
    /// filling and hole listing the checker used on trees before terms
    /// were put in the store.
    mod reference {
        use crate::chapter13::kernel::lookup;
        use crate::chapter13::{ShapeTree as Shape, TmTree as Tm};

        impl Tm {
            /// Replace variables by terms; binders are indices, so nothing is captured.
            pub(super) fn subst(&self, s: &[(String, Tm)]) -> Tm {
                let b = |t: &Tm| Box::new(t.subst(s));
                match self {
                    Tm::Var { x } => lookup(s, x.as_str())
                        .cloned()
                        .unwrap_or_else(|| self.clone()),
                    Tm::App { f, a } => Tm::App { f: b(f), a: b(a) },
                    Tm::Lam { domain, body } => Tm::Lam {
                        domain: b(domain),
                        body: b(body),
                    },
                    Tm::Pi { domain, body } => Tm::Pi {
                        domain: b(domain),
                        body: b(body),
                    },
                    Tm::LetE { ty, value, body } => Tm::LetE {
                        ty: b(ty),
                        value: b(value),
                        body: b(body),
                    },
                    Tm::Field { t, f } => Tm::Field {
                        t: b(t),
                        f: f.clone(),
                    },
                    Tm::SetField { t, f, v } => Tm::SetField {
                        t: b(t),
                        f: f.clone(),
                        v: b(v),
                    },
                    Tm::Record { s: shape, values } => Tm::Record {
                        s: shape.subst(s),
                        values: values.iter().map(|v| v.subst(s)).collect(),
                    },
                    Tm::Variant {
                        s: shape,
                        v,
                        values,
                    } => Tm::Variant {
                        s: shape.subst(s),
                        v: v.clone(),
                        values: values.iter().map(|v| v.subst(s)).collect(),
                    },
                    Tm::IsBool { t, value } => Tm::IsBool {
                        t: b(t),
                        value: *value,
                    },
                    Tm::ShapeTy { s: shape } => Tm::ShapeTy { s: shape.subst(s) },
                    Tm::Cases {
                        s: shape,
                        t,
                        r,
                        arms,
                    } => Tm::Cases {
                        s: shape.subst(s),
                        t: b(t),
                        r: b(r),
                        arms: arms.iter().map(|a| a.subst(s)).collect(),
                    },
                    Tm::Model { t, r } => Tm::Model { t: b(t), r: b(r) },
                    _ => self.clone(),
                }
            }

            pub(super) fn any_var(&self, p: &dyn Fn(&str) -> bool) -> bool {
                match self {
                    Tm::Var { x } => p(x),
                    Tm::App { f, a } => f.any_var(p) || a.any_var(p),
                    Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
                        domain.any_var(p) || body.any_var(p)
                    }
                    Tm::LetE { ty, value, body } => ty.any_var(p) || value.any_var(p) || body.any_var(p),
                    Tm::Field { t, .. } | Tm::IsBool { t, .. } => t.any_var(p),
                    Tm::SetField { t, v, .. } => t.any_var(p) || v.any_var(p),
                    Tm::Record { s, values } | Tm::Variant { s, values, .. } => {
                        s.any_var(p) || values.iter().any(|v| v.any_var(p))
                    }
                    Tm::ShapeTy { s } => s.any_var(p),
                    Tm::Cases { s, t, r, arms } => {
                        s.any_var(p) || t.any_var(p) || r.any_var(p) || arms.iter().any(|a| a.any_var(p))
                    }
                    Tm::Model { t, r } => t.any_var(p) || r.any_var(p),
                    _ => false,
                }
            }

            /// Replace each `hole i` and `now i x` whose `i` has an entry in `fs`
            /// (`elab.hole`).
            pub(super) fn fill(&self, fs: &[(u32, Tm)]) -> Tm {
                let b = |t: &Tm| Box::new(t.fill(fs));
                let find = |i: &u32| fs.iter().find(|e| e.0 == *i).map(|e| e.1.clone());
                match self {
                    Tm::Hole { id } | Tm::Now { id, .. } => find(id).unwrap_or_else(|| self.clone()),
                    Tm::App { f, a } => Tm::App { f: b(f), a: b(a) },
                    Tm::Lam { domain, body } => Tm::Lam {
                        domain: b(domain),
                        body: b(body),
                    },
                    Tm::Pi { domain, body } => Tm::Pi {
                        domain: b(domain),
                        body: b(body),
                    },
                    Tm::LetE { ty, value, body } => Tm::LetE {
                        ty: b(ty),
                        value: b(value),
                        body: b(body),
                    },
                    Tm::Field { t, f } => Tm::Field {
                        t: b(t),
                        f: f.clone(),
                    },
                    Tm::SetField { t, f, v } => Tm::SetField {
                        t: b(t),
                        f: f.clone(),
                        v: b(v),
                    },
                    Tm::Record { s, values } => Tm::Record {
                        s: s.fill(fs),
                        values: values.iter().map(|v| v.fill(fs)).collect(),
                    },
                    Tm::Variant { s, v, values } => Tm::Variant {
                        s: s.fill(fs),
                        v: v.clone(),
                        values: values.iter().map(|v| v.fill(fs)).collect(),
                    },
                    Tm::IsBool { t, value } => Tm::IsBool {
                        t: b(t),
                        value: *value,
                    },
                    Tm::ShapeTy { s } => Tm::ShapeTy { s: s.fill(fs) },
                    Tm::Cases { s, t, r, arms } => Tm::Cases {
                        s: s.fill(fs),
                        t: b(t),
                        r: b(r),
                        arms: arms.iter().map(|a| a.fill(fs)).collect(),
                    },
                    Tm::Model { t, r } => Tm::Model { t: b(t), r: b(r) },
                    _ => self.clone(),
                }
            }

            /// The holes (`None`) and current values (`Some(x)`) of the term, by
            /// id, in order.
            pub(super) fn holes(&self) -> Vec<(u32, Option<String>)> {
                let mut out = vec![];
                self.holes_into(&mut out);
                out
            }

            fn holes_into(&self, out: &mut Vec<(u32, Option<String>)>) {
                match self {
                    Tm::Hole { id } => out.push((*id, None)),
                    Tm::Now { id, x } => out.push((*id, Some(x.clone()))),
                    Tm::App { f, a } => {
                        f.holes_into(out);
                        a.holes_into(out);
                    }
                    Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
                        domain.holes_into(out);
                        body.holes_into(out);
                    }
                    Tm::LetE { ty, value, body } => {
                        ty.holes_into(out);
                        value.holes_into(out);
                        body.holes_into(out);
                    }
                    Tm::Field { t, .. } | Tm::IsBool { t, .. } => t.holes_into(out),
                    Tm::SetField { t, v, .. } => {
                        t.holes_into(out);
                        v.holes_into(out);
                    }
                    Tm::Record { s, values } | Tm::Variant { s, values, .. } => {
                        s.holes_into(out);
                        values.iter().for_each(|v| v.holes_into(out));
                    }
                    Tm::ShapeTy { s } => s.holes_into(out),
                    Tm::Cases { s, t, r, arms } => {
                        s.holes_into(out);
                        t.holes_into(out);
                        r.holes_into(out);
                        arms.iter().for_each(|a| a.holes_into(out));
                    }
                    Tm::Model { t, r } => {
                        t.holes_into(out);
                        r.holes_into(out);
                    }
                    _ => {}
                }
            }
        }

        impl Shape {
            fn fill(&self, fs: &[(u32, Tm)]) -> Shape {
                match self {
                    Shape::Scalar { r#type } => Shape::Scalar {
                        r#type: Box::new(r#type.fill(fs)),
                    },
                    Shape::Record { name, fields } => Shape::Record {
                        name: name.clone(),
                        fields: fields
                            .iter()
                            .map(|(f, x)| (f.clone(), x.fill(fs)))
                            .collect(),
                    },
                    Shape::Enum { name, variants } => Shape::Enum {
                        name: name.clone(),
                        variants: variants
                            .iter()
                            .map(|(f, x)| (f.clone(), x.fill(fs)))
                            .collect(),
                    },
                }
            }

            fn holes_into(&self, out: &mut Vec<(u32, Option<String>)>) {
                match self {
                    Shape::Scalar { r#type } => r#type.holes_into(out),
                    Shape::Record { fields, .. }
                    | Shape::Enum {
                        variants: fields, ..
                    } => fields.iter().for_each(|(_, x)| x.holes_into(out)),
                }
            }
        }

        impl Shape {
            pub(super) fn subst(&self, s: &[(String, Tm)]) -> Shape {
                match self {
                    Shape::Scalar { r#type } => Shape::Scalar {
                        r#type: Box::new(r#type.subst(s)),
                    },
                    Shape::Record { name, fields } => Shape::Record {
                        name: name.clone(),
                        fields: fields
                            .iter()
                            .map(|(f, x)| (f.clone(), x.subst(s)))
                            .collect(),
                    },
                    Shape::Enum { name, variants } => Shape::Enum {
                        name: name.clone(),
                        variants: variants
                            .iter()
                            .map(|(f, x)| (f.clone(), x.subst(s)))
                            .collect(),
                    },
                }
            }

            fn any_var(&self, p: &dyn Fn(&str) -> bool) -> bool {
                match self {
                    Shape::Scalar { r#type } => r#type.any_var(p),
                    Shape::Record { fields, .. }
                    | Shape::Enum {
                        variants: fields, ..
                    } => fields.iter().any(|(_, x)| x.any_var(p)),
                }
            }

        }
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
            let got = fill(&mut st, hid, &fids);
            assert_eq!(unfold(&st, got), h.fill(&fs));
            checked += 1;
        }
        assert!(checked > 1000);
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
