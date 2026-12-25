//! Core terms in the store lowered to terms of the proof kernel in the same
//! store (`Kernel.lower` in the Lean model).
//!
//! A kernel term is a Core term already: lowering changes only Core's own
//! nodes and variables. So a part with neither ([`Info`]) is its own
//! lowering, whatever binders it sits under, and is passed over without a
//! look inside. A variable becomes the index of the binder its name
//! names, which depends on how many binders it is under: a part with
//! variables but no Core node is lowered once for each depth it occurs at.
//! A Core node also reads the snapshot shapes of the binders it is under,
//! and is lowered once for each list of them ([`Under`]).
//!
//! A closed part reads nothing from around it, so it is lowered once for
//! every scope ([`Closed`]). An enum's snapshot type and its model grow with
//! its variants, and each arm of a `match` in run-time code has a scope of
//! its own that names them again.
//!
//! [`Info`]: proverb_store::terms::Info

use super::kernel::{lookup, model_fn_name};
use super::lookup::declared;
use super::terms::{Parts, ShapeView, Terms, TmId, View, mk, shape_bound_below};
use super::{LogicalTy, Program, Shape};
use crate::proof_kernel::stored;
use crate::runtime_model::{Build, EnumTypes, ModelOrigin, Moved};
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Info, Store, Sym, View as KernelView};
use std::cell::RefCell;
use std::rc::Rc;

/// What lowering needs to know besides the term: the program, for its
/// inductive types and its declarations' models, the logical context, and
/// the names of the binders the term is under, outermost first.
pub struct Scope<'a> {
    pub program: &'a Program,
    pub l: &'a [(String, LogicalTy)],
    pub names: &'a [String],
}

/// What was lowered under one [`Scope`], in one store: kept across the
/// terms lowered there, since they share most of their parts.
#[derive(Default)]
pub struct Memo {
    /// Parts with variables and no Core node, by the binders entered.
    plain: FxMap<(TmId, u32), Id>,
    /// Parts with a Core node.
    shaped: FxMap<(TmId, Under), Id>,
    binders: Binders,
    /// A record shape's field types and pair families where it is read,
    /// built once: a term reads many fields of one shape.
    products: FxMap<(Shape, Under, At), Rc<Product>>,
    /// What the payloads of an enum shape are built from, where it is read:
    /// each value of the enum names the types of all its variants.
    enums: FxMap<(Shape, Under), Rc<EnumTypes>>,
    /// Whether a shape holds a value with its own model
    /// ([`Lower::holds_own_model`]).
    own: FxMap<Shape, bool>,
    moved: Moved,
    closed: Rc<RefCell<Closed>>,
}

impl Memo {
    /// For another scope of the same program and store.
    pub fn beside(closed: &Rc<RefCell<Closed>>) -> Memo {
        Memo {
            closed: closed.clone(),
            ..Memo::default()
        }
    }
}

/// What was lowered of closed parts, the same in every [`Scope`] of one
/// program in one store. Most are the snapshots of types like
/// `Option<u32>`, which many variables of many scopes have.
#[derive(Default)]
pub struct Closed {
    terms: FxMap<TmId, Id>,
    /// The types of the snapshots of these shapes.
    types: FxMap<Shape, Id>,
    /// What the payloads of these enum shapes are built from.
    enums: FxMap<Shape, Rc<EnumTypes>>,
    /// The model of a snapshot of a shape at a type, as a function's body:
    /// the snapshot is its bound variable 0.
    models: FxMap<(Shape, TmId), Id>,
    products: FxMap<Shape, Rc<Product>>,
}

/// Whether a part with this information is closed: it names no variable and
/// mentions no binder around it.
fn closed(info: Info) -> bool {
    info.closed() && !info.has_var()
}

impl Closed {
    /// Forget what is not among the first `nodes` of the store.
    pub fn keep(&mut self, nodes: u32) {
        let kept = |id: &Id| id.0 < nodes;
        self.terms.retain(|t, id| kept(&t.0) && kept(id));
        self.types.retain(|s, t| kept(&s.0) && kept(t));
        self.models
            .retain(|(s, t), id| kept(&s.0) && kept(&t.0) && kept(id));
        self.products.retain(|s, p| {
            let mut parts = p.types.iter().chain(&p.families).chain([&p.unit]);
            kept(&s.0) && parts.all(kept)
        });
        self.enums
            .retain(|s, types| kept(&s.0) && types.terms().all(kept));
    }
}

/// The binders a part is under inside the term being lowered, by number:
/// the same shapes, outermost first, have the same number.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Under(u32);

impl Under {
    const NONE: Under = Under(0);
}

/// Each list of binders [`Under`] numbers: the list outside the innermost,
/// how many there are, and the innermost's snapshot shape when its type is
/// a snapshot type.
#[derive(Default)]
struct Binders {
    lists: Vec<(Under, u32, Option<Shape>)>,
    index: FxMap<(Under, Option<Shape>), Under>,
}

impl Binders {
    fn depth(&self, u: Under) -> u32 {
        match u.0 {
            0 => 0,
            n => self.lists[n as usize - 1].1,
        }
    }
    fn push(&mut self, outer: Under, shape: Option<Shape>) -> Under {
        let depth = self.depth(outer) + 1;
        *self.index.entry((outer, shape)).or_insert_with(|| {
            self.lists.push((outer, depth, shape));
            Under(u32::try_from(self.lists.len()).expect("fewer binder lists than numbers"))
        })
    }
    /// The binders outside the last `k`.
    fn outer(&self, u: Under, k: u32) -> Option<Under> {
        (0..k).try_fold(u, |u, _| match u.0 {
            0 => None,
            n => Some(self.lists[n as usize - 1].0),
        })
    }
    /// The shape of the binder `i` binders out, when it has one.
    fn shape(&self, u: Under, i: u32) -> Option<Shape> {
        match self.outer(u, i)?.0 {
            0 => None,
            n => self.lists[n as usize - 1].2,
        }
    }
}

/// Where a shape was written, from here: `out` binders out, then under
/// `under` binders of fields before it that it does not mention.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct At {
    out: u32,
    under: u32,
}

impl At {
    const HERE: At = At { out: 0, under: 0 };

    /// A kernel type lowered where the shape was written, `depth` binders
    /// in, as one here.
    fn here(self, b: &mut Build<'_>, t: Id, depth: u32) -> Result<Id, String> {
        let t = b.unshift(t, self.under, depth)?;
        b.shift(t, self.out, depth)
    }
}

/// A record shape's product where it is read: its field types, the family
/// of each pair ([`Build::families`]) and its unit value.
struct Product {
    types: Vec<Id>,
    families: Vec<Id>,
    unit: Id,
}

/// `t` lowered to a kernel term, in `st`.
pub fn lower_id(st: &mut Store, scope: &Scope, memo: &mut Memo, t: TmId) -> Result<Id, String> {
    Lower { st, scope, memo }.tm(Under::NONE, t)
}

/// The type `a` lowered to a kernel term, in `st`.
pub fn lower_ty_id(
    st: &mut Store,
    scope: &Scope,
    memo: &mut Memo,
    a: &LogicalTy,
) -> Result<Id, String> {
    match a {
        LogicalTy::Ty { r#type } => lower_id(st, scope, memo, *r#type),
        LogicalTy::Snap { s } => Lower { st, scope, memo }.shape(Under::NONE, *s),
        LogicalTy::None => Err("a type that is not represented in the kernel logic".into()),
        LogicalTy::Defined { r#type, .. } => lower_ty_id(st, scope, memo, r#type),
    }
}

fn var_index(names: &[String], depth: u32, x: &str) -> Result<u32, String> {
    match names.iter().rev().position(|n| n == x) {
        Some(i) => Ok(i as u32 + depth),
        None => Err(format!("no logical variable {x} in scope")),
    }
}

struct Lower<'a> {
    st: &'a mut Store,
    scope: &'a Scope<'a>,
    memo: &'a mut Memo,
}

/// A record shape's fields.
type Fields = Vec<(Sym, Shape)>;

impl Lower<'_> {
    fn build(&mut self) -> Build<'_> {
        Build {
            st: self.st,
            moved: &mut self.memo.moved,
        }
    }

    /// Whether `s` means the same wherever it stands.
    fn closed(&self, s: Shape) -> bool {
        closed(self.st.info(s.0))
    }

    /// The name and the fields of a record shape; `None` for another shape.
    fn record(&self, s: Shape) -> Option<(Sym, Fields)> {
        match self.st.shape_view(s) {
            ShapeView::Record { name, fields } => Some((name, self.st.parts_items(fields))),
            _ => None,
        }
    }

    /// The record type's marker and the marker's value.
    fn marker(&mut self, name: Sym) -> Result<(Id, Id), String> {
        let origin = ModelOrigin {
            name: self.st.name(name).to_string(),
            arguments: vec![],
        };
        self.build().marker(&origin)
    }

    /// Under one more binder, of type `domain`.
    fn enter(&mut self, at: Under, domain: TmId) -> Under {
        let shape = match self.st.tm_view(domain) {
            View::ShapeTy { s } => Some(s),
            _ => None,
        };
        self.memo.binders.push(at, shape)
    }

    /// The position of the field `f`, by name.
    fn position(&self, fields: &[(Sym, Shape)], f: Sym) -> Result<usize, String> {
        fields
            .iter()
            .position(|e| e.0 == f)
            .ok_or_else(|| format!("no field {}", self.st.name(f)))
    }

    fn not_a_struct(&self, f: Sym) -> String {
        format!(
            "a field {} of a value that is not a struct",
            self.st.name(f)
        )
    }

    /// The shape of a term that names a struct value, read from the
    /// context, with where it was written ([`At`]): a binder's domain was
    /// written under the binders outside it, so the shape of the variable
    /// `i` is `i + 1` binders out, and a field's under the binders of the
    /// fields before it.
    fn shape_of(&self, at: Under, t: TmId) -> Result<(Shape, At), String> {
        let st = &*self.st;
        match st.tm_view(t) {
            View::Bound { i } => self
                .memo
                .binders
                .shape(at, i)
                .map(|s| {
                    (
                        s,
                        At {
                            out: i + 1,
                            under: 0,
                        },
                    )
                })
                .ok_or_else(|| {
                    "a bound variable that is not a described runtime value".to_string()
                }),
            // a variable of a snapshot type, written as the type or as
            // the term `ShapeTy s` naming it (`types.logical.snapshot`)
            View::Var { x } => {
                let x = st.name(x);
                let named = |a: &LogicalTy| match a {
                    LogicalTy::Ty { r#type } => match st.tm_view(*r#type) {
                        View::ShapeTy { s } => Some(s),
                        _ => None,
                    },
                    _ => None,
                };
                let written = |a: &LogicalTy| match a {
                    LogicalTy::Defined { r#type, .. } => named(r#type),
                    _ => named(a),
                };
                lookup(self.scope.l, x)
                    .and_then(|a| a.shape().or_else(|| written(a)))
                    .map(|s| (s, At::HERE))
                    .ok_or_else(|| format!("{x} is not a described runtime value"))
            }
            View::Field { t, f } => {
                let (s, k) = self.shape_of(at, t)?;
                let Some((_, fields)) = self.record(s) else {
                    return Err(self.not_a_struct(f));
                };
                let i = self.position(&fields, f)?;
                // a field read as a struct or enum; one whose snapshot
                // mentions the fields before it is not
                let s = fields[i].1;
                if shape_bound_below(st, s, i as u32, 0) {
                    return Err(format!(
                        "the field {}, whose snapshot type names the fields before it, read as a struct",
                        st.name(f)
                    ));
                }
                let s = match st.shape_view(s) {
                    ShapeView::Scalar { r#type } => match st.tm_view(r#type) {
                        View::ShapeTy { s } => s,
                        _ => s,
                    },
                    _ => s,
                };
                Ok((
                    s,
                    At {
                        out: k.out,
                        under: k.under + i as u32,
                    },
                ))
            }
            // Element reads carry their snapshot type explicitly. The
            // kernel still checks the list, index and bound of the read.
            View::App { f, .. }
                if let View::App { f, .. } = st.tm_view(f)
                    && let View::App { f, .. } = st.tm_view(f)
                    && let View::App { f, a } = st.tm_view(f)
                    && let View::Const { name, levels } = st.tm_view(f)
                    && st.name(name) == "List.get"
                    && st.items(levels).is_empty()
                    && let View::ShapeTy { s } = st.tm_view(a) =>
            {
                Ok((s, At::HERE))
            }
            View::SetField { t, .. } => self.shape_of(at, t),
            View::Record { s, .. } | View::Variant { s, .. } => Ok((s, At::HERE)),
            // a case into a snapshot type, as a payload write states it
            View::Cases { r, .. } => match st.tm_view(r) {
                View::Lam { body, .. } => match st.tm_view(body) {
                    View::ShapeTy { s } => Ok((s, At::HERE)),
                    _ => Err("the case family does not return a snapshot".into()),
                },
                _ => Err("the case family is not a lambda".into()),
            },
            View::Model { r, .. } => match st.tm_view(r) {
                View::ShapeTy { s } => Ok((s, At::HERE)),
                _ => Err("the type of this term is not a struct's snapshot type".into()),
            },
            _ => Err("the type of this term is not a struct's snapshot type".into()),
        }
    }

    fn tms(&mut self, at: Under, ts: &[TmId]) -> Result<Vec<Id>, String> {
        ts.iter().map(|&t| self.tm(at, t)).collect()
    }

    /// The types of the fields of a record written at `k`, as types here.
    fn shapes(&mut self, at: Under, k: At, fields: &[(Sym, Shape)]) -> Result<Vec<Id>, String> {
        fields
            .iter()
            .enumerate()
            .map(|(j, e)| self.field_shape_at(at, k, j as u32, e.1))
            .collect()
    }

    /// Field `j`'s shape `s` of a record written at `k`, as a type here,
    /// outside the record: the field is under the `j` binders of the
    /// fields before it, which it does not mention.
    fn field_shape_at(&mut self, at: Under, k: At, j: u32, s: Shape) -> Result<Id, String> {
        let written = self.context(at, k)?;
        let written = self.under_fields(written, j);
        let t = self.shape(written, s)?;
        let b = &mut self.build();
        let t = b.unshift(t, j, 0)?;
        k.here(b, t, 0)
    }

    /// The binders where a shape written at `k` was written.
    fn context(&mut self, at: Under, k: At) -> Result<Under, String> {
        let outer = self
            .memo
            .binders
            .outer(at, k.out)
            .ok_or("a shape written outside the term")?;
        Ok(self.under_fields(outer, k.under))
    }

    /// Under `j` more field binders of unknown shape.
    fn under_fields(&mut self, at: Under, j: u32) -> Under {
        (0..j).fold(at, |at, _| self.memo.binders.push(at, None))
    }

    /// `s`, written at `k`, with its kernel types here.
    fn lowered_at(&mut self, at: Under, k: At, s: Shape) -> Result<Lowered, String> {
        let written = self.context(at, k)?;
        let s = self.lowered(written, s)?;
        s.map(&mut self.build(), &|b, t| k.here(b, t, 0))
    }

    /// Field `f` of `inner`, a struct value.
    fn field(&mut self, at: Under, inner: TmId, f: Sym) -> Result<Id, String> {
        let (s, k) = self.shape_of(at, inner)?;
        let Some((_, fields)) = self.record(s) else {
            return Err(self.not_a_struct(f));
        };
        let i = self.position(&fields, f)?;
        // the shape's types before the value, as the value may be refused
        let types = self.record_types(at, k, s)?;
        let value = self.tm(at, inner)?;
        self.project(&types, value, i)
    }

    /// Field `i` of `value`, of the record type `types`.
    fn project(&mut self, types: &RecordTypes, value: Id, i: usize) -> Result<Id, String> {
        match types {
            RecordTypes::Plain(p) => self.build().project(&p.types, &p.families, value, i),
            RecordTypes::Dependent { types, tail, .. } => {
                self.build().telescope_project(types, *tail, value, i)
            }
        }
    }

    /// The types of the fields of the record shape `s`, written at `k`,
    /// here.
    fn record_types(&mut self, at: Under, k: At, s: Shape) -> Result<RecordTypes, String> {
        let Some((name, fields)) = self.record(s) else {
            return Err("a struct value of a type that is not a struct".into());
        };
        if self.plain(&fields) {
            let closed = self.closed(s);
            let key = (s, at, k);
            let found = if closed {
                self.memo.closed.borrow().products.get(&s).cloned()
            } else {
                self.memo.products.get(&key).cloned()
            };
            if let Some(p) = found {
                return Ok(RecordTypes::Plain(p));
            }
            let types = self.shapes(at, k, &fields)?;
            let (tail, unit) = self.marker(name)?;
            let families = self.build().families(&types, tail)?;
            let p = Rc::new(Product {
                types,
                families,
                unit,
            });
            if closed {
                self.memo.closed.borrow_mut().products.insert(s, p.clone());
            } else {
                self.memo.products.insert(key, p.clone());
            }
            return Ok(RecordTypes::Plain(p));
        }
        // field `j`'s type is under the `j` field binders before it
        let written = self.context(at, k)?;
        let mut types = self.field_types(written, &fields)?;
        let b = &mut self.build();
        for (j, (t, _)) in types.iter_mut().enumerate() {
            *t = k.here(b, *t, j as u32)?;
        }
        let (tail, unit) = self.marker(name)?;
        Ok(RecordTypes::Dependent { types, tail, unit })
    }

    /// The struct value of shape `s`, written at `k`, with `values`,
    /// lowered.
    fn product(&mut self, at: Under, k: At, s: Shape, values: &[Id]) -> Result<Id, String> {
        let types = self.record_types(at, k, s)?;
        let b = &mut self.build();
        match &types {
            RecordTypes::Plain(p) => b.product_value(&p.types, &p.families, values, p.unit),
            RecordTypes::Dependent { types, tail, unit } => {
                b.telescope_value(types, *tail, values, *unit)
            }
        }
    }

    /// `t`, under the binders `at` of the term being lowered, lowered.
    fn tm(&mut self, at: Under, t: TmId) -> Result<Id, String> {
        let info = self.st.info(t.0);
        if !info.has_core() {
            return Ok(t.0);
        }
        if closed(info) {
            let known = self.memo.closed.borrow().terms.get(&t).copied();
            if let Some(r) = known {
                return Ok(r);
            }
            let r = self.node(at, t)?;
            self.memo.closed.borrow_mut().terms.insert(t, r);
            Ok(r)
        } else if info.has_other_core() {
            if let Some(&r) = self.memo.shaped.get(&(t, at)) {
                return Ok(r);
            }
            let r = self.node(at, t)?;
            self.memo.shaped.insert((t, at), r);
            Ok(r)
        } else {
            let key = (t, self.memo.binders.depth(at));
            if let Some(&r) = self.memo.plain.get(&key) {
                return Ok(r);
            }
            let r = self.node(at, t)?;
            self.memo.plain.insert(key, r);
            Ok(r)
        }
    }

    /// The node `t`, lowered with its parts.
    fn node(&mut self, at: Under, t: TmId) -> Result<Id, String> {
        Ok(match self.st.tm_view(t) {
            View::Var { x } => {
                let depth = self.memo.binders.depth(at);
                let i = var_index(self.scope.names, depth, self.st.name(x))?;
                self.st.bound(i)
            }
            View::Bound { .. } | View::Sort { .. } | View::Const { .. } | View::Nat { .. } => t.0,
            View::App { f, a } => {
                let (f, a) = (self.tm(at, f)?, self.tm(at, a)?);
                self.st.app(f, a)
            }
            View::Lam { domain, body } => {
                let d = self.tm(at, domain)?;
                let inner = self.enter(at, domain);
                let b = self.tm(inner, body)?;
                self.st.lam(d, b)
            }
            View::Pi { domain, body } => {
                let d = self.tm(at, domain)?;
                let inner = self.enter(at, domain);
                let b = self.tm(inner, body)?;
                self.st.pi(d, b)
            }
            View::LetE { ty, value, body } => {
                let (t, v) = (self.tm(at, ty)?, self.tm(at, value)?);
                let inner = self.enter(at, ty);
                let b = self.tm(inner, body)?;
                self.st.let_e(t, v, b)
            }
            View::Field { t: inner, f } => self.field(at, inner, f)?,
            View::SetField { t: inner, f, v } => {
                let (s, k) = self.shape_of(at, inner)?;
                let Some((_, fields)) = self.record(s) else {
                    return Err(self.not_a_struct(f));
                };
                self.position(&fields, f)?;
                let values = fields
                    .iter()
                    .map(|e| {
                        if e.0 == f {
                            self.tm(at, v)
                        } else {
                            self.field(at, inner, e.0)
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                self.product(at, k, s, &values)?
            }
            View::Record { s, values } => {
                if self.record(s).is_none() {
                    return Err("a struct value of a type that is not a struct".into());
                }
                let values = self.tms(at, &self.st.tms_items(values))?;
                self.product(at, At::HERE, s, &values)?
            }
            View::Variant { s, v, values } => {
                let ShapeView::Enum { variants, .. } = self.st.shape_view(s) else {
                    return Err("an enum value of a type that is not an enum".into());
                };
                let variants = self.st.parts_items(variants);
                let i = variants
                    .iter()
                    .position(|e| e.0 == v)
                    .ok_or_else(|| format!("no variant {}", self.st.name(v)))?;
                let types = self.enum_types(at, s)?;
                let values = self.tms(at, &self.st.tms_items(values))?;
                self.build().enum_payload_value(&types, i, &values)?
            }
            View::IsBool { t: inner, value } => {
                let inner = self.tm(at, inner)?;
                let b = &mut self.build();
                let ty = b.c("Bool", &[]);
                let value = b.c(if value { "Bool.true" } else { "Bool.false" }, &[]);
                b.call("Eq", &[1], [ty, inner, value])
            }
            View::ShapeTy { s } => self.shape(at, s)?,
            View::Cases { s, t, r, u, arms } => {
                let ShapeView::Enum { .. } = self.st.shape_view(s) else {
                    return Err("a case analysis of a value that is not an enum".into());
                };
                let types = self.enum_types(at, s)?;
                let arms = self.tms(at, &self.st.tms_items(arms))?;
                let family = self.tm(at, r)?;
                let value = self.tm(at, t)?;
                self.build().enum_cases(&types, family, u, &arms, value)?
            }
            View::Model { t: inner, r } => {
                let (source, k) = self.shape_of(at, inner)?;
                if self.holds_own_model(source) {
                    return Err(
                        "the structural model of a value that holds one with its own model".into(),
                    );
                }
                let value = self.tm(at, inner)?;
                self.component_model(at, k, source, value, At::HERE, r)?
            }
            View::Unrepresented { what } => {
                return Err(format!(
                    "{} is not represented in the kernel logic",
                    self.st.name(what)
                ));
            }
            View::Hole { .. } => return Err("a proof is left to find".to_string()),
            View::Now { x, .. } => {
                return Err(format!(
                    "the value of {} here is left to fill in",
                    self.st.name(x)
                ));
            }
        })
    }

    /// A value of shape `s` is modeled through a struct with its own model
    /// (`types.logical.model.replace`): it is one, or a part that its model
    /// reads is. [`View::Model`] is the structural model, so it is not the
    /// model of such a value (`Kernel.Shape.holdsOwnModel`).
    fn holds_own_model(&mut self, s: Shape) -> bool {
        if let Some(&own) = self.memo.own.get(&s) {
            return own;
        }
        let program = self.scope.program;
        let own = match self.st.shape_view(s) {
            ShapeView::Proof { .. } => false,
            ShapeView::Scalar { r#type } => match self.st.tm_view(r#type) {
                View::ShapeTy { s } => self.holds_own_model(s),
                _ => match self.seq_elem(r#type).map(|e| self.st.tm_view(e)) {
                    Some(View::ShapeTy { s }) => self.holds_own_model(s),
                    _ => false,
                },
            },
            ShapeView::Record { name, fields } => {
                let name = self.st.name(name);
                match declared(&program.structs, name) {
                    Some(d) if d.own.is_some() => true,
                    // seen by its snapshot, whatever it holds
                    Some(d) if d.model.is_none() => false,
                    _ => self.part_holds_own_model(fields),
                }
            }
            ShapeView::Enum { name, variants } => {
                let name = self.st.name(name);
                let modeled = declared(&program.enums, name).is_some_and(|d| d.model.is_some());
                modeled
                    && self.st.parts_items(variants).into_iter().any(|(_, p)| {
                        match self.st.shape_view(p) {
                            ShapeView::Record { fields, .. } => self.part_holds_own_model(fields),
                            _ => false,
                        }
                    })
            }
        };
        self.memo.own.insert(s, own);
        own
    }

    fn part_holds_own_model(&mut self, parts: Parts) -> bool {
        self.st
            .parts_items(parts)
            .into_iter()
            .any(|(_, s)| self.holds_own_model(s))
    }

    /// The model at `r`, written at `m`, of `value`, a snapshot of shape
    /// `source`, written at `k`.
    fn component_model(
        &mut self,
        at: Under,
        k: At,
        source: Shape,
        value: Id,
        m: At,
        r: TmId,
    ) -> Result<Id, String> {
        let Some((target, fields)) = self.tuple_model(r) else {
            if closed(self.st.info(source.0)) && closed(self.st.info(r.0)) {
                let body = self.closed_model(source, r)?;
                return self.build().instantiate(0, value, body);
            }
            let shape = self.lowered_at(at, k, source)?;
            let model = self.model_here(at, m, r)?;
            return self.model(&shape, value, model);
        };
        let Some((_, sources)) = self.record(source) else {
            return Err("the model of a tuple of a value that is not a tuple".into());
        };
        // Proof components have no model. Match by name and track the
        // source and model binder depths separately (types.tuple.dependent).
        let mut values = Vec::with_capacity(fields.len());
        for (j, &(f, r)) in fields.iter().enumerate() {
            let i = self.position(&sources, f)?;
            let ShapeView::Scalar { r#type } = self.st.shape_view(r) else {
                return Err("a tuple model component that is not a type".into());
            };
            let types = self.record_types(at, k, source)?;
            let field = self.project(&types, value, i)?;
            let source = sources[i].1;
            let target = At {
                under: m.under + j as u32,
                ..m
            };
            let model = self.model_here(at, target, r#type)?;
            values.push(if self.field_shape_at(at, k, i as u32, source)? == model {
                field
            } else {
                let k = At {
                    under: k.under + i as u32,
                    ..k
                };
                self.component_model(at, k, source, field, target, r#type)?
            });
        }
        self.product(at, m, target, &values)
    }

    /// The model at `r` of a snapshot of shape `source`, both closed, where
    /// the snapshot is the bound variable 0.
    fn closed_model(&mut self, source: Shape, r: TmId) -> Result<Id, String> {
        let known = self.memo.closed.borrow().models.get(&(source, r)).copied();
        if let Some(body) = known {
            return Ok(body);
        }
        let shape = self.lowered(Under::NONE, source)?;
        let model = self.tm(Under::NONE, r)?;
        let value = self.st.bound(0);
        let body = self.model(&shape, value, model)?;
        let mut kept = self.memo.closed.borrow_mut();
        kept.models.insert((source, r), body);
        Ok(body)
    }

    /// The type `r`, written at `m`, lowered, here.
    fn model_here(&mut self, at: Under, m: At, r: TmId) -> Result<Id, String> {
        let written = self.context(at, m)?;
        let r = self.tm(written, r)?;
        m.here(&mut self.build(), r, 0)
    }

    /// The shape `r` names and its fields, where it is the type of a
    /// tuple's models.
    fn tuple_model(&self, r: TmId) -> Option<(Shape, Fields)> {
        let View::ShapeTy { s } = self.st.tm_view(r) else {
            return None;
        };
        let (name, fields) = self.record(s)?;
        (self.st.name(name) == "()").then_some((s, fields))
    }

    /// The type of the snapshots of shape `s`.
    fn shape(&mut self, at: Under, s: Shape) -> Result<Id, String> {
        if !self.closed(s) {
            return self.shape_in(at, s);
        }
        let found = self.memo.closed.borrow().types.get(&s).copied();
        if let Some(t) = found {
            return Ok(t);
        }
        let t = self.shape_in(at, s)?;
        self.memo.closed.borrow_mut().types.insert(s, t);
        Ok(t)
    }

    fn shape_in(&mut self, at: Under, s: Shape) -> Result<Id, String> {
        match self.st.shape_view(s) {
            ShapeView::Scalar { r#type } | ShapeView::Proof { prop: r#type } => self.tm(at, r#type),
            ShapeView::Record { name, fields } => {
                let fields = self.st.parts_items(fields);
                let tail = self.marker(name)?.0;
                if !self.plain(&fields) {
                    let types = self.field_types(at, &fields)?;
                    return self.build().telescope_type(&types, tail);
                }
                let types = self.shapes(at, At::HERE, &fields)?;
                self.build().product_type(&types, tail)
            }
            ShapeView::Enum { .. } => Ok(self.enum_types(at, s)?.payload()),
        }
    }

    fn lowered(&mut self, at: Under, s: Shape) -> Result<Lowered, String> {
        let kind = match self.st.shape_view(s) {
            ShapeView::Scalar { r#type } => LoweredKind::Scalar {
                // an array's or a slice's snapshot (`seqTy`): its elements'
                // shape, for the list of their models
                elem: match self.seq_elem(r#type) {
                    Some(e) => Some(Box::new(match self.st.tm_view(e) {
                        View::ShapeTy { s } => self.lowered(at, s)?,
                        _ => Lowered {
                            ty: self.tm(at, e)?,
                            kind: LoweredKind::Scalar {
                                model_of: None,
                                elem: None,
                            },
                        },
                    })),
                    None => None,
                },
                model_of: match self.st.tm_view(r#type) {
                    View::Var { x } => {
                        let f = model_fn_name(self.st.name(x));
                        let depth = self.memo.binders.depth(at);
                        let i = var_index(self.scope.names, depth, &f).ok();
                        i.map(|i| self.st.bound(i))
                    }
                    _ => None,
                },
            },
            ShapeView::Proof { .. } => LoweredKind::Scalar {
                model_of: None,
                elem: None,
            },
            ShapeView::Record { name, fields } => {
                let fields = self.st.parts_items(fields);
                if !self.plain(&fields) {
                    return Err("the model of a record with proof fields is not represented".into());
                }
                LoweredKind::Record {
                    fields: self.lowered_fields(at, &fields)?,
                    tail: self.marker(name)?.0,
                }
            }
            ShapeView::Enum { variants, .. } => LoweredKind::Enum {
                variants: self
                    .st
                    .parts_items(variants)
                    .into_iter()
                    .map(|(_, p)| match self.record(p) {
                        Some((_, fields)) => self.lowered_fields(at, &fields),
                        None => Err("a payload that is not a record".to_string()),
                    })
                    .collect::<Result<_, _>>()?,
            },
        };
        Ok(Lowered {
            ty: self.shape(at, s)?,
            kind,
        })
    }

    /// Fields that mention no field before them, outside the record: field
    /// `j` is under the binders of the `j` fields before it.
    fn lowered_fields(
        &mut self,
        at: Under,
        fields: &[(Sym, Shape)],
    ) -> Result<Vec<Lowered>, String> {
        fields
            .iter()
            .enumerate()
            .map(|(j, e)| {
                let inner = self.under_fields(at, j as u32);
                let s = self.lowered(inner, e.1)?;
                s.map(&mut self.build(), &|b, t| b.unshift(t, j as u32, 0))
            })
            .collect()
    }

    /// `E` of a sequence's snapshot type `PSigma (List E) R` (`seqTy`).
    fn seq_elem(&self, t: TmId) -> Option<TmId> {
        let st = &*self.st;
        let View::App { f, .. } = st.tm_view(t) else {
            return None;
        };
        let View::App { f: sigma, a: list } = st.tm_view(f) else {
            return None;
        };
        let View::Const { name, levels } = st.tm_view(sigma) else {
            return None;
        };
        if st.name(name) != "PSigma" || st.items(levels) != [1, 0] {
            return None;
        }
        let View::App { f: head, a: e } = st.tm_view(list) else {
            return None;
        };
        (mk::as_const(st, head) == Some("List")).then_some(e)
    }

    /// What the payloads of the enum shape `s` are built from.
    fn enum_types(&mut self, at: Under, s: Shape) -> Result<Rc<EnumTypes>, String> {
        let closed = self.closed(s);
        let known = if closed {
            self.memo.closed.borrow().enums.get(&s).cloned()
        } else {
            self.memo.enums.get(&(s, at)).cloned()
        };
        if let Some(types) = known {
            return Ok(types);
        }
        let ShapeView::Enum { variants, .. } = self.st.shape_view(s) else {
            return Err("the payloads of a value that is not an enum".into());
        };
        let payloads = self.payloads(at, &self.st.parts_items(variants))?;
        let types = Rc::new(self.build().enum_types(payloads)?);
        if closed {
            let mut kept = self.memo.closed.borrow_mut();
            kept.enums.insert(s, Rc::clone(&types));
        } else {
            self.memo.enums.insert((s, at), Rc::clone(&types));
        }
        Ok(types)
    }

    /// The types of each variant's payload's components.
    fn payloads(&mut self, at: Under, variants: &[(Sym, Shape)]) -> Result<Vec<Vec<Id>>, String> {
        variants
            .iter()
            .map(|e| {
                let Some((_, fields)) = self.record(e.1) else {
                    return Err("a payload that is not a record".into());
                };
                if !self.plain(&fields) {
                    return Err("a payload with proof fields is not represented".into());
                }
                self.shapes(at, At::HERE, &fields)
            })
            .collect()
    }

    /// No field is a proof or mentions a field before it: the record's
    /// snapshot is the plain product [`Build::product_type`] builds.
    fn plain(&self, fields: &[(Sym, Shape)]) -> bool {
        fields.iter().enumerate().all(|(i, (_, s))| {
            !matches!(self.st.shape_view(*s), ShapeView::Proof { .. })
                && !shape_bound_below(self.st, *s, i as u32, 0)
        })
    }

    /// The types of a record's fields: each under the binders of the fields
    /// before it, which it mentions as bound variables, the nearest
    /// innermost, and in `Sort 0` for a proof, else in `Type`
    /// (`types.logical.snapshot`).
    fn field_types(
        &mut self,
        at: Under,
        fields: &[(Sym, Shape)],
    ) -> Result<Vec<(Id, u32)>, String> {
        let mut inner = at;
        let mut out = Vec::with_capacity(fields.len());
        for &(_, s) in fields {
            let level = match self.st.shape_view(s) {
                ShapeView::Proof { .. } => 0,
                _ => 1,
            };
            out.push((self.shape(inner, s)?, level));
            inner = self.memo.binders.push(inner, Some(s));
        }
        Ok(out)
    }
}

/// A record shape's types where it is read.
enum RecordTypes {
    /// Of a record none of whose fields is a proof or mentions another.
    Plain(Rc<Product>),
    /// Each field's type under the binders of the fields before it, with
    /// its universe.
    Dependent {
        types: Vec<(Id, u32)>,
        tail: Id,
        unit: Id,
    },
}

/// A snapshot shape with its kernel types: each node's type, and a
/// record's marker or an enum's variants.
struct Lowered {
    ty: Id,
    kind: LoweredKind,
}

enum LoweredKind {
    /// A scalar, with the model function of its type when that is a type
    /// variable (`a::model_of`), and the shape of its elements when it is
    /// an array's or a slice's snapshot.
    Scalar {
        model_of: Option<Id>,
        elem: Option<Box<Lowered>>,
    },
    Record {
        fields: Vec<Lowered>,
        tail: Id,
    },
    Enum {
        variants: Vec<Vec<Lowered>>,
    },
}

/// What becomes of each kernel type of a shape ([`Lowered::map`]).
type OnType<'a> = &'a dyn Fn(&mut Build<'_>, Id) -> Result<Id, String>;

impl Lowered {
    /// The same shape under `n` more binders.
    fn shift(&self, b: &mut Build<'_>, n: u32) -> Result<Lowered, String> {
        self.map(b, &|b, t| b.shift(t, n, 0))
    }

    /// Every kernel type of the shape, mapped by `f`.
    fn map(&self, b: &mut Build<'_>, f: OnType) -> Result<Lowered, String> {
        fn all(b: &mut Build<'_>, f: OnType, xs: &[Lowered]) -> Result<Vec<Lowered>, String> {
            xs.iter().map(|x| x.map(b, f)).collect()
        }
        Ok(Lowered {
            ty: f(b, self.ty)?,
            kind: match &self.kind {
                LoweredKind::Scalar { model_of, elem } => LoweredKind::Scalar {
                    model_of: model_of.map(|t| f(b, t)).transpose()?,
                    elem: elem
                        .as_ref()
                        .map(|e| e.map(b, f).map(Box::new))
                        .transpose()?,
                },
                LoweredKind::Record { fields, tail } => LoweredKind::Record {
                    fields: all(b, f, fields)?,
                    tail: f(b, *tail)?,
                },
                LoweredKind::Enum { variants } => LoweredKind::Enum {
                    variants: variants
                        .iter()
                        .map(|v| all(b, f, v))
                        .collect::<Result<_, _>>()?,
                },
            },
        })
    }

    fn types(xs: &[Lowered]) -> Vec<Id> {
        xs.iter().map(|x| x.ty).collect()
    }
}

/// The constructors of the inductive type that a model's type names, each
/// with its field types at the type's arguments, and those arguments.
type CtorsAt = (Vec<(String, Vec<Id>)>, Vec<Id>);

impl Lower<'_> {
    /// The head constant of a kernel term and its arguments.
    fn head(&self, t: Id) -> Option<(&str, Vec<u32>, Vec<Id>)> {
        let mut args = vec![];
        let mut head = t;
        loop {
            match self.st.view(head) {
                KernelView::App { r#fn, arg } => {
                    args.push(arg);
                    head = r#fn;
                }
                KernelView::Constant { name, levels } => {
                    args.reverse();
                    return Some((self.st.name(name), self.st.items(levels), args));
                }
                _ => return None,
            }
        }
    }

    /// The constructors of the inductive type that `r` names.
    fn ctors_at(&mut self, r: Id) -> Result<CtorsAt, String> {
        let Some((name, _, args)) = self.head(r) else {
            return Err("a model whose type is not an inductive type".into());
        };
        let ind = declared(&self.scope.program.inductives, name)
            .ok_or_else(|| format!("a model at {name}, which is not an inductive type"))?;
        if args.len() != ind.params as usize {
            return Err(format!(
                "a model at {name} with the wrong number of arguments"
            ));
        }
        // A field's type mentions no earlier field, so taking off a field's
        // binder only lowers the indices of the outer variables.
        let unused = self.build().c("PUnit.unit", &[1]);
        let mut ctors = vec![];
        for k in &ind.ctors {
            let mut ty = stored::intern(self.st, &k.r#type)?;
            for &a in &args {
                let KernelView::Pi { body, .. } = self.st.view(ty) else {
                    return Err(format!("the constructor {} has too few parameters", k.name));
                };
                ty = self.build().instantiate(0, a, body)?;
            }
            let mut fields = vec![];
            while let KernelView::Pi { domain, body } = self.st.view(ty) {
                fields.push(domain);
                ty = self.build().instantiate(0, unused, body)?;
            }
            ctors.push((k.name.clone(), fields));
        }
        Ok((ctors, args))
    }

    /// The model of `value`, a snapshot of shape `x`, at the type `r`
    /// (`Tm::Model`).
    fn model(&mut self, x: &Lowered, value: Id, r: Id) -> Result<Id, String> {
        match &x.kind {
            // An integer snapshot is its value with a proof of its fit, and
            // its model is the value; a value of a type variable `a` at `a`'s
            // model type is `a::model_of` of it; any other scalar is its own
            // model.
            LoweredKind::Scalar {
                model_of: Some(f), ..
            } if r != x.ty => Ok(self.st.app(*f, value)),
            LoweredKind::Scalar { elem, .. } => {
                let pair = match self.head(x.ty) {
                    Some(("PSigma", levels, args)) if levels == [1, 0] => args,
                    _ => return Ok(value),
                };
                let &[first, family] = &pair[..] else {
                    return Ok(value);
                };
                let list = self
                    .build()
                    .call("PSigma.fst", &[1, 0], [first, family, value]);
                if first == r {
                    return Ok(list);
                }
                // an array's or a slice's list of its elements' models
                // (`types.logical.model.structural`): each element mapped
                // to its model by the list's recursor
                let (Some(x), Some(e), Some(m)) = (elem, self.list_of(first), self.list_of(r))
                else {
                    return Ok(value);
                };
                self.models(x, e, m, list)
            }
            LoweredKind::Record { fields, tail } => {
                let (ctors, args) = self.ctors_at(r)?;
                let [(ctor, rs)] = &ctors[..] else {
                    return Err(
                        "the model of a struct at a type with other than one constructor".into(),
                    );
                };
                if rs.len() != fields.len() {
                    return Err(format!("the model {ctor} has a different number of fields"));
                }
                let types = Lowered::types(fields);
                let families = self.build().families(&types, *tail)?;
                let mut parts = args;
                for (i, (f, &r)) in fields.iter().zip(rs).enumerate() {
                    let field = self.build().project(&types, &families, value, i)?;
                    parts.push(self.model(f, field, r)?);
                }
                Ok(self.build().call(ctor, &[], parts))
            }
            LoweredKind::Enum { variants } => {
                let (ctors, args) = self.ctors_at(r)?;
                if ctors.len() != variants.len() {
                    return Err("the model of an enum at a type with other constructors".into());
                }
                let mut arms = vec![];
                for ((ctor, rs), fields) in ctors.iter().zip(variants) {
                    if rs.len() != fields.len() {
                        return Err(format!("the model {ctor} has a different number of fields"));
                    }
                    arms.push(self.variant_model(ctor, &args, fields, rs)?);
                }
                let payloads: Vec<Vec<Id>> = variants.iter().map(|v| Lowered::types(v)).collect();
                let b = &mut self.build();
                let types = b.enum_types(payloads)?;
                let goal = b.shift(r, 1, 0)?;
                let family = b.st.lam(x.ty, goal);
                b.enum_cases(&types, family, 1, &arms, value)
            }
        }
    }

    /// `E` of the type `List E`.
    fn list_of(&self, t: Id) -> Option<Id> {
        match self.head(t) {
            Some(("List", _, args)) => match args[..] {
                [e] => Some(e),
                _ => None,
            },
            _ => None,
        }
    }

    /// The list of the models at `m` of the elements of `list`, each of
    /// type `e` and shape `x`.
    fn models(&mut self, x: &Lowered, e: Id, m: Id, list: Id) -> Result<Id, String> {
        // `fun (head : e) (tail : List e) (done : List m) => ..`
        let b = &mut self.build();
        let (e1, m1) = (b.shift(e, 1, 0)?, b.shift(m, 1, 0)?);
        let (m2, m3) = (b.shift(m, 2, 0)?, b.shift(m, 3, 0)?);
        let inner = x.shift(b, 3)?;
        let (done, head) = (b.st.bound(0), b.st.bound(2));
        let model = self.model(&inner, head, m3)?;
        let b = &mut self.build();
        let motive = {
            let (es, ms) = (b.call("List", &[], [e]), b.call("List", &[], [m1]));
            b.st.lam(es, ms)
        };
        let none = b.call("List.Nil", &[], [m]);
        let more = {
            let cons = b.call("List.Cons", &[], [m3, model, done]);
            let (es, ms) = (b.call("List", &[], [e1]), b.call("List", &[], [m2]));
            let done = b.st.lam(ms, cons);
            let tail = b.st.lam(es, done);
            b.st.lam(e, tail)
        };
        Ok(b.call("List.rec", &[1], [e, motive, none, more, list]))
    }

    /// `fun c0 .. cn => ctor args (model c0) .. (model cn)`, for a variant
    /// with the components `fields`, whose models have the types `rs`.
    fn variant_model(
        &mut self,
        ctor: &str,
        args: &[Id],
        fields: &[Lowered],
        rs: &[Id],
    ) -> Result<Id, String> {
        let n = fields.len() as u32;
        let mut parts = args
            .iter()
            .map(|&a| self.build().shift(a, n, 0))
            .collect::<Result<Vec<_>, _>>()?;
        for (j, (f, &r)) in fields.iter().zip(rs).enumerate() {
            let component = self.st.bound(n - 1 - j as u32);
            let r = self.build().shift(r, n, 0)?;
            let f = f.shift(&mut self.build(), n)?;
            parts.push(self.model(&f, component, r)?);
        }
        let b = &mut self.build();
        let mut arm = b.call(ctor, &[], parts);
        for (j, f) in fields.iter().enumerate().rev() {
            let domain = b.shift(f.ty, j as u32, 0)?;
            arm = b.st.lam(domain, arm);
        }
        Ok(arm)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13::terms::{corpus_terms_for_tests, intern};
    use crate::proof_kernel::{Ctor, Inductive, Term};

    fn alone(st: &mut Store, names: &[String], t: TmId) -> Result<Id, String> {
        let scope = Scope {
            program: &Program::default(),
            l: &[],
            names,
        };
        lower_id(st, &scope, &mut Memo::default(), t)
    }

    #[test]
    fn a_name_is_the_index_of_the_innermost_binder_it_names() {
        let st = &mut Store::new();
        let names = ["x".to_owned(), "y".to_owned(), "x".to_owned()];
        let (x, y, local) = (mk::var(st, "x"), mk::var(st, "y"), mk::bound(st, 0));
        let app = mk::apps(st, x, [y, local]);
        let lam = mk::lam(st, y, app);
        let pi = mk::pi(st, x, lam);
        let term = mk::let_e(st, y, x, pi);

        let b: Vec<TmId> = (0..5).map(|i| mk::bound(st, i)).collect();
        let app = mk::apps(st, b[3], [b[4], b[0]]);
        let lam = mk::lam(st, b[3], app);
        let pi = mk::pi(st, b[1], lam);
        let expected = mk::let_e(st, b[1], b[0], pi);
        assert_eq!(alone(st, &names, term), Ok(expected.0));
        assert!(alone(st, &[], term).is_err());
    }

    /// One field read under binders of two struct types is a different
    /// projection under each, though the two reads are one term.
    #[test]
    fn a_field_is_read_from_the_shape_of_its_own_binder() {
        let st = &mut Store::new();
        let nat = mk::c(st, "Nat", &[]);
        let nat = mk::scalar(st, nat);
        let first = mk::record_shape(st, "S", &[("f".into(), nat), ("g".into(), nat)]);
        let second = mk::record_shape(st, "S", &[("g".into(), nat), ("f".into(), nat)]);
        let value = mk::bound(st, 0);
        let read = mk::field(st, value, "f");
        let [first, second] = [first, second].map(|s| {
            let ty = mk::shape_ty(st, s);
            mk::lam(st, ty, read)
        });
        let both = mk::app(st, first, second);
        let (a, b) = (
            alone(st, &[], first).unwrap(),
            alone(st, &[], second).unwrap(),
        );
        let expected = st.app(a, b);
        assert_eq!(alone(st, &[], both), Ok(expected));
        let head = |st: &Store, t| match st.view(t) {
            KernelView::Lam { body, .. } => match st.view(body) {
                KernelView::App { arg, .. } => arg,
                _ => panic!("a projection"),
            },
            _ => panic!("a function"),
        };
        // the first field of the binder, and the first of what is left of it
        assert_eq!(head(st, a), value.0);
        assert_ne!(head(st, b), value.0);
    }

    /// The model of a snapshot of a closed type is the term built for that
    /// snapshot, and what it is made of is built once for every scope.
    #[test]
    fn the_model_of_a_closed_type_is_built_once() {
        let st = &mut Store::new();
        let nat = mk::c(st, "Nat", &[]);
        let nat_shape = mk::scalar(st, nat);
        let none = mk::record_shape(st, "E.None", &[]);
        let some = mk::record_shape(st, "E.Some", &[("0".into(), nat_shape)]);
        let shape = mk::enum_shape(st, "E", &[("None".into(), none), ("Some".into(), some)]);
        let model = mk::c(st, "E", &[]);
        let constant = |name: &str| Term::Constant {
            name: name.into(),
            levels: vec![],
        };
        let ctor = |name: &str, r#type| Ctor {
            name: name.into(),
            r#type,
        };
        let from_nat = Term::Pi {
            domain: Box::new(constant("Nat")),
            body: Box::new(constant("E")),
        };
        let mut program = Program::default();
        program.inductives.push(Inductive {
            name: "E".into(),
            params: 0,
            r#type: Term::Sort { level: 1 },
            ctors: vec![ctor("E.None", constant("E")), ctor("E.Some", from_nat)],
            after: None,
        });

        let first = Memo::default();
        for names in [&["x"][..], &["x", "y"], &["y", "x", "z"]] {
            let names: Vec<String> = names.iter().map(|x| x.to_string()).collect();
            let snapshot = LogicalTy::Snap { s: shape };
            let l = names.iter().map(|x| (x.clone(), snapshot.clone()));
            let l: Vec<_> = l.collect();
            let scope = &Scope {
                program: &program,
                l: &l,
                names: &names,
            };
            let x = mk::var(st, "x");
            let read = mk::model(st, x, model);
            let under = mk::lam(st, nat, read);
            let memo = &mut Memo::beside(&first.closed);
            let kept = [read, under].map(|t| lower_id(st, scope, memo, t).unwrap());

            let memo = &mut Memo::default();
            let mut lower = Lower { st, scope, memo };
            let types = lower.lowered(Under::NONE, shape).unwrap();
            let mut built = |depth| {
                let i = var_index(&names, depth, "x").unwrap();
                let value = lower.st.bound(i);
                lower.model(&types, value, model.0).unwrap()
            };
            let (here, inside) = (built(0), built(1));
            assert_eq!(kept, [here, st.lam(nat.0, inside)]);
            assert_eq!(first.closed.borrow().models.len(), 1);
        }
    }

    /// What is kept from the terms lowered before never changes a term's
    /// lowering, or why it has none.
    #[test]
    fn a_kept_memo_changes_no_lowering() {
        let st = &mut Store::new();
        let terms: Vec<TmId> = corpus_terms_for_tests()
            .iter()
            .map(|t| intern(st, t).unwrap())
            .collect();
        let names = std::cell::RefCell::new(std::collections::BTreeSet::new());
        for t in &terms {
            t.any_var(st, &|x| {
                names.borrow_mut().insert(x.to_string());
                false
            });
        }
        let names: Vec<String> = names.into_inner().into_iter().collect();
        let mut memo = Memo::default();
        let (mut lowered, mut refused) = (0, 0);
        for &t in &terms {
            let scope = Scope {
                program: &Program::default(),
                l: &[],
                names: &names,
            };
            let kept = lower_id(st, &scope, &mut memo, t);
            match &kept {
                Ok(id) => {
                    assert!(!st.info(*id).has_core());
                    lowered += 1;
                }
                Err(_) => refused += 1,
            }
            assert_eq!(kept, alone(st, &names, t), "{t:?}");
        }
        assert!(lowered > 1000, "lowered {lowered}, refused {refused}");
    }
}
