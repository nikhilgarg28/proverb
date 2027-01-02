//! Core terms lowered to terms of the proof kernel in the same store
//! (`Kernel.lower` in the Lean model).
//!
//! A kernel term is a Core term already: lowering changes only Core's own
//! nodes and variables. So a part with neither ([`Info`]) is its own
//! lowering, whatever binders it sits under, and is passed over without a
//! look inside. A variable becomes the kernel's variable of its name
//! ([`Scope::vars`]), wherever it stands; a Core node reads the snapshot
//! shapes of the binders it mentions too ([`Ctx`]). What each
//! part becomes is remembered by exactly what it reads ([`Lo::seen`]), so
//! a part a term shares is lowered once for each place that can tell.
//!
//! [`Info`]: proverb_store::terms::Info

use super::kernel::{is_model_fn_name, model_fn_name};
use super::lookup::{declared, position};
use super::snaps::{self, SnapDecl};
use super::terms::{
    Parts, ShapeView, Terms, TmId as Tm, View, instantiate, map_free, mk, shift, unshift,
};
use super::{EnumDecl, LogicalTy, Program, Shape, StructDecl};
use crate::layered::LayeredVec;
use crate::proof_kernel::{Inductive, stored};
use crate::runtime_model::{self, ModelOrigin};
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Info, Store, Sym};
use std::cell::RefCell;
use std::rc::Rc;

/// During elaboration, logical declarations can still be waiting for
/// their constructors. Only their result sorts are needed for products.
/// Core itself always reads the admitted declarations.
pub trait ResultSorts: Sync {
    fn result_sort(&self, name: &str, arity: usize) -> Option<crate::proof_kernel::Level>;
}

/// The type declarations of a program: what lowering reads of it
/// (`Kernel.TypeDecls`).
#[derive(Clone, Copy)]
pub struct TypeDecls<'a> {
    pub pending: Option<&'a dyn ResultSorts>,
    pub inductives: &'a LayeredVec<Inductive>,
    pub structs: &'a LayeredVec<StructDecl>,
    pub enums: &'a LayeredVec<EnumDecl>,
    pub snaps: &'a LayeredVec<SnapDecl>,
}

/// The snapshot type of a struct, enum or union at arguments
/// ([`TypeDecls::snap_at`]).
pub struct SnapAt<'a> {
    pub decl: &'a SnapDecl,
    /// Each variant's name with the record shape of its fields there.
    pub variants: Vec<(Sym, Shape)>,
}

impl<'a> TypeDecls<'a> {
    pub fn snap(&self, name: &str) -> Option<&'a SnapDecl> {
        declared(self.snaps, name)
    }

    /// The declaration of the named shape `s`, with its variants there; none
    /// where `s` is another shape or its type has no declaration
    /// (`TypeDecls.snapAt`).
    pub fn snap_at(&self, st: &mut Store, s: Shape) -> Option<SnapAt<'a>> {
        let ShapeView::Named { name, args } = st.shape_view(s) else {
            return None;
        };
        let decl = self.snap(st.name(name))?;
        let args = st.tms_items(args);
        (args.len() == decl.params.len()).then(|| SnapAt {
            decl,
            variants: decl.variants_at(st, &args),
        })
    }

    /// The fields of a struct's or a tuple's shape (`TypeDecls.fieldsOf`).
    pub fn fields_of(&self, st: &mut Store, s: Shape) -> Option<Vec<(Sym, Shape)>> {
        let record = match st.shape_view(s) {
            ShapeView::Named { .. } => {
                let at = self.snap_at(st, s)?;
                at.decl.is_struct.then(|| at.variants[0].1)?
            }
            _ => s,
        };
        match st.shape_view(record) {
            ShapeView::Record { fields, .. } => Some(st.parts_items(fields)),
            _ => None,
        }
    }

    /// The variants of an enum's or a union's shape, each with the record
    /// shape of its payload (`TypeDecls.variantsOf`).
    pub fn variants_of(&self, st: &mut Store, s: Shape) -> Option<Vec<(Sym, Shape)>> {
        let at = self.snap_at(st, s)?;
        (!at.decl.is_struct).then_some(at.variants)
    }
}

impl Program {
    pub fn types(&self) -> TypeDecls<'_> {
        TypeDecls {
            pending: None,
            inductives: &self.inductives,
            structs: &self.structs,
            enums: &self.enums,
            snaps: &self.snaps,
        }
    }
}

/// What lowering needs to know besides the term: the program's type
/// declarations, the logical context, and the names of the binders the
/// term is under, outermost first.
pub struct Scope<'a> {
    pub types: TypeDecls<'a>,
    pub l: &'a [(String, LogicalTy)],
    pub names: &'a [String],
    /// The variable in the kernel's telescope that each of `names` is.
    /// Without them a variable becomes the index of the binder its name
    /// names, which depends on how many binders it is under.
    pub vars: Option<&'a [Id]>,
    /// How many of `names`, from the first, the types in scope bring. Only
    /// among them is `a::model_of` the reader of the type `a`'s model: a body
    /// may bind a value of that name for another `a` (`TypeDecls.isType`).
    pub readers: usize,
    /// The other possible readers enter `names` locally at an open.
    pub opened: &'a [super::Name],
}

/// What is kept between the terms lowered in one scope: each part they
/// share is lowered once. It says nothing in another scope, nor once the
/// store has dropped a term it holds.
///
/// With [`Scope::vars`] a scope may grow: what a term was lowered to still
/// stands when names are added that none of it reads ([`changes_meaning`]).
/// What was lowered since the scope had some length goes when it is cut
/// back to it ([`Memo::cut`]).
#[derive(Default)]
pub struct Memo {
    /// Each context but [`Ctx::OUTSIDE`] by its innermost binder, and its
    /// depth.
    binders: Vec<(Binder, u32)>,
    contexts: FxMap<Binder, Ctx>,
    /// [`Lo::seen`] of a context, by how many binders a part mentions and
    /// whether it has a variable.
    seen: FxMap<(Ctx, u32, bool), Ctx>,
    /// Lowered terms and shapes, by what each sees of its context.
    parts: FxMap<(Id, Ctx), Tm>,
    products: FxMap<(Shape, Ctx, At), Rc<Product>>,
    /// Whether a shape holds a value with its own model
    /// ([`Lo::holds_own_model`]).
    own: FxMap<Shape, bool>,
    ctors: FxMap<Tm, Rc<CtorsAt>>,
    /// The field values an [`At`] reads a shape at.
    fills: Vec<Rc<Vec<Tm>>>,
    /// What reads nothing from around it, the same in every scope of one
    /// program in one store.
    closed: Rc<RefCell<Closed>>,
    /// The length of the scope now, and what was kept at each length since
    /// it was 0, in order.
    length: usize,
    kept: Vec<(usize, Kept)>,
}

/// A key of one of the tables of a [`Memo`] that depend on the scope.
enum Kept {
    Part((Id, Ctx)),
    Product((Shape, Ctx, At)),
}

/// Whether a name `x` added to a scope, which has it already if it is `taken`,
/// can change what a term lowered there becomes: it hides the other one, or it
/// is the reader of a type variable's model, which a value of that type is
/// lowered with where there is one.
pub fn changes_meaning(taken: bool, x: &str) -> bool {
    taken || is_model_fn_name(x)
}

/// See [`Memo::closed`].
#[derive(Default)]
struct Closed {
    /// Lowered terms and shapes with no variable and no loose index.
    parts: FxMap<Id, Tm>,
    /// The declaration of each named shape, by its place in the program, with
    /// its variants at the shape's arguments.
    snaps: FxMap<Shape, Named>,
    /// The name and the fields of each record shape.
    records: FxMap<Shape, (Sym, Fields)>,
}

/// The fields of a record shape, shared by all that read them.
type Fields = Rc<[(Sym, Shape)]>;

/// See [`Closed::snaps`].
#[derive(Clone)]
struct Named {
    decl: usize,
    variants: Rc<Vec<(Sym, Shape)>>,
}

impl Memo {
    /// An empty memo for another scope, with what `self` holds of closed
    /// parts.
    pub fn beside(&self) -> Memo {
        Memo {
            closed: Rc::clone(&self.closed),
            ..Memo::default()
        }
    }

    /// The scope is `length` names long now.
    pub fn at_length(&mut self, length: usize) {
        debug_assert!(self.kept.last().is_none_or(|(at, _)| *at <= length));
        self.length = length;
    }

    /// Forget what was lowered in a scope longer than `length`, to which it
    /// is cut back.
    pub fn cut(&mut self, length: usize) {
        while let Some((_, kept)) = self.kept.pop_if(|(at, _)| *at > length) {
            match kept {
                Kept::Part(k) => drop(self.parts.remove(&k)),
                Kept::Product(k) => drop(self.products.remove(&k)),
            }
        }
        self.length = length;
    }

    /// What the part `t`, which says `info` of itself, became in `ctx`.
    fn part(&self, t: Id, ctx: Ctx, info: Info) -> Option<Tm> {
        if closed(info) {
            return self.closed.borrow().parts.get(&t).copied();
        }
        self.parts.get(&(t, ctx)).copied()
    }

    fn keep(&mut self, t: Id, ctx: Ctx, info: Info, lowered: Tm) {
        if closed(info) {
            self.closed.borrow_mut().parts.insert(t, lowered);
        } else {
            self.parts.insert((t, ctx), lowered);
            self.kept.push((self.length, Kept::Part((t, ctx))));
        }
    }
}

/// Whether a part with this information is closed: it names no variable and
/// mentions no binder around it.
fn closed(info: Info) -> bool {
    info.closed() && !info.has_var()
}

/// `t` lowered to a kernel term, in `st`.
pub fn lower_id(st: &mut Store, scope: &Scope, memo: &mut Memo, t: Tm) -> Result<Id, String> {
    Ok(Lo { st, scope, memo }.tm(Ctx::OUTSIDE, t)?.0)
}

/// The type `a` lowered to a kernel term, in `st`.
pub fn lower_ty_id(
    st: &mut Store,
    scope: &Scope,
    memo: &mut Memo,
    a: &LogicalTy,
) -> Result<Id, String> {
    Ok(Lo { st, scope, memo }.ty(a)?.0)
}

/// The types of a record's fields, each under the binders of those before it,
/// with the universe it is in: 0 for a proof (`Kernel.fieldTypes`).
pub fn lower_field_types(
    st: &mut Store,
    scope: &Scope,
    memo: &mut Memo,
    fields: &[(Sym, Shape)],
) -> Result<Vec<(Tm, u32)>, String> {
    Lo { st, scope, memo }.field_types(Ctx::OUTSIDE, fields)
}

/// The binders a part of the term being lowered is under, by its place in
/// [`Memo::binders`]: how many, and the snapshot shape of each whose domain
/// is one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Ctx(u32);

impl Ctx {
    /// Under no binder of the term.
    const OUTSIDE: Ctx = Ctx(0);
}

/// The innermost binder of a [`Ctx`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Binder {
    /// The sort of a type bound by a lambda or a dependent function.
    /// Include it in the memo key even when no snapshot shape is known.
    sort: Option<u32>,
    outer: Ctx,
    shape: Option<Shape>,
}

/// Where a shape was written, from here: `out` binders out, then under
/// `under` binders of fields before it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct At {
    out: u32,
    under: u32,
    /// The values of the `under` binders: a field whose snapshot names the
    /// fields before it is read at those fields of its struct value
    /// (`types.tuple.dependent`). Without them it names none.
    fill: Option<Fill>,
}

/// Values of field binders, outermost first, by their place in
/// [`Memo::fills`]. They were lowered `out` binders out from here.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Fill {
    at: u32,
    out: u32,
}

impl At {
    const HERE: At = At {
        out: 0,
        under: 0,
        fill: None,
    };

    /// The place of field `i` of a record written here: under the binders
    /// of the fields before it.
    fn after(self, i: usize) -> At {
        At {
            under: self.under + i as u32,
            ..self
        }
    }

    /// This place from `n` more binders in.
    fn under_more(self, n: u32) -> At {
        At {
            out: self.out + n,
            fill: self.fill.map(|f| Fill {
                out: f.out + n,
                ..f
            }),
            ..self
        }
    }
}

/// The snapshot type of a record at one place: its fields' types, each
/// under the binders of the fields before it and in `Sort 0` for a proof,
/// else in `Type`, and its marker's type and value.
struct Product {
    kind: ProductKind,
    tail: Tm,
    unit: Tm,
}

enum ProductKind {
    /// No field is a proof or names a field before it: their types outside
    /// the record, and the family of each pair ([`runtime_model::families`]).
    Plain {
        types: Vec<Tm>,
        families: Vec<Tm>,
    },
    Telescope(Vec<(Tm, u32)>),
}

/// How a struct or tuple value is made and read where its shape was written.
enum Struct {
    /// A tuple or a payload is the pairs of its components.
    Product(Rc<Product>),
    /// A struct has its own inductive type, at these arguments.
    Named {
        of: Named,
        args: Vec<Tm>,
        levels: Vec<u32>,
    },
}

/// One lowering's working state.
struct Lo<'a> {
    st: &'a mut Store,
    scope: &'a Scope<'a>,
    memo: &'a mut Memo,
}

impl<'a> Lo<'a> {
    // -- Contexts ---------------------------------------------------------

    fn depth(&self, ctx: Ctx) -> u32 {
        match ctx.0.checked_sub(1) {
            Some(i) => self.memo.binders[i as usize].1,
            None => 0,
        }
    }

    /// `ctx` under one more binder.
    fn under(&mut self, outer: Ctx, shape: Option<Shape>) -> Ctx {
        self.under_at(outer, shape, None)
    }

    fn under_at(&mut self, outer: Ctx, shape: Option<Shape>, sort: Option<u32>) -> Ctx {
        let b = Binder { outer, shape, sort };
        if let Some(&c) = self.memo.contexts.get(&b) {
            return c;
        }
        self.memo.binders.push((b, self.depth(outer) + 1));
        let c = Ctx(self.memo.binders.len() as u32);
        self.memo.contexts.insert(b, c);
        c
    }

    /// `ctx` under `j` field binders of unknown shape.
    fn under_fields(&mut self, ctx: Ctx, j: u32) -> Ctx {
        (0..j).fold(ctx, |c, _| self.under(c, None))
    }

    /// `ctx` under a binder of type `domain`, whose snapshot shape it is
    /// when `domain` is a snapshot type.
    fn under_domain(&mut self, ctx: Ctx, domain: Tm) -> Ctx {
        let shape = match self.st.tm_view(domain) {
            View::ShapeTy { s } => Some(s),
            View::Sort { u } => return self.under_at(ctx, None, Some(u)),
            _ => None,
        };
        self.under(ctx, shape)
    }

    fn binder(&self, ctx: Ctx) -> Option<Binder> {
        let i = ctx.0.checked_sub(1)?;
        Some(self.memo.binders[i as usize].0)
    }

    /// The binders outside the last `k`.
    fn outer(&self, ctx: Ctx, k: u32) -> Result<Ctx, String> {
        (0..k)
            .try_fold(ctx, |c, _| Some(self.binder(c)?.outer))
            .ok_or_else(|| "a shape written outside the term".to_string())
    }

    /// The binders where a shape written at `k` was written.
    fn context(&mut self, ctx: Ctx, k: At) -> Result<Ctx, String> {
        let outer = self.outer(ctx, k.out)?;
        Ok(self.under_fields(outer, k.under))
    }

    /// What a part that says `info` of itself reads of `ctx`, as a context:
    /// the shapes of the binders it mentions and of those these shapes
    /// mention in turn, and with a variable among them that becomes an
    /// index, how many binders there are. The part lowers to the same term
    /// in both contexts.
    fn seen(&mut self, ctx: Ctx, info: Info) -> Ctx {
        // only a Core node reads a shape
        let mentioned = if info.has_other_core() {
            info.loose()
        } else {
            0
        };
        let index = self.scope.vars.is_none();
        let key = (ctx, mentioned, index && info.has_var());
        if let Some(&c) = self.memo.seen.get(&key) {
            return c;
        }
        let (mut reach, mut var) = (mentioned, index && info.has_var());
        let mut shapes = vec![];
        let mut at = ctx;
        while (shapes.len() as u32) < reach {
            let Some(b) = self.binder(at) else { break };
            at = b.outer;
            shapes.push((b.shape, b.sort));
            if let Some(s) = b.shape {
                // the shape was written outside its binder
                let info = self.st.info(s.0);
                reach = reach.max(shapes.len() as u32 + info.loose());
                var |= index && info.has_var();
            }
        }
        let outer = if var { self.depth(at) } else { 0 };
        let mut c = self.under_fields(Ctx::OUTSIDE, outer);
        for (shape, sort) in shapes.into_iter().rev() {
            c = self.under_at(c, shape, sort);
        }
        self.memo.seen.insert(key, c);
        c
    }

    /// A kernel type lowered where a shape was written at `k`, `depth`
    /// binders in, as one here.
    fn here(&mut self, k: At, t: Tm, depth: u32) -> Result<Tm, String> {
        let fill = k
            .fill
            .map(|f| (Rc::clone(&self.memo.fills[f.at as usize]), f.out));
        let mut named = false;
        let out = map_free(self.st, t, depth, &mut |st, r, d| {
            if r >= k.under {
                return mk::bound(st, r - k.under + k.out + d);
            }
            // a field before it the shape names: its value, here
            match fill
                .as_ref()
                .and_then(|(f, out)| Some((*f.get((k.under - 1 - r) as usize)?, out)))
            {
                Some((v, out)) => shift(st, v, out + d),
                None => {
                    named = true;
                    mk::bound(st, r + d)
                }
            }
        });
        if named {
            return Err(LEFT_OUT.into());
        }
        Ok(out)
    }

    // -- Shapes of terms --------------------------------------------------

    /// The fields of a record shape, by name; `None` for another shape.
    fn record(&self, s: Shape) -> Option<(Sym, Fields)> {
        if let Some(known) = self.memo.closed.borrow().records.get(&s) {
            return Some(known.clone());
        }
        let ShapeView::Record { name, fields } = self.st.shape_view(s) else {
            return None;
        };
        let record = (name, Fields::from(self.st.parts_items(fields)));
        let mut closed = self.memo.closed.borrow_mut();
        closed.records.insert(s, record.clone());
        Some(record)
    }

    fn is_proof(&self, s: Shape) -> bool {
        matches!(self.st.shape_view(s), ShapeView::Proof { .. })
    }

    /// The shape a scalar spells as a type, or `s` itself.
    fn spelled(&self, s: Shape) -> Shape {
        match self.st.shape_view(s) {
            ShapeView::Scalar { r#type } => match self.st.tm_view(r#type) {
                View::ShapeTy { s } => s,
                _ => s,
            },
            _ => s,
        }
    }

    /// The shape of a term that names a struct value, read from the
    /// context, with where it was written ([`At`]): a binder's domain was
    /// written under the binders outside it, so the shape of the variable
    /// `i` is `i + 1` binders out, and a field's under the binders of the
    /// fields before it.
    fn shape_of(&mut self, ctx: Ctx, t: Tm) -> Result<(Shape, At), String> {
        match self.st.tm_view(t) {
            View::Bound { i } => self
                .outer(ctx, i)
                .ok()
                .and_then(|c| self.binder(c)?.shape)
                .map(|s| {
                    (
                        s,
                        At {
                            out: i + 1,
                            ..At::HERE
                        },
                    )
                })
                .ok_or_else(|| {
                    "a bound variable that is not a described runtime value".to_string()
                }),
            // a variable of a snapshot type, written as the type or as
            // the term `ShapeTy s` naming it (`types.logical.snapshot`)
            View::Var { x } => {
                let x = self.st.name(x);
                fn written(st: &Store, a: &LogicalTy) -> Option<Shape> {
                    match a {
                        LogicalTy::Ty { r#type } => match st.tm_view(*r#type) {
                            View::ShapeTy { s } => Some(s),
                            _ => None,
                        },
                        LogicalTy::Defined { r#type, .. } => written(st, r#type),
                        _ => None,
                    }
                }
                super::kernel::lookup(self.scope.l, x)
                    .and_then(|a| a.shape().or_else(|| written(self.st, a)))
                    .map(|s| (s, At::HERE))
                    .ok_or_else(|| format!("{x} is not a described runtime value"))
            }
            View::Field { t, f } => {
                let (s, k) = self.shape_of(ctx, t)?;
                let fields = self.fields_of(s, f)?;
                let i = self.position(&fields, f)?;
                // a field read as a struct or enum; one whose snapshot
                // mentions the fields before it is read at those fields of
                // the value (`types.tuple.dependent`)
                let s = fields[i].1;
                if !super::terms::shape_bound_below(self.st, s, i as u32, 0) {
                    return Ok((self.spelled(s), k.after(i)));
                }
                let before = fields[..i]
                    .iter()
                    .map(|&(g, _)| {
                        let part = self.st.tm(View::Field { t, f: g });
                        self.tm(ctx, part)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok((self.spelled(s), self.filled(k, &before)))
            }
            // Element reads carry their snapshot type explicitly. The
            // kernel still checks the list, index and bound of the read.
            View::App { .. }
                if let Some((_, [of, _, _, _])) = self.args_of(t, "List.get")
                    && let View::ShapeTy { s } = self.st.tm_view(of) =>
            {
                Ok((s, At::HERE))
            }
            View::SetField { t, .. } => self.shape_of(ctx, t),
            View::Record { s, .. } | View::Variant { s, .. } => Ok((s, At::HERE)),
            // a case into a snapshot type, as a payload write states it
            View::Cases { r, .. } => match self.st.tm_view(r) {
                View::Lam { body, .. } => match self.st.tm_view(body) {
                    View::ShapeTy { s } => Ok((s, At::HERE)),
                    _ => Err("the case family does not return a snapshot".into()),
                },
                _ => Err("the case family is not a lambda".into()),
            },
            View::Model { r, .. } => match self.st.tm_view(r) {
                View::ShapeTy { s } => Ok((s, At::HERE)),
                _ => Err("the type of this term is not a struct's snapshot type".into()),
            },
            _ => Err("the type of this term is not a struct's snapshot type".into()),
        }
    }

    /// The declaration of the named shape `s`, with its variants there.
    fn named(&mut self, s: Shape) -> Option<Named> {
        if let Some(n) = self.memo.closed.borrow().snaps.get(&s) {
            return Some(n.clone());
        }
        let ShapeView::Named { name, .. } = self.st.shape_view(s) else {
            return None;
        };
        let name = self.st.name(name);
        let decl = position(self.scope.types.snaps, name)?;
        let named = Named {
            decl,
            variants: Rc::new(self.scope.types.snap_at(self.st, s)?.variants),
        };
        let mut closed = self.memo.closed.borrow_mut();
        closed.snaps.insert(s, named.clone());
        Some(named)
    }

    fn decl(&self, n: &Named) -> &'a SnapDecl {
        &self.scope.types.snaps[n.decl]
    }

    /// The fields of the struct or tuple shape `s`; `None` for another shape.
    fn parts(&mut self, s: Shape) -> Option<Fields> {
        let record = match self.named(s) {
            Some(n) if self.decl(&n).is_struct => n.variants[0].1,
            Some(_) => return None,
            None => s,
        };
        Some(self.record(record)?.1)
    }

    /// The variants of the enum shape `s`, each with its payload's shape.
    fn variants(&mut self, s: Shape) -> Option<Named> {
        self.named(s).filter(|n| !self.decl(n).is_struct)
    }

    /// The fields of the struct shape `s`, to read or write its field `f`.
    fn fields_of(&mut self, s: Shape, f: Sym) -> Result<Fields, String> {
        self.parts(s).ok_or_else(|| {
            format!(
                "a field {} of a value that is not a struct",
                self.st.name(f)
            )
        })
    }

    fn position(&self, fields: &[(Sym, Shape)], f: Sym) -> Result<usize, String> {
        fields
            .iter()
            .position(|e| e.0 == f)
            .ok_or_else(|| format!("no field {}", self.st.name(f)))
    }

    // -- Snapshot types ---------------------------------------------------

    /// No field is a proof or mentions a field before it: the record's
    /// snapshot is the plain product `runtime_model::product_type` builds.
    fn plain(&self, fields: &[(Sym, Shape)]) -> bool {
        fields.iter().enumerate().all(|(i, (_, s))| {
            !self.is_proof(*s) && !super::terms::shape_bound_below(self.st, *s, i as u32, 0)
        })
    }

    /// The type of field `j`, of shape `s`, of a record written at `k`,
    /// here, outside the record: the field is under the binders of the
    /// fields before it, which it does not mention.
    fn field_type(&mut self, ctx: Ctx, k: At, j: u32, s: Shape) -> Result<Tm, String> {
        let written = self.context(ctx, k)?;
        let inner = self.under_fields(written, j);
        let t = self.shape(inner, s)?;
        let t = outside(self.st, t, j)?;
        self.here(k, t, 0)
    }

    /// The result sort of a field headed by a declared inductive, at
    /// this occurrence's levels. Products carry both levels on their head.
    fn field_level(&mut self, t: Tm, ctx: Ctx) -> Result<u32, String> {
        match self.st.tm_view(t) {
            View::Sort { u } => return self.st.level_succ(u),
            View::Pi { domain, body } => {
                let inner = self.under_domain(ctx, domain);
                let u = self.field_level(body, inner)?;
                if u == 0 {
                    return Ok(0);
                }
                let v = self.field_level(domain, ctx)?;
                return self.st.level_max(v, u);
            }
            _ => {}
        }
        use crate::proof_kernel::Term;
        let head = match self.st.tm_view(t) {
            View::App { f, .. } => f,
            _ => t,
        };
        let View::Const { name, levels } = self.st.tm_view(head) else {
            let depth = self.depth(ctx);
            if let View::Bound { i } = self.st.tm_view(head)
                && i < depth
                && let Some(u) = self.binder(self.outer(ctx, i)?).and_then(|b| b.sort)
            {
                return Ok(u);
            }
            let pos = if let Some(vars) = self.scope.vars {
                vars.iter().position(|i| *i == head.0)
            } else if let View::Bound { i } = self.st.tm_view(head) {
                self.scope
                    .l
                    .len()
                    .checked_sub(i.checked_sub(depth).unwrap_or(u32::MAX) as usize + 1)
            } else {
                None
            };
            if let Some((_, LogicalTy::Ty { r#type })) = pos.and_then(|i| self.scope.l.get(i))
                && let View::Sort { u } = self.st.tm_view(*r#type)
            {
                return Ok(u);
            }
            return Ok(1);
        };
        let name = self.st.name(name);
        if name == "PSigma" {
            let [u, v] = self.st.items(levels) else {
                return Err("a product needs two levels".into());
            };
            let u = self.st.level_max(*u, *v)?;
            return self.st.level_max(1, u);
        }
        let Some(i) = declared(self.scope.types.inductives, name) else {
            if let Some(level) = self
                .scope
                .types
                .pending
                .and_then(|p| p.result_sort(name, self.st.items(levels).len()))
            {
                let u = level.intern(self.st)?;
                return self.st.level_at(u, levels);
            }
            // Snapshot declarations are available while their inductives
            // are still being constructed. Their result includes every
            // level argument, including the model slots.
            if let Some(d) = snaps::declared_as(self.scope.types.snaps, name) {
                let us = self.st.items(levels).to_vec();
                return d.level_at(self.st, us);
            }
            return Ok(1);
        };
        let mut ty = &*i.r#type;
        while let Term::Pi { body, .. } = ty {
            ty = body;
        }
        if let Term::Sort { level } = ty {
            let u = level.intern(self.st)?;
            self.st.level_at(u, levels)
        } else {
            Ok(1)
        }
    }

    /// The types of a record's fields: each under the binders of the fields
    /// before it, which it mentions as bound variables, the nearest
    /// innermost, paired with its sort
    /// (`types.logical.snapshot`).
    fn field_types(&mut self, ctx: Ctx, fields: &[(Sym, Shape)]) -> Result<Vec<(Tm, u32)>, String> {
        let mut inner = ctx;
        let mut out = Vec::with_capacity(fields.len());
        for &(_, s) in fields {
            let t = self.shape(inner, s)?;
            let u = if self.is_proof(s) {
                0
            } else {
                self.field_level(t, inner)?
            };
            out.push((t, u));
            inner = self.under(inner, Some(s));
        }
        Ok(out)
    }

    /// The product of the record shape `s`, `name { fields }`, written at
    /// `k`, here.
    fn product(
        &mut self,
        ctx: Ctx,
        k: At,
        s: Shape,
        name: Sym,
        fields: &[(Sym, Shape)],
    ) -> Result<Rc<Product>, String> {
        if let Some(p) = self.memo.products.get(&(s, ctx, k)) {
            return Ok(Rc::clone(p));
        }
        let (tail, unit) = self.marker(name);
        let kind = if self.plain(fields) {
            let types = fields
                .iter()
                .enumerate()
                .map(|(j, e)| self.field_type(ctx, k, j as u32, e.1))
                .collect::<Result<Vec<_>, _>>()?;
            let mut ordinary = true;
            for &ty in &types {
                if self.field_level(ty, ctx)? != 1 {
                    ordinary = false;
                    break;
                }
            }
            if ordinary {
                let families = runtime_model::families(self.st, &types, tail);
                ProductKind::Plain { types, families }
            } else {
                let mut telescope = Vec::with_capacity(types.len());
                for (i, t) in types.into_iter().enumerate() {
                    telescope.push((shift(self.st, t, i as u32), self.field_level(t, ctx)?));
                }
                ProductKind::Telescope(telescope)
            }
        } else {
            let written = self.context(ctx, k)?;
            let mut types = self.field_types(written, fields)?;
            for (j, (t, _)) in types.iter_mut().enumerate() {
                *t = self.here(k, *t, j as u32)?;
            }
            ProductKind::Telescope(types)
        };
        let p = Rc::new(Product { kind, tail, unit });
        self.memo.products.insert((s, ctx, k), Rc::clone(&p));
        let kept = (self.memo.length, Kept::Product((s, ctx, k)));
        self.memo.kept.push(kept);
        Ok(p)
    }

    fn marker(&mut self, name: Sym) -> (Tm, Tm) {
        let origin = ModelOrigin {
            name: self.st.name(name).to_string(),
            arguments: vec![],
        };
        runtime_model::marker(self.st, &origin)
    }

    /// How a value of the struct or tuple shape `s`, written at `k`, is made
    /// and read here.
    fn struct_at(&mut self, ctx: Ctx, k: At, s: Shape) -> Result<Struct, String> {
        if let Some((name, fields)) = self.record(s) {
            let p = self.product(ctx, k, s, name, &fields)?;
            return Ok(Struct::Product(p));
        }
        let of = self.named(s).ok_or("a value that is not a struct")?;
        let args = self.args_at(ctx, k, s)?;
        let levels = self.snap_levels(ctx, self.decl(&of), &args)?;
        Ok(Struct::Named { of, args, levels })
    }

    /// The arguments of the named shape `s`, written at `k`, here.
    fn args_at(&mut self, ctx: Ctx, k: At, s: Shape) -> Result<Vec<Tm>, String> {
        let ShapeView::Named { args, .. } = self.st.shape_view(s) else {
            return Ok(vec![]);
        };
        (self.st.tms_items(args).into_iter())
            .map(|a| self.term_at(ctx, k, a))
            .collect()
    }

    fn snap_levels(&mut self, ctx: Ctx, d: &SnapDecl, args: &[Tm]) -> Result<Vec<u32>, String> {
        let mut us = Vec::new();
        for (i, j) in d.level_slots(self.st) {
            let t = *args.get(i).ok_or("missing snapshot type argument")?;
            let u = self.field_level(t, ctx)?;
            if j as usize >= us.len() {
                us.resize(j as usize + 1, 1);
            }
            us[j as usize] = u;
        }
        Ok(us)
    }

    /// Field `i` of `value`, made as `p` says.
    fn project(&mut self, p: &Struct, value: Tm, i: usize) -> Result<Tm, String> {
        let p = match p {
            Struct::Product(p) => p,
            Struct::Named { of, args, levels } => {
                let fields = self.record(of.variants[0].1).expect("a struct's fields").1;
                let get = snaps::get_name(&self.decl(of).name, self.st.name(fields[i].0));
                let get = mk::c(self.st, &get, levels);
                let args = args.iter().copied().chain([value]);
                return Ok(mk::apps(self.st, get, args));
            }
        };
        match &p.kind {
            ProductKind::Plain { types, families } => {
                runtime_model::project_at(self.st, types, families, value, i)
            }
            ProductKind::Telescope(types) => {
                runtime_model::telescope_project(self.st, types, p.tail, value, i)
            }
        }
    }

    /// The value made as `p` says of `values`, one for each field.
    fn construct(&mut self, p: &Struct, values: &[Tm]) -> Result<Tm, String> {
        let p = match p {
            Struct::Product(p) => p,
            Struct::Named { of, args, levels } => {
                let ctor = self.decl(of).ctor("mk");
                let ctor = mk::c(self.st, &ctor, levels);
                let args = args.iter().chain(values).copied();
                return Ok(mk::apps(self.st, ctor, args));
            }
        };
        match &p.kind {
            ProductKind::Plain { types, families } => {
                runtime_model::product_value_at(self.st, types, families, values, p.unit)
            }
            ProductKind::Telescope(types) => {
                runtime_model::telescope_value(self.st, types, p.tail, values, p.unit)
            }
        }
    }

    fn shape(&mut self, ctx: Ctx, s: Shape) -> Result<Tm, String> {
        if let ShapeView::Scalar { r#type } | ShapeView::Proof { prop: r#type } =
            self.st.shape_view(s)
        {
            return self.tm(ctx, r#type);
        }
        let info = self.st.info(s.0);
        let ctx = self.seen(ctx, info);
        if let Some(t) = self.memo.part(s.0, ctx, info) {
            return Ok(t);
        }
        let t = match self.st.shape_view(s) {
            ShapeView::Named { name, args } => {
                let head = snaps::type_name(self.st.name(name));
                let args = self.st.tms_items(args);
                let args = self.tms(ctx, &args)?;
                let us = match self.scope.types.snap(self.st.name(name)) {
                    Some(d) => self.snap_levels(ctx, d, &args)?,
                    None => vec![],
                };
                let head = mk::c(self.st, &head, &us);
                mk::apps(self.st, head, args)
            }
            _ => {
                let (name, fields) = self.record(s).expect("a record shape");
                let p = self.product(ctx, At::HERE, s, name, &fields)?;
                match &p.kind {
                    ProductKind::Plain { types, .. } => {
                        runtime_model::product_type(self.st, types, p.tail)
                    }
                    ProductKind::Telescope(types) => {
                        runtime_model::telescope_type(self.st, types, p.tail)
                    }
                }
            }
        };
        self.memo.keep(s.0, ctx, info, t);
        Ok(t)
    }

    fn ty(&mut self, a: &LogicalTy) -> Result<Tm, String> {
        match a {
            LogicalTy::Ty { r#type } => self.tm(Ctx::OUTSIDE, *r#type),
            LogicalTy::Snap { s } => self.shape(Ctx::OUTSIDE, *s),
            LogicalTy::None => Err("a type that is not represented in the kernel logic".into()),
            LogicalTy::Defined { r#type, .. } => self.ty(r#type),
        }
    }

    // -- Terms ------------------------------------------------------------

    fn tms(&mut self, ctx: Ctx, ts: &[Tm]) -> Result<Vec<Tm>, String> {
        ts.iter().map(|t| self.tm(ctx, *t)).collect()
    }

    fn tm(&mut self, ctx: Ctx, t: Tm) -> Result<Tm, String> {
        let info = self.st.info(t.0);
        if !info.has_core() {
            return Ok(t);
        }
        let ctx = self.seen(ctx, info);
        if let Some(r) = self.memo.part(t.0, ctx, info) {
            return Ok(r);
        }
        let r = self.lower(ctx, t)?;
        self.memo.keep(t.0, ctx, info, r);
        Ok(r)
    }

    /// Puts `Nat` for each argument that proofs can't describe, such as a
    /// function's model type, where the declaration of an inductive type
    /// says nothing about it: any type may stand there (`Kernel.fillIdle`).
    fn fill_idle(&mut self, f: Tm, args: &mut [Tm]) {
        let unknown = |st: &Store, a: Tm| matches!(st.tm_view(a), View::Unrepresented { .. });
        if !args.iter().any(|a| unknown(self.st, *a)) {
            return;
        }
        let View::Const { name, .. } = self.st.tm_view(f) else {
            return;
        };
        let all = self.scope.types.inductives;
        let Some(d) = super::idle::params_of(all, self.st.name(name)) else {
            return;
        };
        for (i, a) in args.iter_mut().enumerate() {
            if unknown(self.st, *a) && super::idle::idle_param(all, &mut vec![], d, i) {
                *a = mk::c(self.st, "Nat", &[]);
            }
        }
    }

    fn lower(&mut self, ctx: Ctx, t: Tm) -> Result<Tm, String> {
        let v = match self.st.tm_view(t) {
            View::Var { x } => {
                let (x, names) = (self.st.name(x), self.scope.names);
                let Some(at) = names.iter().rposition(|n| n == x) else {
                    return Err(format!("no logical variable {x} in scope"));
                };
                if let Some(vars) = self.scope.vars {
                    return Ok(vars[at].into());
                }
                let i = (names.len() - 1 - at) as u32 + self.depth(ctx);
                View::Bound { i }
            }
            View::App { f, args } => {
                let mut args = self.st.args_items(args);
                self.fill_idle(f, &mut args);
                let f = self.tm(ctx, f)?;
                for a in &mut args {
                    *a = self.tm(ctx, *a)?;
                }
                return Ok(mk::apps(self.st, f, args));
            }
            View::Lam { domain, body } => {
                let inner = self.under_domain(ctx, domain);
                View::Lam {
                    domain: self.tm(ctx, domain)?,
                    body: self.tm(inner, body)?,
                }
            }
            View::Pi { domain, body } => {
                let inner = self.under_domain(ctx, domain);
                View::Pi {
                    domain: self.tm(ctx, domain)?,
                    body: self.tm(inner, body)?,
                }
            }
            View::LetE { ty, value, body } => {
                let inner = self.under_domain(ctx, ty);
                View::LetE {
                    ty: self.tm(ctx, ty)?,
                    value: self.tm(ctx, value)?,
                    body: self.tm(inner, body)?,
                }
            }
            v @ (View::Bound { .. }
            | View::Local { .. }
            | View::Sort { .. }
            | View::Const { .. }
            | View::Nat { .. }) => v,
            View::Field { t: inner, f } => {
                let (s, k) = self.shape_of(ctx, inner)?;
                let fields = self.fields_of(s, f)?;
                let i = self.position(&fields, f)?;
                let p = self.struct_at(ctx, k, s)?;
                let value = self.tm(ctx, inner)?;
                return self.project(&p, value, i);
            }
            View::SetField { t: inner, f, v } => {
                let (s, k) = self.shape_of(ctx, inner)?;
                let fields = self.fields_of(s, f)?;
                let written = self.position(&fields, f)?;
                let p = self.struct_at(ctx, k, s)?;
                let (v, value) = (self.tm(ctx, v)?, self.tm(ctx, inner)?);
                // the other fields as `View::Field` reads them
                let values = (0..fields.len())
                    .map(|i| match i == written {
                        true => Ok(v),
                        false => self.project(&p, value, i),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                return self.construct(&p, &values);
            }
            View::Record { s, values } => {
                let Some(fields) = self.parts(s) else {
                    return Err("a struct value of a type that is not a struct".into());
                };
                let values = self.st.tms_items(values);
                if values.len() != fields.len() {
                    return Err("a struct value with another number of fields".into());
                }
                let values = self.tms(ctx, &values)?;
                let p = self.struct_at(ctx, At::HERE, s)?;
                return self.construct(&p, &values);
            }
            View::Variant { s, v, values } => {
                let Some(of) = self.variants(s) else {
                    return Err("an enum value of a type that is not an enum".into());
                };
                let payload = (of.variants.iter())
                    .find(|e| e.0 == v)
                    .ok_or_else(|| format!("no variant {}", self.st.name(v)))?
                    .1;
                let values = self.st.tms_items(values);
                if self.record(payload).map(|r| r.1.len()) != Some(values.len()) {
                    return Err(format!(
                        "the variant {} with another number of components",
                        self.st.name(v)
                    ));
                }
                let ctor = self.decl(&of).ctor(self.st.name(v));
                let mut args = self.args_at(ctx, At::HERE, s)?;
                let us = self.snap_levels(ctx, self.decl(&of), &args)?;
                let ctor = mk::c(self.st, &ctor, &us);
                args.extend(self.tms(ctx, &values)?);
                return Ok(mk::apps(self.st, ctor, args));
            }
            View::IsBool { t: inner, value } => {
                let t = self.tm(ctx, inner)?;
                let (eq, bool) = (mk::c(self.st, "Eq", &[1]), mk::c(self.st, "Bool", &[]));
                let value = if value { "Bool.true" } else { "Bool.false" };
                let value = mk::c(self.st, value, &[]);
                return Ok(mk::apps(self.st, eq, [bool, t, value]));
            }
            View::ShapeTy { s } => return self.shape(ctx, s),
            View::Cases { s, t, r, u, arms } => {
                let Some(of) = self.variants(s) else {
                    return Err("a case analysis of a value that is not an enum".into());
                };
                let arms = self.st.tms_items(arms);
                if arms.len() != of.variants.len() {
                    return Err("the arms and the variants differ in number".into());
                }
                let mut args = self.args_at(ctx, At::HERE, s)?;
                args.push(self.tm(ctx, r)?);
                args.extend(self.tms(ctx, &arms)?);
                args.push(self.tm(ctx, t)?);
                let us = self.snap_levels(ctx, self.decl(&of), &args)?;
                let cases = self.decl(&of).cases(self.st, u, &us);
                return Ok(mk::apps(self.st, cases, args));
            }
            View::Model { t: inner, r } => {
                let (source, k) = self.shape_of(ctx, inner)?;
                if self.holds_own_model(source) {
                    return Err(
                        "the structural model of a value that holds one with its own model \
                         or contains itself"
                            .into(),
                    );
                }
                let value = self.tm(ctx, inner)?;
                let r = self.tm(ctx, r)?;
                return self.model(ctx, k, source, value, r);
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
        };
        Ok(self.st.tm(v))
    }
}

/// Why a type cannot be moved out of its record.
const LEFT_OUT: &str = "runtime model: a field's type mentions a field the product leaves out";

/// `t`, found under `by` binders it does not mention, outside them.
fn outside(st: &mut Store, t: Tm, by: u32) -> Result<Tm, String> {
    unshift(st, t, by).ok_or_else(|| LEFT_OUT.to_string())
}

// ---------------------------------------------------------------------------
// Models of snapshots

/// The type of a tuple's models, taken apart.
struct TupleModel {
    /// The components' types, each with its level.
    parts: Vec<(Tm, u32)>,
    /// The marker's type and its value.
    marker: Tm,
    unit: Tm,
}

/// The constructors of an inductive type at its arguments, each with its
/// field types there, and those arguments.
struct CtorsAt {
    levels: Vec<u32>,
    ctors: Vec<(String, Vec<Tm>)>,
    args: Vec<Tm>,
}

impl CtorsAt {
    /// The one constructor of a struct's model.
    fn only(&self) -> Result<(&str, &[Tm]), String> {
        match &self.ctors[..] {
            [(ctor, fields)] => Ok((ctor, fields)),
            _ => Err("the model of a struct at a type with other than one constructor".into()),
        }
    }
}

fn other_fields(ctor: &str) -> String {
    format!("the model {ctor} has a different number of fields")
}

impl Lo<'_> {
    /// Whether `t` is the constant `name` at `levels`.
    fn is_const(&self, t: Tm, name: &str, levels: &[u32]) -> bool {
        match self.st.tm_view(t) {
            View::Const { name: n, levels: l } => {
                self.st.name(n) == name && self.st.items(l) == levels
            }
            _ => false,
        }
    }

    /// The levels and the arguments of `name` applied in `t`.
    fn args_of<const N: usize>(&self, t: Tm, name: &str) -> Option<(Vec<u32>, [Tm; N])> {
        let (head, args) = mk::spine(self.st, t);
        let View::Const { name: of, levels } = self.st.tm_view(head) else {
            return None;
        };
        if self.st.name(of) != name {
            return None;
        }
        Some((self.st.items(levels).to_vec(), args[..].try_into().ok()?))
    }

    /// The constructors of the inductive type that `r` names.
    fn ctors_at(&mut self, r: Tm) -> Result<Rc<CtorsAt>, String> {
        if let Some(c) = self.memo.ctors.get(&r) {
            return Ok(Rc::clone(c));
        }
        let (head, args) = mk::spine(self.st, r);
        let View::Const { name, levels } = self.st.tm_view(head) else {
            return Err("a model whose type is not an inductive type".into());
        };
        let levels = self.st.items(levels).to_vec();
        let name = self.st.name(name);
        let ind = self
            .scope
            .types
            .inductives
            .iter()
            .find(|i| i.name == name)
            .ok_or_else(|| format!("a model at {name}, which is not an inductive type"))?;
        if args.len() != ind.params as usize {
            return Err(format!(
                "a model at {name} with the wrong number of arguments"
            ));
        }
        // A field's type mentions no earlier field, so taking off a field's
        // binder only lowers the indices of the outer variables.
        let unused = mk::c(self.st, "PUnit.unit", &[1]);
        let mut ctors = Vec::with_capacity(ind.ctors.len());
        for k in &ind.ctors {
            let ty = Tm::from(stored::intern(self.st, &k.r#type)?);
            let mut ty = super::levels::instantiate(self.st, ty, &levels)
                .ok_or("a constructor with invalid levels")?;
            for &a in &args {
                let View::Pi { body, .. } = self.st.tm_view(ty) else {
                    return Err(format!("the constructor {} has too few parameters", k.name));
                };
                ty = instantiate(self.st, body, a);
            }
            let mut fields = vec![];
            while let View::Pi { domain, body } = self.st.tm_view(ty) {
                fields.push(domain);
                ty = instantiate(self.st, body, unused);
            }
            ctors.push((k.name.clone(), fields));
        }
        let c = Rc::new(CtorsAt {
            levels,
            ctors,
            args: args.to_vec(),
        });
        self.memo.ctors.insert(r, Rc::clone(&c));
        Ok(c)
    }

    /// The components of `r` where it is the type of a tuple's models, pairs
    /// ending in the tuple's marker (`runtime_model::product_type`), when no
    /// component's type depends on those before it.
    fn tuple_parts(&mut self, r: Tm) -> Option<TupleModel> {
        let mut parts = vec![];
        let mut at = r;
        while let Some((us, [first, family])) = self.args_of(at, "PSigma") {
            let View::Lam { body, .. } = self.st.tm_view(family) else {
                return None;
            };
            parts.push((first, *us.first()?));
            at = unshift(self.st, body, 1)?;
        }
        if parts.is_empty() {
            return None;
        }
        let unit = self.marker_value(at)?;
        Some(TupleModel {
            parts,
            marker: at,
            unit,
        })
    }

    /// The one value of a marker type (`runtime_model::marker`), functions
    /// ending in `PUnit`; `None` for another type.
    fn marker_value(&mut self, t: Tm) -> Option<Tm> {
        if let View::Pi { domain, body } = self.st.tm_view(t) {
            let body = self.marker_value(body)?;
            return Some(mk::lam(self.st, domain, body));
        }
        self.is_const(t, "PUnit", &[1])
            .then(|| mk::c(self.st, "PUnit.unit", &[1]))
    }

    /// The Core term `t`, written at `k`, lowered here.
    fn term_at(&mut self, ctx: Ctx, k: At, t: Tm) -> Result<Tm, String> {
        let written = self.context(ctx, k)?;
        let t = self.tm(written, t)?;
        self.here(k, t, 0)
    }

    /// The kernel type of a snapshot of shape `s`, written at `k`, here.
    fn type_at(&mut self, ctx: Ctx, k: At, s: Shape) -> Result<Tm, String> {
        let written = self.context(ctx, k)?;
        let t = self.shape(written, s)?;
        self.here(k, t, 0)
    }

    /// `E` of a sequence's snapshot type `PSigma (List E) R` (`seqTy`), as a
    /// shape.
    fn seq_elem(&mut self, t: Tm) -> Option<Shape> {
        let (_, [list, _]) = self.args_of(t, "PSigma")?;
        let (_, [e]) = self.args_of(list, "List")?;
        Some(match self.st.tm_view(e) {
            View::ShapeTy { s } => s,
            _ => mk::scalar(self.st, e),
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
        let types = self.scope.types;
        let own = match self.st.shape_view(s) {
            ShapeView::Proof { .. } => false,
            ShapeView::Scalar { r#type } => match self.st.tm_view(r#type) {
                View::ShapeTy { s } => self.holds_own_model(s),
                _ => match self.seq_elem(r#type) {
                    Some(elem) => self.holds_own_model(elem),
                    None => false,
                },
            },
            ShapeView::Record { fields, .. } => self.part_holds_own_model(fields),
            ShapeView::Named { name, .. } => {
                let name = self.st.name(name);
                let modeled = match declared(types.structs, name) {
                    Some(d) if d.own.is_some() => Some(true),
                    // seen by its snapshot, whatever it holds
                    Some(d) => d.model.is_none().then_some(false),
                    None => {
                        let modeled =
                            (types.enums.iter()).any(|d| d.name == name && d.model.is_some());
                        (!modeled).then_some(false)
                    }
                };
                match (modeled, self.named(s)) {
                    (Some(own), _) => own,
                    (None, None) => false,
                    (None, Some(of)) => {
                        self.decl(&of).recursive
                            || (of.variants.iter()).any(|(_, p)| match self.st.shape_view(*p) {
                                ShapeView::Record { fields, .. } => {
                                    self.part_holds_own_model(fields)
                                }
                                _ => false,
                            })
                    }
                }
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

    /// The model of `value`, a snapshot of shape `s` written at `k`, at the
    /// kernel type `r` (`modelOfShape`). A struct or enum value's is the
    /// constructor of `r` for its variant, applied to `r`'s arguments and
    /// the models of its fields; a proof field has no model
    /// (`types.logical.model.structural`).
    fn model(&mut self, ctx: Ctx, k: At, s: Shape, value: Tm, r: Tm) -> Result<Tm, String> {
        let s = self.spelled(s);
        let ty = self.type_at(ctx, k, s)?;
        // a value kept as a snapshot, such as a logical field, is its own model
        if r == ty {
            return Ok(value);
        }
        match self.st.shape_view(s) {
            // An integer snapshot is its value with a proof of its fit, and
            // its model is the value; a value of a type variable `a` at `a`'s
            // model type is `a::model_of` of it; any other scalar is its own
            // model.
            ShapeView::Scalar { r#type } => {
                if let View::Var { x } = self.st.tm_view(r#type) {
                    let name = self.st.name(x);
                    let reader = model_fn_name(name);
                    let (entry, local) = self.scope.names.split_at(self.scope.readers);
                    if entry.contains(&reader)
                        || (!self.scope.opened.is_empty()
                            && local.contains(&reader)
                            && self.scope.opened.iter().any(|a| {
                                name.strip_prefix(a.as_str())
                                    .is_some_and(|s| s.is_empty() || s.starts_with("::"))
                            }))
                    {
                        let reader = mk::var(self.st, &reader);
                        let f = self.term_at(ctx, k, reader)?;
                        return Ok(mk::app(self.st, f, value));
                    }
                }
                self.scalar_model(ctx, k, r#type, ty, value, r)
            }
            ShapeView::Proof { .. } => Ok(value),
            ShapeView::Record { .. } | ShapeView::Named { .. } => {
                if let Some(of) = self.variants(s) {
                    return self.enum_model(ctx, k, s, &of, ty, value, r);
                }
                let fields = self.parts(s).ok_or("a value that is not a struct")?;
                let p = self.struct_at(ctx, k, s)?;
                // a tuple of models (`Kernel::model_of_ty`): the product of
                // its components' models
                if let Some(tuple) = self.tuple_parts(r) {
                    let types: Vec<Tm> = tuple.parts.iter().map(|r| r.0).collect();
                    let parts = self.field_models(ctx, k, &p, &fields, value, &types)?;
                    // each component's type under the binders of those before it
                    let types: Vec<_> = (tuple.parts.into_iter().enumerate())
                        .map(|(i, (t, u))| (shift(self.st, t, i as u32), u))
                        .collect();
                    return runtime_model::telescope_value(
                        self.st,
                        &types,
                        tuple.marker,
                        &parts,
                        tuple.unit,
                    );
                }
                let ctors = self.ctors_at(r)?;
                let (ctor, rs) = ctors.only()?;
                let mut parts = ctors.args.clone();
                parts.extend(self.field_models(ctx, k, &p, &fields, value, rs)?);
                let ctor = mk::c(self.st, ctor, &ctors.levels);
                Ok(mk::apps(self.st, ctor, parts))
            }
        }
    }

    /// The model at `r` of `value`, of the enum shape `s` written at `k`,
    /// whose kernel type is `ty`: a case for each variant, which gives `r`'s
    /// constructor for it at the models of the payload's components.
    #[allow(clippy::too_many_arguments)]
    fn enum_model(
        &mut self,
        ctx: Ctx,
        k: At,
        s: Shape,
        of: &Named,
        ty: Tm,
        value: Tm,
        r: Tm,
    ) -> Result<Tm, String> {
        let ctors = self.ctors_at(r)?;
        if ctors.ctors.len() != of.variants.len() {
            return Err("the model of an enum at a type with other constructors".into());
        }
        let to = shift(self.st, r, 1);
        let family = mk::lam(self.st, ty, to);
        let mut args = self.args_at(ctx, k, s)?;
        args.push(family);
        for ((ctor, rs), (_, payload)) in ctors.ctors.iter().zip(of.variants.iter()) {
            let fields = self.record(*payload).expect("a variant's fields").1;
            if rs.len() != fields.len() {
                return Err(other_fields(ctor));
            }
            // `fun c0 .. cn => ctor args (model c0) .. (model cn)`; no
            // component's type names one before it
            let n = fields.len() as u32;
            let (inner, at) = (self.under_fields(ctx, n), k.under_more(n));
            let mut parts: Vec<Tm> = ctors.args.iter().map(|a| shift(self.st, *a, n)).collect();
            for (j, (f, r)) in fields.iter().zip(rs).enumerate() {
                let part = mk::bound(self.st, n - 1 - j as u32);
                let r = shift(self.st, *r, n);
                parts.push(self.model(inner, at.after(j), f.1, part, r)?);
            }
            let ctor = mk::c(self.st, ctor, &ctors.levels);
            let mut arm = mk::apps(self.st, ctor, parts);
            for (j, f) in fields.iter().enumerate().rev() {
                let domain = self.field_type(ctx, k, j as u32, f.1)?;
                let domain = shift(self.st, domain, j as u32);
                arm = mk::lam(self.st, domain, arm);
            }
            args.push(arm);
        }
        args.push(value);
        let us = self.snap_levels(ctx, self.decl(of), &args)?;
        let level = self.field_level(r, ctx)?;
        let cases = self.decl(of).cases(self.st, level, &us);
        Ok(mk::apps(self.st, cases, args))
    }

    /// The models at `rs` of the fields of `value`, made as `p` says and
    /// written at `k`, its proof fields left out.
    fn field_models(
        &mut self,
        ctx: Ctx,
        k: At,
        p: &Struct,
        fields: &[(Sym, Shape)],
        value: Tm,
        rs: &[Tm],
    ) -> Result<Vec<Tm>, String> {
        let runtime: Vec<usize> = (0..fields.len())
            .filter(|&i| !self.is_proof(fields[i].1))
            .collect();
        if rs.len() != runtime.len() {
            return Err("a model with a different number of fields".into());
        }
        let mut parts = Vec::with_capacity(rs.len());
        for (i, &r) in runtime.into_iter().zip(rs) {
            let s = fields[i].1;
            let at = if super::terms::shape_bound_below(self.st, s, i as u32, 0) {
                let before = (0..i)
                    .map(|j| self.project(p, value, j))
                    .collect::<Result<Vec<_>, _>>()?;
                self.filled(k, &before)
            } else {
                k.after(i)
            };
            let field = self.project(p, value, i)?;
            parts.push(self.model(ctx, at, s, field, r)?);
        }
        Ok(parts)
    }

    /// The place of the field after `values`, the fields before it of a
    /// record written at `k`, which its shape names. A binder outside the
    /// record that has no value here is one its shape does not mention.
    fn filled(&mut self, k: At, values: &[Tm]) -> At {
        let mut fill = match k.fill {
            Some(f) => {
                let outer = Rc::clone(&self.memo.fills[f.at as usize]);
                outer.iter().map(|&v| shift(self.st, v, f.out)).collect()
            }
            None => vec![],
        };
        let unnamed = mk::c(self.st, "PUnit.unit", &[1]);
        fill.resize(k.under as usize, unnamed);
        fill.extend_from_slice(values);
        self.memo.fills.push(Rc::new(fill));
        At {
            fill: Some(Fill {
                at: self.memo.fills.len() as u32 - 1,
                out: 0,
            }),
            ..k.after(values.len())
        }
    }

    /// The model at `r` of `value`, a scalar of the Core type `written` and
    /// the kernel type `ty`.
    fn scalar_model(
        &mut self,
        ctx: Ctx,
        k: At,
        written: Tm,
        ty: Tm,
        value: Tm,
        r: Tm,
    ) -> Result<Tm, String> {
        let Some((us, [carrier, fits])) = self.args_of(ty, "PSigma") else {
            return Ok(value);
        };
        if us.last() != Some(&0) {
            return Ok(value);
        }
        let fst = mk::c(self.st, "PSigma.fst", &us);
        let list = mk::apps(self.st, fst, [carrier, fits, value]);
        if carrier == r {
            return Ok(list);
        }
        // an array's or a slice's list of its elements' models
        // (`types.logical.model.structural`): each element mapped to its
        // model by the list's recursor
        let (Some(elem), Some((from, [e])), Some((to, [m]))) = (
            self.seq_elem(written),
            self.args_of(carrier, "List"),
            self.args_of(r, "List"),
        ) else {
            return Ok(value);
        };
        let inner = self.under_fields(ctx, 3);
        let (near, item, m3) = (
            mk::bound(self.st, 0),
            mk::bound(self.st, 2),
            shift(self.st, m, 3),
        );
        let mapped = self.model(inner, k.under_more(3), elem, item, m3)?;
        let st = &mut *self.st;
        let list_of = |st: &mut Store, us: &[u32], t: Tm, by: u32| {
            let (list, t) = (mk::c(st, "List", us), shift(st, t, by));
            mk::app(st, list, t)
        };
        let motive = {
            let (from, to) = (list_of(st, &from, e, 0), list_of(st, &to, m, 1));
            mk::lam(st, from, to)
        };
        let nil = mk::c(st, "List.Nil", &to);
        let nil = mk::app(st, nil, m);
        let cons = mk::c(st, "List.Cons", &to);
        let mut step = mk::apps(st, cons, [m3, mapped, near]);
        let (rest, done) = (list_of(st, &from, e, 1), list_of(st, &to, m, 2));
        for domain in [done, rest, e] {
            step = mk::lam(st, domain, step);
        }
        let rec = mk::c(st, "List.rec", &[from, to].concat());
        Ok(mk::apps(st, rec, [e, motive, nil, step, list]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13::terms::{corpus_terms_for_tests, intern};

    fn alone(st: &mut Store, names: &[String], t: Tm) -> Result<Id, String> {
        let program = Program::default();
        let scope = Scope {
            types: program.types(),
            l: &[],
            names,
            vars: None,
            readers: names.len(),
            opened: &[],
        };
        lower_id(st, &scope, &mut Memo::default(), t)
    }

    /// A variable is the innermost binder of its name, as many binders out
    /// as the part is deep.
    #[test]
    fn stored_lowering_preserves_shadowing_and_binder_depth() {
        let st = &mut Store::new();
        let names = ["x".to_owned(), "y".to_owned(), "x".to_owned()];
        let term = |st: &mut Store, x: [Tm; 3], y: [Tm; 3]| {
            let local = mk::bound(st, 0);
            let app = mk::apps(st, x[2], [y[2], local]);
            let lam = mk::lam(st, y[1], app);
            let pi = mk::pi(st, x[0], lam);
            mk::let_e(st, y[0], x[0], pi)
        };
        // the parts of the `let`'s body are one binder further in
        let (x, y) = (mk::var(st, "x"), mk::var(st, "y"));
        let named = term(st, [x; 3], [y; 3]);
        let lowered = {
            let i = |st: &mut Store, i| mk::bound(st, i);
            let (x0, y0) = (i(st, 0), i(st, 1));
            let local = i(st, 0);
            let (x3, y3) = (i(st, 3), i(st, 4));
            let app = mk::apps(st, x3, [y3, local]);
            let y2 = i(st, 3);
            let lam = mk::lam(st, y2, app);
            let x1 = i(st, 1);
            let pi = mk::pi(st, x1, lam);
            mk::let_e(st, y0, x0, pi)
        };
        assert_eq!(alone(st, &names, named), Ok(lowered.0));
        assert!(alone(st, &[], named).is_err());
    }

    /// A struct of two fields of the struct before it, `levels` deep: its
    /// snapshot type has that many levels and a tree of it `2^levels`
    /// leaves.
    fn nested(st: &mut Store, levels: usize, proofs: bool) -> Shape {
        let nat = mk::c(st, "Nat", &[]);
        let mut s = mk::scalar(st, nat);
        for i in 0..levels {
            let mut fields = vec![("a".to_owned(), s), ("b".to_owned(), s)];
            if proofs {
                // a proof about the first field, under both
                let (eq, a) = (mk::c(st, "Eq", &[1]), mk::bound(st, 1));
                let of = super::super::terms::shift_shape(st, s, 2);
                let ty = mk::shape_ty(st, of);
                let prop = mk::apps(st, eq, [ty, a, a]);
                let prop = st.shape(ShapeView::Proof { prop });
                fields.push(("h".to_owned(), prop));
            }
            s = mk::record_shape(st, &format!("S{i}"), &fields);
        }
        s
    }

    /// Lowering a nested snapshot type, and a field at the bottom of a value
    /// of it, makes terms that grow with the nesting, not with the tree.
    #[test]
    fn nested_snapshots_lower_to_shared_terms() {
        for proofs in [false, true] {
            let made = |levels: usize| {
                let st = &mut Store::new();
                let s = nested(st, levels, proofs);
                let mut value = mk::var(st, "v");
                for _ in 0..levels {
                    value = mk::field(st, value, "b");
                }
                let l = [("v".to_owned(), LogicalTy::Snap { s })];
                let names = ["v".to_owned()];
                let program = Program::default();
                let scope = Scope {
                    types: program.types(),
                    l: &l,
                    names: &names,
                    vars: None,
                    readers: names.len(),
                    opened: &[],
                };
                let before = st.len();
                let memo = &mut Memo::default();
                lower_ty_id(st, &scope, memo, &l[0].1).unwrap();
                lower_id(st, &scope, memo, value).unwrap();
                st.len() - before
            };
            let (small, large) = (made(10), made(40));
            assert!(large < 40 * small, "10 levels {small}, 40 levels {large}");
        }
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
            proverb_store::terms::View::Lam { body, .. } => match st.view(body) {
                proverb_store::terms::View::App { args, .. } => *st.args(args).last().unwrap(),
                _ => panic!("a projection"),
            },
            _ => panic!("a function"),
        };
        // the first field of the binder, and the first of what is left of it
        assert_eq!(head(st, a), value.0);
        assert_ne!(head(st, b), value.0);
    }

    /// What is kept from the terms lowered before never changes a term's
    /// lowering, or why it has none.
    #[test]
    fn a_kept_memo_changes_no_lowering() {
        let st = &mut Store::new();
        let terms: Vec<Tm> = corpus_terms_for_tests()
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
            let program = Program::default();
            let scope = Scope {
                types: program.types(),
                l: &[],
                names: &names,
                vars: None,
                readers: names.len(),
                opened: &[],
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

    /// The same as a scope grows and is cut back, with one memo from each
    /// name that changes what a term may mean.
    #[test]
    fn a_memo_kept_as_a_scope_grows_changes_no_lowering() {
        let st = &mut Store::new();
        let terms: Vec<Tm> = corpus_terms_for_tests()
            .iter()
            .map(|t| intern(st, t).unwrap())
            .collect();
        let terms: Vec<Tm> = (terms.into_iter())
            .filter(|t| st.info(t.0).has_var())
            .collect();
        let used = std::cell::RefCell::new(std::collections::BTreeSet::new());
        for t in &terms {
            t.any_var(st, &|x| {
                used.borrow_mut().insert(x.to_string());
                false
            });
        }
        // every name, and some of them hidden by a second one
        let mut names: Vec<String> = used.into_inner().into_iter().collect();
        let hidden: Vec<String> = names.iter().step_by(7).cloned().collect();
        names.extend(hidden);
        let nat = st.constant("Nat", &[]);
        let vars: Vec<Id> = (0..names.len() as u32)
            .map(|level| {
                st.mk(proverb_store::terms::View::Local {
                    level,
                    r#type: nat,
                    value: None,
                })
            })
            .collect();
        let program = Program::default();
        let mut memos: Vec<(usize, Memo)> = vec![(0, Memo::default())];
        let (mut length, mut again) = (0, 0);
        for (i, &t) in terms.iter().enumerate() {
            // up to the full scope and back, in uneven steps
            let to = (i * 37) % (2 * names.len());
            let to = to.min(2 * names.len() - to);
            while memos.last().is_some_and(|(from, _)| *from > to) {
                memos.pop();
            }
            memos.last_mut().unwrap().1.cut(to.min(length));
            for at in length.min(to)..to {
                if changes_meaning(names[..at].contains(&names[at]), &names[at]) {
                    let memo = memos[0].1.beside();
                    memos.push((at + 1, memo));
                }
            }
            length = to;
            let (_, memo) = memos.last_mut().unwrap();
            memo.at_length(length);
            let scope = Scope {
                types: program.types(),
                l: &[],
                names: &names[..length],
                vars: Some(&vars[..length]),
                readers: names[..length].len(),
                opened: &[],
            };
            for t in [t, terms[i / 2]] {
                let known = memo.parts.contains_key(&(t.0, Ctx::OUTSIDE));
                let kept = lower_id(st, &scope, memo, t);
                assert_eq!(kept, lower_id(st, &scope, &mut Memo::default(), t), "{t:?}");
                again += usize::from(known && kept.is_ok());
            }
        }
        assert!(again > 20, "only {again} were found again");
    }

    /// A closed type is lowered once for every scope that names it, to the
    /// term it has alone.
    #[test]
    fn a_closed_type_is_lowered_once() {
        let st = &mut Store::new();
        let nat = mk::c(st, "Nat", &[]);
        let nat_shape = mk::scalar(st, nat);
        let shape = mk::record_shape(st, "E", &[("0".into(), nat_shape), ("1".into(), nat_shape)]);
        let snapshot = LogicalTy::Snap { s: shape };
        let program = Program::default();
        let first = Memo::default();
        let mut kept = vec![];
        for names in [&["x"][..], &["x", "y"], &["y", "x", "z"]] {
            let names: Vec<String> = names.iter().map(|x| x.to_string()).collect();
            let l: Vec<_> = (names.iter())
                .map(|x| (x.clone(), snapshot.clone()))
                .collect();
            let scope = &Scope {
                types: program.types(),
                l: &l,
                names: &names,
                vars: None,
                readers: names.len(),
                opened: &[],
            };
            let memo = &mut first.beside();
            let ty = lower_ty_id(st, scope, memo, &snapshot).unwrap();
            let alone = lower_ty_id(st, scope, &mut Memo::default(), &snapshot).unwrap();
            assert_eq!(ty, alone);
            kept.push(first.closed.borrow().parts.len());
        }
        assert!(
            kept[0] > 0 && kept.iter().all(|n| *n == kept[0]),
            "{kept:?}"
        );
    }
}
