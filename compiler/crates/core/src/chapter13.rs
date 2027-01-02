//! The core of chapter 13, as the Lean model states it (`CoreSpec.Syntax`,
//! `CoreSpec.Kernel`), and its JSON form (`CoreSpec.Export`).
//!
//! From stage B of `issues/core-conformance-stages.md` on, the compiler's
//! core is compared with the model's chapter 13 checker on programs in this
//! form. These types read and write it, and [`check`] checks a program as the
//! model's executable checker does.
//!
//! The form is the one serde derives for these declarations: a struct is an
//! object of its fields, a variant with fields is an object whose one key is
//! the variant's name, a variant without fields is its name, a pair is an
//! array of two. Names are the model's, in camel case.
//!
//! Logical terms (`Tm`) are kernel terms with variables written by name and
//! three struct forms (`t.f`, `t{f := v}`, a struct value); the checker binds
//! the variables of `L` where a term is checked. Closed kernel terms, as in
//! definitions, are [`crate::proof_kernel::Term`].
//!
//! A statement holds the rest of its block, so the depth of the JSON grows
//! with the length of a body; serde_json's default nesting limit of 128
//! bounds what can be read today.

mod block;
pub(crate) mod bodies;
pub use crate::intern::Name;
use crate::layered::LayeredVec;
use crate::proof_kernel::Definition;
pub use bodies::{Bodies, BodyRow, Reading, SharedBody, Uses};
pub use proverb_layered::List;
mod signatures;
use serde::{Deserialize, Serialize};
pub use signatures::Signatures;
use std::sync::Arc;

/// A term of the logic (`Kernel.KTm`): the id of its node in the store
/// the program's terms are in ([`terms`]). It reads and writes as its tree
/// ([`TmTree`]) within [`terms::with_store`].
pub type Tm = terms::TmId;

/// A snapshot shape (`Kernel.Shape`): the id of its node in the store.
pub type Shape = terms::ShapeId;

/// A term of the logic as a tree: the form terms take in JSON, for the
/// Lean model and the corpus, and the form [`terms::intern`] reads. A copy
/// of a tree shares its parts, and [`TmTree::map`] keeps those it leaves as
/// they are.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum TmTree {
    Var {
        x: String,
    },
    Bound {
        i: u32,
    },
    Sort {
        u: crate::proof_kernel::Level,
    },
    Const {
        name: String,
        levels: Vec<crate::proof_kernel::Level>,
    },
    App {
        f: Arc<TmTree>,
        a: Arc<TmTree>,
    },
    Lam {
        domain: Arc<TmTree>,
        body: Arc<TmTree>,
    },
    Pi {
        domain: Arc<TmTree>,
        body: Arc<TmTree>,
    },
    LetE {
        ty: Arc<TmTree>,
        value: Arc<TmTree>,
        body: Arc<TmTree>,
    },
    /// A numeral, as a string of digits.
    Nat {
        n: String,
    },
    /// `t.f`
    Field {
        t: Arc<TmTree>,
        f: String,
    },
    /// `t{f := v}`
    SetField {
        t: Arc<TmTree>,
        f: String,
        v: Arc<TmTree>,
    },
    /// A struct value, its fields in declaration order.
    Record {
        s: Arc<ShapeTree>,
        values: Vec<TmTree>,
    },
    /// An enum value: the variant and its payload, in order.
    Variant {
        s: Arc<ShapeTree>,
        v: String,
        values: Vec<TmTree>,
    },
    /// `@(t === V)` for a `bool`.
    IsBool {
        t: Arc<TmTree>,
        value: bool,
    },
    /// A snapshot type, as a type of the kernel.
    ShapeTy {
        s: Arc<ShapeTree>,
    },
    /// `cases t : R`, case analysis of `t`, a value of the enum shape `s`,
    /// into `r`, a function of the shape's snapshots to types in `Sort u`:
    /// each arm, in variant order, a function of its variant's payload to
    /// `r` at the snapshot made of it; the analysis is of type `r t`.
    Cases {
        s: Arc<ShapeTree>,
        t: Arc<TmTree>,
        r: Arc<TmTree>,
        #[serde(default = "terms::sort_one", skip_serializing_if = "terms::omit_one")]
        u: crate::proof_kernel::Level,
        arms: Vec<TmTree>,
    },
    /// `model t : r`, the model of `t`, a snapshot of a struct or enum
    /// value, as a value of `r`, an inductive type whose constructors
    /// correspond to the variants in order (one for a struct), each taking
    /// the models of the variant's fields: an integer's value, any other
    /// scalar itself, a struct or enum field's model at the constructor's
    /// field type.
    Model {
        t: Arc<TmTree>,
        r: Arc<TmTree>,
    },
    /// A term of a type that is not represented.
    Unrepresented {
        what: String,
    },
    /// A proof left for the checker to find (`elab.hole`): elaboration
    /// writes the term found in its place, so a checked program has none.
    Hole {
        id: u32,
    },
    /// The content of local `x` where the term stands (`logic.capture`):
    /// elaboration writes that content in its place, so a checked program
    /// has none.
    Now {
        id: u32,
        x: String,
    },
}

/// The snapshot type of a runtime type (`Kernel.Shape`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum ShapeTree {
    Scalar {
        r#type: Arc<TmTree>,
    },
    /// A proof field's snapshot: the proof of the proposition, in `Prop`.
    Proof {
        prop: Arc<TmTree>,
    },
    /// A tuple's or a variant's payload: its components' snapshots.
    Record {
        name: String,
        fields: Vec<(String, ShapeTree)>,
    },
    /// The snapshot type of the struct, enum or union `name`, which has a
    /// declaration of its own ([`SnapDecl`]), at the arguments for its
    /// parameters (`core.check.snapshot.inductive`).
    Named {
        name: String,
        args: Vec<TmTree>,
    },
}

/// A logical type (`Kernel.KTy`): a kernel type, the snapshot type of a
/// runtime type, or a permission type.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum LogicalTy {
    Ty {
        r#type: Tm,
    },
    Snap {
        s: Shape,
    },
    None,
    /// A defined variable's type and value, `v : A := t` (`core.ctx`).
    /// Shared: the checker's state holds one for each primitive result
    /// and is copied at each step.
    Defined {
        r#type: std::sync::Arc<LogicalTy>,
        value: Tm,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Mode {
    Val,
    Shr,
    Mut,
}

/// A const argument (`core.syntax.const`), which is also what the length of
/// an array type is: a number, or a const parameter by its name. Every const
/// parameter is a `usize`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum Len {
    Lit { n: u64 },
    Param { name: Name },
}

impl Len {
    /// The argument with const parameters replaced (`Len.subst`).
    pub fn subst(&self, types: &[(Name, Ty)]) -> Len {
        match self {
            Len::Param { name } => match types.iter().find(|(a, _)| a == name) {
                Some((_, Ty::Const { arg })) => arg.clone(),
                _ => self.clone(),
            },
            Len::Lit { .. } => self.clone(),
        }
    }

    /// The const parameter it is.
    pub fn param(&self) -> Option<&str> {
        match self {
            Len::Param { name } => Some(name),
            Len::Lit { .. } => None,
        }
    }
}

/// `T` of `core.syntax.types`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum Ty {
    Int {
        width: u32,
        signed: bool,
        /// `usize`/`isize`: a type of its own, not the fixed-width
        /// integer of the same width (`core.syntax.types`).
        #[serde(default)]
        size: bool,
    },
    Bool,
    Char,
    Float {
        width: u32,
    },
    Ptr {
        target: Box<Ty>,
    },
    /// The address of a value of type `target` that is in the compiled
    /// program, which may be `str` or a slice. Its snapshot is the value's
    /// (`types.static`).
    Static {
        target: Box<Ty>,
    },
    Array {
        elem: Box<Ty>,
        len: Len,
    },
    Slice {
        elem: Box<Ty>,
    },
    Str,
    /// A tuple. A dependent one (RFC 0081) names earlier elements in a
    /// later one's type as bound variables: inside element `i`, `bound k`
    /// is element `i - 1 - k`. `proofs` are the positions of the elements
    /// whose types are propositions, ascending, which elaboration knows
    /// from the source, as a struct's `proofs` (`types.tuple.dependent`).
    Tuple {
        elems: List<Ty>,
        #[serde(default, skip_serializing_if = "terms::omit_empty")]
        proofs: List<usize>,
    },
    /// A struct, enum or union at type arguments and indices, with the
    /// evidence of the declaration's bounds there (`core.check.evidence`).
    Named {
        name: Name,
        args: List<Ty>,
        indices: List<Tm>,
        #[serde(default, skip_serializing_if = "Evidence::omit")]
        evidence: Evidence,
    },
    FnPtr {
        modes: List<Mode>,
        params: List<Ty>,
        ret: Box<Ty>,
    },
    ExternFn {
        modes: List<Mode>,
        params: List<Ty>,
        ret: Box<Ty>,
    },
    /// `I::N<T, U..; u..; t..>`, receiver first, with the receiver's
    /// evidence for the trait, `<X as I>::N[e]`, by which it normalizes
    /// (`core.ty.assoc`, `core.check.evidence`).
    Assoc {
        r#trait: Name,
        name: Name,
        args: List<Ty>,
        indices: List<Tm>,
        #[serde(default, skip_serializing_if = "Evidence::omit")]
        evidence: Evidence,
    },
    Never,
    Param {
        name: Name,
    },
    /// A const argument among the arguments of a declaration
    /// (`core.syntax.const`). It is the type of nothing: it stands only
    /// where the declaration has a const parameter.
    Const {
        arg: Len,
    },
    /// A type of the logic, `ty`, in a field or parameter position or among
    /// the arguments of a type, with its form as the source has it.
    Logical {
        ty: LogicalTy,
        #[serde(default, skip_serializing_if = "Form::omit")]
        form: Form,
    },
    /// `Any<|I.., ..; A1, ..| T>`, a trait value type (`core.any.type`).
    /// One type binder per entry of `binders`: its bounds, each a trait and
    /// its arguments after the receiver, in trait declaration order, and
    /// whether it is `?Discard`. One logical binder per entry of
    /// `logicals`. Binders have no names: `body` writes type binder `i` of
    /// the trait value type `d` levels out as the parameter
    /// [`any_binder`]`(d, i)`, and logical binder `j` as the variable
    /// [`any_logical`]`(d, j)`.
    Any {
        binders: List<AnyBinder>,
        logicals: List<LogicalTy>,
        body: Box<Ty>,
    },
}

/// A type binder of a trait value type: its bounds and its marks.
pub type AnyBinder = (List<AnyBound>, BinderMarks);

/// The classes a type binder of a trait value type does not ask for.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct BinderMarks {
    /// `?Discard`.
    pub maybe_linear: bool,
    /// `?Send`.
    pub maybe_local: bool,
}

/// Written as whether it is `?Discard` alone, unless it is `?Send` too, so
/// programs that do not use that mark keep their form.
#[derive(Serialize, Deserialize)]
#[serde(untagged)]
enum BinderMarksForm {
    Linear(bool),
    #[serde(rename_all = "camelCase")]
    Both {
        maybe_linear: bool,
        maybe_local: bool,
    },
}

impl Serialize for BinderMarks {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let BinderMarks {
            maybe_linear,
            maybe_local,
        } = *self;
        match (terms::as_ids(), maybe_local) {
            (true, _) => (maybe_linear, maybe_local).serialize(s),
            (false, false) => BinderMarksForm::Linear(maybe_linear).serialize(s),
            (false, true) => BinderMarksForm::Both {
                maybe_linear,
                maybe_local,
            }
            .serialize(s),
        }
    }
}

impl<'de> Deserialize<'de> for BinderMarks {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let (maybe_linear, maybe_local) = if terms::as_ids() {
            Deserialize::deserialize(d)?
        } else {
            match BinderMarksForm::deserialize(d)? {
                BinderMarksForm::Linear(maybe_linear) => (maybe_linear, false),
                BinderMarksForm::Both {
                    maybe_linear,
                    maybe_local,
                } => (maybe_linear, maybe_local),
            }
        };
        Ok(BinderMarks {
            maybe_linear,
            maybe_local,
        })
    }
}

/// Which type of the logic an argument of a type is (`core.type.logical`), as
/// far as what it is to proofs doesn't say: the models of two run-time types
/// can be one type to proofs. Proofs see nothing of it.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Form {
    /// What it is to proofs tells all.
    #[default]
    Plain,
    /// `Snap<T>`.
    Snap { ty: Box<Ty> },
    /// `ModelOf<T>`.
    Model { ty: Box<Ty> },
    /// A type `T` that stands there itself, as in `List<T>`.
    #[serde(rename = "self")]
    Itself { ty: Box<Ty> },
    /// The forms of its arguments that are types, in order: those of
    /// `List<ModelOf<T>>` are one, `ModelOf<T>`.
    Parts { forms: Vec<Form> },
}

impl Form {
    /// Whether `Plain` may be left out when written ([`Evidence::omit`]).
    pub fn omit(&self) -> bool {
        *self == Form::Plain && !terms::as_ids()
    }

    /// The form with `f` applied to each type in it.
    pub fn map(&self, f: &mut dyn FnMut(&Ty) -> Ty) -> Form {
        let mut form = self.clone();
        form.each_mut(&mut |t| *t = f(t));
        form
    }

    pub fn each_mut(&mut self, f: &mut dyn FnMut(&mut Ty)) {
        match self {
            Form::Plain => {}
            Form::Snap { ty } | Form::Model { ty } | Form::Itself { ty } => f(ty),
            Form::Parts { forms } => forms.iter_mut().for_each(|g| g.each_mut(f)),
        }
    }

    /// Calls `f` with each type in it.
    pub fn each<'t>(&'t self, f: &mut dyn FnMut(&'t Ty)) {
        match self {
            Form::Plain => {}
            Form::Snap { ty } | Form::Model { ty } | Form::Itself { ty } => f(ty),
            Form::Parts { forms } => forms.iter().for_each(|g| g.each(f)),
        }
    }

    /// Whether `p` holds of some type in it.
    pub fn any(&self, p: &mut dyn FnMut(&Ty) -> bool) -> bool {
        match self {
            Form::Plain => false,
            Form::Snap { ty } | Form::Model { ty } | Form::Itself { ty } => p(ty),
            Form::Parts { forms } => forms.iter().any(|g| g.any(p)),
        }
    }
}

impl Ty {
    /// The type of the logic `ty`, which says all of itself.
    pub fn logical(ty: LogicalTy) -> Ty {
        let form = Form::Plain;
        Ty::Logical { ty, form }
    }
}

/// A trait, its arguments after Self, and associated types in declaration
/// order. Keep the two-element JSON form for bounds without equalities.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct AnyBound(
    pub Name,
    pub List<Ty>,
    #[serde(default, skip_serializing_if = "terms::omit_empty")] pub List<(Name, Ty)>,
);

impl AnyBound {
    pub fn types(&self) -> impl Iterator<Item = &Ty> {
        self.1.iter().chain(self.2.iter().map(|(_, t)| t))
    }

    pub fn map(&self, mut f: impl FnMut(&Ty) -> Ty) -> Self {
        Self(
            self.0,
            self.1.iter().map(&mut f).collect(),
            self.2.iter().map(|(n, t)| (*n, f(t))).collect(),
        )
    }

    pub fn bound(self) -> Bound {
        Bound {
            r#trait: self.0,
            args: self.1,
            indices: List::new(),
            bindings: self.2,
        }
    }
}

/// The evidence a type carries (`core.check.evidence`, RFC 0089). It takes
/// no part in type equality: evidence is canonical, so equal types carry
/// equal evidence, and two types that differ only in it are one type. Only
/// [`exactly`] tells them apart.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Evidence(pub List<Ev>);

impl Evidence {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Whether no evidence may be left out when written: only in the tree
    /// form, as [`terms::omit_empty`]; the stored form writes every field.
    pub fn omit(&self) -> bool {
        terms::omit_empty(&self.0)
    }
}

impl PartialEq for Evidence {
    fn eq(&self, other: &Self) -> bool {
        !EXACT.get() || self.0 == other.0
    }
}

impl Eq for Evidence {}

impl std::hash::Hash for Evidence {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

thread_local! {
    /// Set inside [`exactly`].
    static EXACT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Runs a comparison that also compares the evidence types carry, on this
/// thread. What was found for a type or a declaration is only good for
/// another one if this finds the two equal: the evidence is a claim of the
/// program's, and what a type is by it depends on it.
pub fn exactly<R>(compare: impl FnOnce() -> R) -> R {
    struct Before(bool);
    impl Drop for Before {
        fn drop(&mut self) {
            EXACT.set(self.0);
        }
    }
    let _before = Before(EXACT.replace(true));
    compare()
}

/// Whether this runs inside [`exactly`].
fn exact() -> bool {
    EXACT.get()
}

/// The name by which a trait value type's body writes its type binder `i`,
/// `d` trait value types out (`core.any.type`). No source name has this
/// form.
pub fn any_binder(d: usize, i: usize) -> String {
    format!("%any{d}.{i}")
}

/// The name of a trait value type's logical binder `j`, `d` trait value
/// types out.
pub fn any_logical(d: usize, j: usize) -> String {
    format!("%anyl{d}.{j}")
}

/// The level and index a type binder's name writes; none for any other
/// name.
pub(crate) fn any_binder_parts(x: &str) -> Option<(usize, usize)> {
    if x.starts_with("%anyl") {
        return None;
    }
    let (d, i) = x.strip_prefix("%any")?.split_once('.')?;
    // the model reads naturals: digits only
    let nat = |t: &str| {
        (!t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()))
            .then(|| t.parse().ok())
            .flatten()
    };
    Some((nat(d)?, nat(i)?))
}

/// How many trait value types out the type binder a name writes is bound;
/// none for any other name.
pub fn any_binder_depth(x: &str) -> Option<usize> {
    any_binder_parts(x).map(|(d, _)| d)
}

/// The name as seen from one trait value type further in.
pub fn any_binder_in(x: &str) -> String {
    match any_binder_parts(x) {
        Some((d, i)) => any_binder(d + 1, i),
        None => x.to_string(),
    }
}

/// The name as seen from one trait value type further out; none for a
/// binder of the innermost level.
pub fn any_binder_out(x: &str) -> Option<String> {
    match any_binder_parts(x) {
        Some((0, _)) => None,
        Some((d, i)) => Some(any_binder(d - 1, i)),
        None => Some(x.to_string()),
    }
}

/// A constant: an integer carries its value and its resolved type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum Const {
    Int {
        value: Integer,
        width: u32,
        signed: bool,
        /// A constant of `usize`/`isize`.
        #[serde(default, skip_serializing_if = "terms::omit_false")]
        size: bool,
    },
    Bool {
        value: bool,
    },
    Char {
        scalar: u32,
    },
    Unit,
    /// A string literal, as UTF-8 text: of the unsized type `str`, so only
    /// the initializer of a static, never an operand (`core.check.static`).
    Str {
        value: String,
    },
}

impl Const {
    /// The number whose bits are those of the constant's bytes, in the order
    /// of memory from the lowest (`core.asm.form`).
    pub fn bits(&self) -> Option<u128> {
        match self {
            Const::Int { value, width, .. } => Some(value.bits(*width)),
            Const::Bool { value } => Some(u128::from(*value)),
            Const::Char { scalar } => Some(u128::from(*scalar)),
            Const::Unit | Const::Str { .. } => None,
        }
    }
}

/// What a static starts with: a constant expression, evaluated
/// (`const.expr`). It holds data only, and its type gives the types of its
/// parts (`CoreSpec.Datum`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Datum {
    Const {
        c: Const,
    },
    /// A tuple's components or a struct's fields, in the type's order. In a
    /// shared static, also the one content of a cell.
    Fields {
        xs: Vec<Datum>,
    },
    /// A variant of an enum or a union, with its payload.
    Variant {
        v: String,
        xs: Vec<Datum>,
    },
    Array {
        xs: Vec<Datum>,
    },
    /// An array of one value at every index.
    Repeated {
        x: Box<Datum>,
    },
    /// Data written in the module `m`, as a constant of that module is: it
    /// builds the sealed structs of `m` (`core.check.sealed`).
    Within {
        m: String,
        x: Box<Datum>,
    },
    /// The address of the static `x`, declared before the static this is in.
    /// At the type `static [T]`, of an array as a slice of all its elements.
    Address {
        x: String,
    },
}

impl Datum {
    pub fn str(value: impl Into<String>) -> Datum {
        Datum::Const {
            c: Const::Str {
                value: value.into(),
            },
        }
    }

    /// The statics whose addresses the data holds.
    pub fn addresses(&self) -> Vec<&str> {
        match self {
            Datum::Const { .. } => vec![],
            Datum::Fields { xs } | Datum::Variant { xs, .. } | Datum::Array { xs } => {
                xs.iter().flat_map(Datum::addresses).collect()
            }
            Datum::Repeated { x } | Datum::Within { x, .. } => x.addresses(),
            Datum::Address { x } => vec![x],
        }
    }

    /// The text of a string literal's static.
    pub fn text(&self) -> Option<&str> {
        match self {
            Datum::Const {
                c: Const::Str { value },
            } => Some(value),
            _ => None,
        }
    }
}

/// `p` of `core.syntax.places`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum Place {
    Loc {
        x: String,
    },
    Stat {
        x: String,
    },
    Field {
        p: Box<Place>,
        f: String,
    },
    Elem {
        p: Box<Place>,
        index: Box<Operand>,
        proof: Tm,
    },
    /// `p[t; h]`: an index that is a term, so the place exists in proofs and
    /// as an operand in memory only (`core.place.ptr`).
    ElemAt {
        p: Box<Place>,
        index: Tm,
        proof: Tm,
    },
    Range {
        p: Box<Place>,
        lo: Box<Operand>,
        hi: Box<Operand>,
        proof: Tm,
    },
    Payload {
        p: Box<Place>,
        variant: String,
    },
    /// `p@any`, the payload of an open trait value place (`core.any.open`).
    AnyPayload {
        p: Box<Place>,
    },
    /// A slice of exactly the requested width, borrowed as an array.
    Fixed {
        p: Box<Place>,
        width: Len,
        proof: Tm,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum Operand {
    Copy {
        p: Place,
    },
    Move {
        p: Place,
    },
    Const {
        c: Const,
    },
    /// The value of a const parameter, a `usize` (`core.syntax.const`).
    Param {
        n: String,
    },
    /// An offset computed from the layout arguments (`layout.offset`).
    OffsetOf {
        record: Box<Ty>,
        field: String,
    },
    FnAddr {
        g: String,
        types: List<Ty>,
        indices: List<Tm>,
        /// The evidence for each bound of `g`'s type parameters at `types`
        /// (`core.check.evidence`).
        #[serde(default)]
        evidence: List<Ev>,
    },
    /// `&static p`, the address of a place in a static that is not a
    /// `static mut` (`core.check.static-addr`).
    StaticAddr {
        p: Place,
    },
}

/// A runtime argument and its mode.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum Arg {
    Val {
        o: Operand,
    },
    Shr {
        p: Place,
    },
    Mut {
        p: Place,
    },
    /// `&(p, ..)`: a tuple of places lent by `&` (`core.check.place-tuple`).
    Shrs {
        ps: Vec<Place>,
    },
    /// `&mut (p, ..)`, or nested tuples and `Merged`s of places of the shape
    /// `shape` (`mut_shape`).
    Muts {
        ps: Vec<Place>,
        #[serde(default)]
        shape: Vec<Join>,
    },
    /// Nested shared places, and shared places that carry proofs
    /// (`core.check.place-tuple.proofs`). The shape records leaf markers and
    /// tuple arities in postfix order, preserving the type of a whole
    /// subtree. `proofs` has the proofs of each tuple in the same order, and
    /// leaves out the empty lists at its end.
    Group {
        ps: Vec<Place>,
        shape: Vec<usize>,
        #[serde(default)]
        proofs: Vec<Vec<Tm>>,
    },
    /// `mem p`, `mem &p` and `mem &mut p`: the place in memory, for an
    /// instruction (`core.asm.mem`).
    Mem {
        m: Mode,
        p: Place,
    },
    /// `mem p at t # h` and with `&` and `&mut`: the place `p` at an address
    /// that registers hold (`core.asm.mem.at`).
    MemAt {
        m: Mode,
        p: Place,
        #[serde(rename = "at_")]
        at: MemAddr,
    },
    /// `part U p` and `part U p # h`: the lowest bits of what a register
    /// holds, as a `U`, for an instruction (`core.asm.part`).
    Part {
        ty: Ty,
        p: Place,
        #[serde(default)]
        proof: Option<Tm>,
    },
    /// `addr t`: an address as a number, for an instruction
    /// (`core.asm.addr`).
    Addr {
        sum: AddrSum,
    },
}

/// `b + i * c + n` (`core.asm.mem.at`): `base` and the index are what
/// registers hold, `u64`s.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct AddrSum {
    pub base: Operand,
    #[serde(default)]
    pub index: Option<(Operand, u64)>,
    #[serde(default)]
    pub disp: i64,
}

impl AddrSum {
    /// What it reads of registers.
    pub fn registers(&self) -> impl Iterator<Item = &Operand> {
        std::iter::once(&self.base).chain(self.index.iter().map(|(o, _)| o))
    }
}

/// `t # h` (`core.asm.mem.at`): `proof` shows that the sum modulo `2^64` is
/// the address of the place.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct MemAddr {
    pub sum: AddrSum,
    pub proof: Tm,
}

/// A step of the shape of an argument lent by `&mut`, in postfix order: a
/// place, or what joins the parts before it (`Syntax.Join`). It is written
/// as the number of components, 0 for a place, an empty tuple and a `Merged`
/// by name; the binary form of a stored library has numbers alone.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Join {
    Place,
    Tuple(usize),
    /// The two sides of a `Merged` (`core.check.merged`).
    Merged,
}

#[derive(Serialize, Deserialize)]
#[serde(untagged)]
enum WrittenJoin {
    Count(usize),
    Name(String),
}

impl From<Join> for WrittenJoin {
    fn from(j: Join) -> Self {
        match j {
            Join::Place => Self::Count(0),
            Join::Tuple(0) => Self::Name("unit".into()),
            Join::Tuple(n) => Self::Count(n),
            Join::Merged => Self::Name("merged".into()),
        }
    }
}

impl Serialize for Join {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        if s.is_human_readable() {
            return WrittenJoin::from(*self).serialize(s);
        }
        let number = match *self {
            Self::Place => 0,
            Self::Merged => 1,
            Self::Tuple(n) => n + 2,
        };
        number.serialize(s)
    }
}

impl<'de> Deserialize<'de> for Join {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        if d.is_human_readable() {
            return WrittenJoin::deserialize(d)?
                .try_into()
                .map_err(serde::de::Error::custom);
        }
        Ok(match usize::deserialize(d)? {
            0 => Self::Place,
            1 => Self::Merged,
            n => Self::Tuple(n - 2),
        })
    }
}

impl TryFrom<WrittenJoin> for Join {
    type Error = String;

    fn try_from(j: WrittenJoin) -> Result<Self, String> {
        match j {
            WrittenJoin::Count(0) => Ok(Self::Place),
            WrittenJoin::Count(n) => Ok(Self::Tuple(n)),
            WrittenJoin::Name(s) if s == "unit" => Ok(Self::Tuple(0)),
            WrittenJoin::Name(s) if s == "merged" => Ok(Self::Merged),
            WrittenJoin::Name(s) => Err(format!("no step of a shape is named {s}")),
        }
    }
}

impl Join {
    /// How many parts the step joins.
    pub fn arity(self) -> usize {
        match self {
            Self::Place => 0,
            Self::Tuple(n) => n,
            Self::Merged => 2,
        }
    }

    /// The name of the part at `i` of what the step joins.
    pub fn part(self, i: usize) -> String {
        match self {
            Self::Merged => [LEFT_SIDE, RIGHT_SIDE][i].into(),
            _ => i.to_string(),
        }
    }
}

/// The names of the sides of a `Merged` (`core.check.merged`). No other
/// struct has them.
pub const LEFT_SIDE: &str = "%left";
pub const RIGHT_SIDE: &str = "%right";

/// The side that shares its state with the side `f` of a `Merged`.
pub fn other_side(f: &str) -> Option<&'static str> {
    match f {
        LEFT_SIDE => Some(RIGHT_SIDE),
        RIGHT_SIDE => Some(LEFT_SIDE),
        _ => None,
    }
}

/// The position of a component of a tuple, or of a side of a `Merged`.
pub fn component_of(f: &str) -> Option<usize> {
    match f {
        LEFT_SIDE => Some(0),
        RIGHT_SIDE => Some(1),
        _ => f.parse().ok(),
    }
}

/// The parts of a shared tuple of places: a place, or a tuple of parts with
/// the proofs its type has, in order.
pub enum Grouped<'a, T> {
    Leaf(T),
    Node {
        parts: Vec<Grouped<'a, T>>,
        proofs: &'a [Tm],
    },
}

/// Interpret a shared tuple shape. No leaf can be skipped or used twice
/// by the encoding. Repeated loans are separate checked places.
pub fn group_places<'a, T>(
    shape: &[usize],
    proofs: &'a [Vec<Tm>],
    mut leaves: impl Iterator<Item = T>,
) -> Option<Grouped<'a, T>> {
    let mut proofs = proofs.iter();
    let mut stack = Vec::new();
    for &n in shape {
        if n == 0 {
            stack.push(Grouped::Leaf(leaves.next()?));
        } else {
            let parts = stack.split_off(stack.len().checked_sub(n)?);
            let proofs = proofs.next().map_or(&[][..], |ts| ts);
            stack.push(Grouped::Node { parts, proofs });
        }
    }
    let left = leaves.next().is_some() || proofs.next().is_some();
    if shape.last() == Some(&0) || stack.len() != 1 || left {
        return None;
    }
    stack.pop()
}

/// The shape of a `&mut` tuple of `n` places: `shape`, or the tuple of all of
/// them where none is given.
pub fn mut_shape(n: usize, shape: &[Join]) -> std::borrow::Cow<'_, [Join]> {
    if shape.is_empty() {
        let flat = std::iter::repeat_n(Join::Place, n).chain([Join::Tuple(n)]);
        return flat.collect::<Vec<_>>().into();
    }
    shape.into()
}

/// Joins `leaves` as `shape` says, in the order `group_places` reads it.
pub fn group_fold<T>(
    shape: &[Join],
    leaves: impl IntoIterator<Item = T>,
    mut join: impl FnMut(Join, Vec<T>) -> Option<T>,
) -> Option<T> {
    let mut leaves = leaves.into_iter();
    let mut stack = Vec::new();
    for &j in shape {
        if j == Join::Place {
            stack.push(leaves.next()?);
        } else {
            let parts = stack.split_off(stack.len().checked_sub(j.arity())?);
            stack.push(join(j, parts)?);
        }
    }
    if shape.last() == Some(&Join::Place) || stack.len() != 1 || leaves.next().is_some() {
        return None;
    }
    stack.pop()
}

/// For each of the `n` leaves of `shape`, in order, the components and
/// sides that lead to it.
fn group_paths(n: usize, shape: &[Join]) -> Option<Vec<Vec<String>>> {
    let leaves = std::iter::repeat_n(vec![vec![]], n);
    let mut paths = group_fold(shape, leaves, |j, parts| {
        let below = |(i, mut paths): (usize, Vec<Vec<String>>)| {
            paths.iter_mut().for_each(|path| path.push(j.part(i)));
            paths
        };
        Some(parts.into_iter().enumerate().flat_map(below).collect())
    })?;
    paths.iter_mut().for_each(|path| path.reverse());
    Some(paths)
}

/// `a ::= t`: a logical argument, a term.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum LArg {
    Term { t: Tm },
}

/// What a call names: a declared function, or a trait member for a
/// full trait application, receiver first, with the trait's logical
/// indices.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum Callee {
    Fn {
        g: Name,
    },
    Member {
        r#trait: Name,
        args: List<Ty>,
        m: Name,
        #[serde(default)]
        indices: List<Tm>,
    },
}

/// Evidence that a requirement `X: I<B..; t..>` holds
/// (`core.check.evidence`, `Syntax.Ev`): an implementation by name, at its
/// type parameters' types and its logical indices, with the evidence of its
/// requirements (each bound of each of its type parameters, in declaration
/// order); or a bound in scope, the `k`-th of those its receiver has (a
/// type parameter, or an associated type of one), followed along `via`,
/// each step the position of a supertrait in the trait's list. Elaboration
/// writes it; Core checks it and selects nothing.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum Ev {
    Impl {
        name: Name,
        types: List<Ty>,
        indices: List<Tm>,
        reqs: List<Ev>,
    },
    Bound {
        recv: Ty,
        k: usize,
        via: List<usize>,
    },
}

/// `f ::= g<T..; t..> | I::m<T..; t..>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Target {
    pub callee: Callee,
    pub types: List<Ty>,
    pub indices: List<Tm>,
    /// The evidence for each bound of the callee's type parameters at
    /// `types`, in declaration order, after, for a trait member, the
    /// receiver's `Self: I` and what the member's default asks beyond it
    /// (`core.check.call`, `core.check.evidence`).
    #[serde(default)]
    pub evidence: List<Ev>,
}

impl Target {
    /// The evidence for the bounds of the callee's own type parameters,
    /// `type_params`. A trait member call's evidence starts with that for
    /// the enclosing parameters (`Context.Target.ownEvidence`).
    pub fn own_evidence(&self, type_params: &[TyParam]) -> &[Ev] {
        match self.callee {
            Callee::Member { .. } => member_evidence(&self.evidence, type_params),
            Callee::Fn { .. } => &self.evidence,
        }
    }
}

/// The last pieces of a member call's evidence: those for the bounds of the
/// member's own type parameters (`Kernel.TraitDecl.ownEv`).
pub fn member_evidence<'e>(evs: &'e [Ev], type_params: &[TyParam]) -> &'e [Ev] {
    let own: usize = type_params.iter().map(|q| q.bounds.len()).sum();
    &evs[evs.len().saturating_sub(own)..]
}

/// `r` of `core.syntax.statements`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum RVal {
    /// A checked term for a pure logical field of an open destination.
    Term {
        value: Tm,
    },
    Use {
        o: Operand,
    },
    /// `f(arg..; a..) -> (x..) apart (t..)`
    Call {
        f: Target,
        args: Vec<Arg>,
        largs: Vec<LArg>,
        binds: Vec<String>,
        apart: Vec<Tm>,
    },
    CallPtr {
        o: Operand,
        args: Vec<Arg>,
    },
    Struct {
        ty: Ty,
        fields: Vec<(String, Operand)>,
        logical: Vec<(String, Tm)>,
    },
    Variant {
        ty: Ty,
        v: String,
        fields: Vec<Operand>,
        logical: Vec<Tm>,
    },
    /// A tuple literal. A dependent tuple (RFC 0081) gives its type, whose
    /// element i may name elements 0..i positionally, and the terms of its
    /// logical elements in order; `elems` are then its runtime elements.
    Tuple {
        elems: Vec<Operand>,
        #[serde(default, skip_serializing_if = "terms::omit_none")]
        ty: Option<Ty>,
        #[serde(default, skip_serializing_if = "terms::omit_empty")]
        logical: Vec<Tm>,
    },
    Array {
        elem: Ty,
        elems: Vec<Operand>,
    },
    Repeated {
        o: Operand,
        n: Len,
    },
    Len {
        p: Place,
    },
    /// `addr q`, the virtual address of the place that `q` is named for
    /// (`core.rval.addr`).
    Addr {
        q: String,
    },
    /// `addr copy p`, the address of the pointer that `p` holds, 0 where it
    /// holds none (`core.rval.addr`).
    AddrOf {
        p: Place,
    },
    /// `ptr T p as q # h`: the pointer `q`, of the pointer type `T`, whose
    /// address the register `p` holds, which `h` shows (`core.rval.ptr`).
    Ptr {
        ty: Ty,
        p: Place,
        q: Tm,
        h: Tm,
    },
    /// `replace(&mut p, o)`: the value at `p`, which `o` then replaces
    /// (`core.check.replace`).
    Replace {
        p: Place,
        o: Operand,
    },
    /// `o by (t..)` (`logic.transport`, `core.check.transport`): `o`,
    /// moved, at the type `ty`, which equals the type of `o` except at
    /// term positions, where each pair that differs is equal by one of the
    /// proofs `t..`. It costs nothing at run time.
    Transport {
        o: Operand,
        ty: Ty,
        proofs: Vec<Tm>,
    },
    /// `Any<..>[C..; t..; e..](o)`, a trait value built from the payload
    /// `o` with the witnesses given and the evidence that each type witness
    /// meets each bound of its binder, binder by binder
    /// (`core.any.construct`, `core.check.evidence`).
    AnyMk {
        ty: Ty,
        witnesses: Vec<Ty>,
        logical: Vec<Tm>,
        #[serde(default)]
        evidence: Vec<Ev>,
        o: Operand,
    },
}

/// A place a join point or loop lists (`CoreSpec.Syntax.Listed`), `x -> v`:
/// the variable `var` names the place's content in the join's body. The
/// place is the local `place`, or with `fields` the field below it they lead
/// to, `x.f -> v`: the rest of the local keeps what it holds at the
/// statement. Where every arrival leaves the place one value, `x -> v := t`
/// defines the variable as that value, and each arrival's content must
/// convert to it (`core.check.join`). It is written as the pair `[x, v]`, or
/// `[x, v, t]` when defined, with `[x, f..]` for `x` where there are fields.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Listed {
    pub place: String,
    pub fields: Vec<String>,
    pub var: String,
    pub value: Option<Tm>,
}

impl From<(String, String)> for Listed {
    fn from((place, var): (String, String)) -> Listed {
        Listed {
            place,
            fields: vec![],
            var,
            value: None,
        }
    }
}

impl Listed {
    /// The place that is listed.
    pub fn at(&self) -> Place {
        let x = self.place.clone();
        self.fields
            .iter()
            .fold(Place::Loc { x }, |p, f| Place::Field {
                p: Box::new(p),
                f: f.clone(),
            })
    }

    /// The place as printed, `x.f`.
    pub fn shown(&self) -> String {
        let steps: Vec<&str> = std::iter::once(&self.place)
            .chain(&self.fields)
            .map(String::as_str)
            .collect();
        steps.join(".")
    }
}

impl Serialize for Listed {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeTuple;
        if terms::as_ids() {
            // every field, in a format that is not self-describing
            return (&self.place, &self.fields, &self.var, &self.value).serialize(s);
        }
        let mut t = s.serialize_tuple(2 + usize::from(self.value.is_some()))?;
        if self.fields.is_empty() {
            t.serialize_element(&self.place)?;
        } else {
            let path: Vec<&String> = std::iter::once(&self.place).chain(&self.fields).collect();
            t.serialize_element(&path)?;
        }
        t.serialize_element(&self.var)?;
        if let Some(v) = &self.value {
            t.serialize_element(v)?;
        }
        t.end()
    }
}

impl<'de> Deserialize<'de> for Listed {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Listed, D::Error> {
        if terms::as_ids() {
            let (place, fields, var, value) = Deserialize::deserialize(d)?;
            return Ok(Listed {
                place,
                fields,
                var,
                value,
            });
        }
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Path {
            Local(String),
            Field(Vec<String>),
        }
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Form {
            Pair(Path, String),
            Defined(Path, String, Tm),
        }
        let (path, var, value) = match Form::deserialize(d)? {
            Form::Pair(path, var) => (path, var, None),
            Form::Defined(path, var, t) => (path, var, Some(t)),
        };
        let mut fields = match path {
            Path::Local(x) => vec![x],
            Path::Field(path) => path,
        };
        if fields.is_empty() {
            return Err(serde::de::Error::custom("a listed place names no local"));
        }
        let place = fields.remove(0);
        Ok(Listed {
            place,
            fields,
            var,
            value,
        })
    }
}

/// A by-value `case` arm after its variant: the binder list, if written
/// (`V(x..)`, even `V()`, moves the operand; `None` is `V =>`), and the body.
pub type CaseArm = (Option<Vec<String>>, Stmt);

/// `s` of `core.syntax.statements`. A statement holds the rest of its block.
/// `block` copies, writes and reads it.
#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(
    remote = "Self",
    rename_all = "camelCase",
    rename_all_fields = "camelCase"
)]
pub enum Stmt {
    Var {
        x: String,
        ty: Ty,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    Assign {
        p: Place,
        r: RVal,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    LetE {
        x: String,
        ty: LogicalTy,
        value: Tm,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    Unpack {
        p: Place,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    Destruct {
        p: Place,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    Pack {
        p: Place,
        proofs: Vec<Tm>,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    /// `case o of { V(x..) => s | V => s | .. }`; `h` names the fact in each
    /// arm. An arm with a binder list (`Some`, even empty: `V()`) moves `o`;
    /// `V =>` (`None`) leaves it (RFC 0034).
    Case {
        o: Operand,
        h: String,
        arms: Vec<(String, CaseArm)>,
    },
    CasePlace {
        exclusive: bool,
        p: Place,
        h: String,
        arms: Vec<(String, Stmt)>,
    },
    /// `select p as V using t as h; s`: `t` fixes that the union at `p` is
    /// `V`, and `h` names its payload as an arm of a `case` on the tag of a
    /// place does.
    Select {
        p: Place,
        v: String,
        proof: Tm,
        h: String,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    /// `let q, h = address p; s`: `q` is the pointer of the place `p`, and
    /// `h` what is known of its address (`core.place.ptr`).
    Address {
        q: String,
        h: String,
        p: Place,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    /// `select o as V(x..) using t as h; s`, by value: `t` fixes that the
    /// union `o` is `V`, `o` is moved whole, its runtime payload is the new
    /// locals `x..`, and `h` names the payload as in a `case` arm.
    SelectVal {
        o: Operand,
        v: String,
        proof: Tm,
        h: String,
        binds: Vec<String>,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    Join {
        j: String,
        listed: Vec<Listed>,
        params: Vec<(String, LogicalTy)>,
        body: Box<Stmt>,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    Jump {
        j: String,
        args: Vec<LArg>,
    },
    Loop {
        l: String,
        listed: Vec<Listed>,
        params: Vec<(String, LogicalTy)>,
        inits: Vec<LArg>,
        exit_listed: Vec<Listed>,
        exit_params: Vec<(String, LogicalTy)>,
        body: Box<Stmt>,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    Continue {
        l: String,
        args: Vec<LArg>,
    },
    Break {
        l: String,
        args: Vec<LArg>,
    },
    Ret {
        o: Operand,
        gives: Vec<LArg>,
    },
    RetPlaces {
        ps: Vec<Place>,
        gives: Vec<LArg>,
    },
    /// `absurd t`: `t` proves `False`, so no run reaches this point
    /// (`core.check.absurd`, `logic.unreachable`).
    Absurd {
        t: Tm,
    },
    EndE {
        x: String,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    /// `clear p; s` (RFC 0032): the plain value in `p` ends, and `p` is
    /// moved-out.
    Clear {
        p: Place,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    /// `bind x := p; s`: the logical value in the place `p`, at the type
    /// the place has there, becomes the defined variable `x`; the place
    /// keeps it (`core.check.bind`).
    Bind {
        x: String,
        p: Place,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    Hold {
        x: String,
        exclusive: bool,
        p: Place,
        apart: Vec<Tm>,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    HoldCall {
        x: String,
        f: Target,
        args: Vec<Arg>,
        largs: Vec<LArg>,
        binds: Vec<String>,
        apart: Vec<Tm>,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    Release {
        x: String,
        binds: Vec<String>,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    /// `asm A [x, ..] new [y, ..]; s` (`asm.code`): asm code for the
    /// architecture `A` starts, where each local `x` or `y` is a register.
    /// An `x` is an input, which has a value (`asm.input`). Nothing is known
    /// of what a `y` holds, which has none (`asm.reg`).
    Asm {
        arch: String,
        inputs: Vec<String>,
        new: Vec<String>,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    /// `end asm [x, ..]; s`: the block's registers `x` are gone. The others
    /// keep what they hold for the code after the block (`asm.block`).
    EndAsm {
        gone: Vec<String>,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    /// `labels { L1[x -> v, ..](y: A, ..) = body; L2[..](..) = body } in
    /// rest` (`asm.label`): a `join` with several points, where `rest` and
    /// every body may arrive at each. It stands at the labels' branch point
    /// (`asm.label.facts`), and only in asm code.
    Labels {
        points: Vec<(LabelHead, Stmt)>,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    /// `branch r as h { taken }; rest` (`asm.jump`): `r` calls an instruction
    /// that may jump, and its result says whether it did. `h` is what the
    /// result is, `true` in `taken`, the way into the label, and `false` in
    /// `rest`.
    Branch {
        r: RVal,
        h: String,
        taken: Box<Stmt>,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    /// `goto r { taken }`: `r` calls an instruction that always jumps.
    Goto {
        r: RVal,
        taken: Box<Stmt>,
    },
    /// `enter v := f(&x, args..) -> (binds..); s` (`core.check.enter`): the
    /// call of a scope trait's `enter` for the hold `x`. `binds` name its
    /// logical results: its key, if it gives one, and then its facts.
    Enter {
        v: String,
        f: Target,
        x: String,
        args: Vec<Arg>,
        binds: Vec<String>,
        #[serde(with = "block::rest_of_block")]
        rest: Box<Stmt>,
    },
    /// `open p: T as <S.., a..> { s }` (`core.any.open`): the trait value
    /// place `p`, of the type written, opened for the body, which has no
    /// continuation.
    OpenAny {
        p: Place,
        ty: Ty,
        types: Vec<String>,
        logicals: Vec<String>,
        #[serde(with = "block::rest_of_block")]
        body: Box<Stmt>,
    },
}

/// What a label of asm code says of itself (`asm.label`). `order` is its
/// place among the labels of the block in the text, from 1. The locals `gone`
/// hold nothing after it, `listed` hold a new value, and every other place is
/// as at the branch point.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct LabelHead {
    pub name: String,
    pub order: usize,
    pub gone: Vec<String>,
    pub listed: Vec<Listed>,
    pub params: Vec<(String, LogicalTy)>,
}

/// A parameter of a `needs` block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct NeedsParam {
    pub name: String,
    pub ty: LogicalTy,
    /// `ptr x.w`: the entry is the pointer of the field `w` of what the
    /// parameter `x` lends, or of all of it (`core.place.ptr.param`).
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub place: Option<(String, Vec<String>)>,
    /// `form x`: the entry is the form of what a call passes for the
    /// parameter `x` (`core.asm.form`).
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub form: Option<String>,
}

/// A bound `I<U..; t..>`: a trait, its arguments after the receiver and
/// its logical indices, which may name the bounded parameter and the others
/// in scope (`core.check.trait`), and the associated types it fixes,
/// `I<U.., N = V>` (`core.ty.assoc`). One with no arguments, indices or
/// bindings is written as the trait's name; an empty list of any of them is
/// left out.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Bound {
    pub r#trait: Name,
    pub args: List<Ty>,
    pub indices: List<Tm>,
    pub bindings: List<(Name, Ty)>,
}

impl Bound {
    pub fn new(r#trait: impl Into<Name>) -> Bound {
        Bound {
            r#trait: r#trait.into(),
            args: List::new(),
            indices: List::new(),
            bindings: List::new(),
        }
    }

    /// The bound with type parameters in its arguments replaced; its
    /// indices are kept (`Bound.subst`).
    pub fn subst(&self, types: &[(Name, Ty)]) -> Bound {
        Bound {
            r#trait: self.r#trait,
            args: self.args.iter().map(|t| t.subst_types(types)).collect(),
            indices: self.indices.clone(),
            bindings: self
                .bindings
                .iter()
                .map(|(n, t)| (*n, t.subst_types(types)))
                .collect(),
        }
    }

    /// Whether it is the name of a trait and nothing else, in which there is
    /// nothing to replace.
    pub fn is_name(&self) -> bool {
        self.args.is_empty() && self.indices.is_empty() && self.bindings.is_empty()
    }

    /// The bound with type parameters replaced and terms substituted in its
    /// arguments, indices and bindings.
    pub fn subst_all(
        &self,
        st: &mut proverb_store::terms::Store,
        types: &[(Name, Ty)],
        terms: &[(String, Tm)],
    ) -> Bound {
        Bound {
            r#trait: self.r#trait,
            args: self
                .args
                .iter()
                .map(|t| t.subst(st, types, terms))
                .collect(),
            indices: self.indices.iter().map(|t| t.subst(st, terms)).collect(),
            bindings: self
                .bindings
                .iter()
                .map(|(n, t)| (*n, t.subst(st, types, terms)))
                .collect(),
        }
    }
}

impl From<&str> for Bound {
    fn from(t: &str) -> Bound {
        Bound::new(t)
    }
}

impl From<String> for Bound {
    fn from(t: String) -> Bound {
        Bound::new(t)
    }
}

impl Serialize for Bound {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        if terms::as_ids() {
            // every field, in a format that is not self-describing
            let mut st = s.serialize_struct("Bound", 4)?;
            st.serialize_field("trait", &self.r#trait)?;
            st.serialize_field("args", &self.args)?;
            st.serialize_field("indices", &self.indices)?;
            st.serialize_field("bindings", &self.bindings)?;
            return st.end();
        }
        if self.args.is_empty() && self.indices.is_empty() && self.bindings.is_empty() {
            return s.serialize_str(&self.r#trait);
        }
        // the number of fields written: a format that writes the count
        // first (MessagePack) reads exactly that many
        let len = 1
            + usize::from(!self.args.is_empty())
            + usize::from(!self.indices.is_empty())
            + usize::from(!self.bindings.is_empty());
        let mut st = s.serialize_struct("Bound", len)?;
        st.serialize_field("trait", &self.r#trait)?;
        if !self.args.is_empty() {
            st.serialize_field("args", &self.args)?;
        }
        if !self.indices.is_empty() {
            st.serialize_field("indices", &self.indices)?;
        }
        if !self.bindings.is_empty() {
            st.serialize_field("bindings", &self.bindings)?;
        }
        st.end()
    }
}

impl<'de> Deserialize<'de> for Bound {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Bound, D::Error> {
        #[derive(Deserialize)]
        struct Stored {
            r#trait: String,
            args: Vec<Ty>,
            indices: Vec<Tm>,
            bindings: Vec<(Name, Ty)>,
        }
        if terms::as_ids() {
            let Stored {
                r#trait,
                args,
                indices,
                bindings,
            } = Stored::deserialize(d)?;
            return Ok(Bound {
                r#trait: r#trait.into(),
                args: args.into(),
                indices: indices.into(),
                bindings: bindings.into(),
            });
        }
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Form {
            Name(String),
            Full {
                r#trait: String,
                #[serde(default)]
                args: Vec<Ty>,
                #[serde(default)]
                indices: Vec<Tm>,
                #[serde(default)]
                bindings: Vec<(Name, Ty)>,
            },
        }
        Ok(match Form::deserialize(d)? {
            Form::Name(t) => Bound::new(t),
            Form::Full {
                r#trait,
                args,
                indices,
                bindings,
            } => Bound {
                r#trait: r#trait.into(),
                args: args.into(),
                indices: indices.into(),
                bindings: bindings.into(),
            },
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TyParam {
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub any_level: bool,
    pub name: Name,
    /// `const name: usize`, whose argument is a number (`core.syntax.const`).
    /// It has no bounds and none of the marks below.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub r#const: bool,
    pub bounds: Vec<Bound>,
    /// Marked `?Discard` (`types.param.discard`): no `drop` exists for it.
    #[serde(default)]
    pub maybe_linear: bool,
    /// Marked `?Send` (`types.class.send`): its values may have to stay on
    /// one thread.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub maybe_local: bool,
    /// Bounded `Copy` (`types.param.copy`): its values may be copied
    /// (`core.check.generic`).
    #[serde(default)]
    pub copy: bool,
    /// Bounded `Phantom` (`types.class.phantom`): its values have no
    /// runtime representation.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub phantom: bool,
    /// A byte view borrows the contents of a slice or text as well as
    /// sized values. Its contract is generic in the extent of those
    /// contents, independent of the size of the descriptor.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub byte_extent: bool,
    /// May stand for a foreign object (`foreign.object.foreign`), so a value
    /// of it is only ever behind a borrow or a pointer.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub maybe_foreign: bool,
}

impl TyParam {
    /// The parameter as an argument: what its declaration is applied to at
    /// its own parameters (`TyParam.arg`).
    pub fn arg(&self) -> Ty {
        let name = self.name;
        match self.r#const {
            true => Ty::Const {
                arg: Len::Param { name },
            },
            false => Ty::Param { name },
        }
    }
}

/// Each argument is of its parameter's kind: a const one for a const
/// parameter, a type for any other (`core.check.const`, `kindsMatch`).
pub fn kinds_match(params: &[TyParam], args: &[Ty]) -> bool {
    params
        .iter()
        .zip(args)
        .all(|(q, t)| q.r#const == matches!(t, Ty::Const { .. }))
}

/// An owned result, or the places an accessor yields with their modes
/// (`true` is `&mut`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum FnResult {
    Owned { ty: Ty },
    Places { components: Vec<(bool, Ty)> },
}

impl FnSig {
    /// The mode in which a call passes the parameter at `i`: a `drop` is
    /// written with `&mut self`, and takes the whole value away
    /// (`FnSig.called`, `core.check.drop-def`).
    pub fn called_mode(&self, i: usize) -> Mode {
        match self.drop_def && i == 0 {
            true => Mode::Val,
            false => self.params[i].1.0,
        }
    }

    /// The signature as a call sees it (`FnSig.called`).
    pub fn called(mut self) -> FnSig {
        if self.drop_def
            && let Some(this) = self.params.first_mut()
        {
            this.1.0 = Mode::Val;
        }
        self
    }

    /// The parameter is the `self` of a `drop`, whose own rule says how it
    /// ends (`FnSig.dropsSelf`, `core.check.drop-def`).
    pub fn drops_self(&self, x: &str) -> bool {
        self.drop_def && self.params.first().is_some_and(|q| q.0 == x)
    }
}

/// The one signature of a function (`core.syntax.functions`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct FnSig {
    pub type_params: Vec<TyParam>,
    /// The generic logical group `y: A`.
    pub generic: Vec<(String, LogicalTy)>,
    pub params: Vec<(String, (Mode, Ty))>,
    pub needs: Vec<NeedsParam>,
    pub ret: FnResult,
    /// The name of the result in `gives`.
    pub result: String,
    pub gives: Vec<(String, LogicalTy)>,
    /// How many of `gives`, from the first, are logical results: a call
    /// binds them before the result, whose type may name them
    /// (`core.check.logical-results`); a body's `return` gives their terms
    /// first, and its value's type is checked with them substituted.
    #[serde(default)]
    pub results: usize,
    pub c_abi: bool,
    pub drop_def: bool,
    /// Marked `#[attr(Erase)]` (RFC 0023): checked by `core.check.erase`,
    /// and its calls are removed at run time.
    pub erased: bool,
    /// The primitive operation the function is, which has no body
    /// (`core.check.prim`).
    #[serde(default)]
    pub intrinsic: Option<Intrinsic>,
    /// The machine instruction the function is, which has no body
    /// (`asm.instr`).
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub instruction: Option<Instruction>,
    /// The type parameters, logical parameters and `gives` names of class
    /// `Closed` (`core.any.witness`).
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub closed: Vec<String>,
    /// The module of the function's body (`core.check.sealed`), a path
    /// such as `std::perm`; none for a function the checker places in no
    /// module.
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub module: Option<String>,
}

/// A machine instruction (`asm.instr`): its architecture and its text for the
/// assembler, in which `{x}` stands for the operand `x`. A jump (`asm.jump`)
/// names its label in the text as `{jump}`. The label is no parameter of the
/// signature, since nothing is computed from it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Instruction {
    pub arch: String,
    pub text: String,
    pub jump: Option<String>,
}

/// A register of an architecture (`asm.reg`), by the assembler's name.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Register {
    pub arch: String,
    pub name: String,
    /// A flag, which goes neither into a block nor out of it (`asm.input`,
    /// `asm.block`).
    pub flag: bool,
}

impl Register {
    /// The number that instructions encode the register by
    /// (`core.asm.form`): the one in its name on aarch64, and on x86-64 but
    /// for eight. Those of riscv64 have the names of the calling convention.
    /// A flag has none.
    pub fn number(&self) -> Option<u32> {
        const NAMED: [&str; 8] = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"];
        if self.flag {
            return None;
        }
        if self.arch == "riscv64" {
            let (letter, n) = self.name.split_at_checked(1)?;
            return match (letter, n.parse::<u32>()) {
                ("r", _) => Some(1),
                ("t", Ok(n @ 0..=2)) => Some(5 + n),
                ("t", Ok(n)) => Some(25 + n),
                ("s", Ok(n @ 0..=1)) => Some(8 + n),
                ("s", Ok(n)) => Some(16 + n),
                ("a", Ok(n)) => Some(10 + n),
                _ => None,
            };
        }
        match (0..).zip(NAMED).find(|(_, x)| *x == self.name) {
            Some((n, _)) => (self.arch == "x86_64").then_some(n),
            None => (self.name)
                .trim_start_matches(|c: char| !c.is_ascii_digit())
                .parse()
                .ok(),
        }
    }
}

/// What an instruction's operand is (`core.asm.form`): a register by its
/// number, a place in memory by its address, or a constant by its bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OperandForm {
    Register(u32),
    Memory(Tm),
    Constant(u128),
}

/// A binary arithmetic or bitwise operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    And,
    Or,
    Xor,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// How a primitive operation meets a result it cannot represent
/// (`core.check.prim`): a proved one takes a proof that it does not happen,
/// a wrapping one gives the result modulo `2^width`, and an overflowing one
/// gives that result and whether it differs from the exact one. No
/// primitive tests at run time and none aborts (`ops.no-test`, RFC 0003).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum OpMode {
    Proved,
    Wrapping,
    Overflowing,
}

/// A memory operation of RFC 0082's machine model (`mach.model`) at a type
/// `T`, the first type parameter:
///
/// - `load<T>(p: Ptr<T>) -> T` copies the value at `p`;
/// - `take<T>(p: Ptr<T>) -> T` moves it out;
/// - `store<T>(p: Ptr<T>, v: T)` moves `v` in;
/// - `copy<T>(src: Ptr<T>, dst: Ptr<T>, n: usize)`, ranges apart;
/// - `move<T>(src: Ptr<T>, dst: Ptr<T>, n: usize)`, ranges may overlap;
/// - `write_bytes<T>(dst: Ptr<T>, b: u8, n: usize)` sets every byte of `n`
///   `T`s to `b`;
/// - `via<T, P>(p: Ptr<T>, c: &P) -> &T` and `via_mut<T, P>(p: Ptr<T>,
///   c: &mut P) -> &mut T` yield the place at `p` (`ptr.borrow`).
///
/// Core checks the runtime shape only. The contract is `foundation`'s
/// declaration's, which the Lean machine model justifies.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum MemOp {
    Load,
    Take,
    Store,
    Copy,
    Move,
    WriteBytes,
    Offset,
    PtrCast,
    Via,
    ViaMut,
    /// `size_of<T>()` and `align_of<T>()` (RFC 0082 `mach.value`):
    /// constants of the target, opaque to proofs (D167).
    SizeOf,
    AlignOf,
    /// A fresh block of no bytes, and a fresh block from the system and
    /// back. Giving a block to a Corp and taking it back have no run-time
    /// part, so they are not operations.
    FreshEmpty,
    ReserveSystem,
    ReturnSystem,
    /// The bytes of a mem block, and back (`mem.block`). Both take
    /// the block by `&mut`: entering gives the address of that place, whose
    /// bytes are uninitialized from then on, and leaving has no run-time
    /// part.
    EnterInline,
    LeaveInline,
    /// The bytes of a mem block that a claim gives the right to, and back
    /// (`mem.block.raw`): the block's pointer for its first byte's, and the
    /// other way round. Neither has a run-time effect.
    InlineBytes,
    InlineBlock,
    /// The storage of a `static mut` (`static.mut.handle`), whose place each
    /// takes by `&`: mark the storage as held and tell whether it was free,
    /// give its address, and mark it free again. A static's value does not
    /// say what its storage holds, so a write to it through its address
    /// contradicts no borrow.
    StaticMark,
    StaticStorage,
    StaticUnmark,
    /// Copy a shared source's representation into fresh target storage.
    /// The source can be an unaligned byte slice.
    Transmute,
    /// Copy a common range out of a fixed-layout union.
    Common,
    /// Rename parts without interpreting their bytes (RFC 0111).
    Coerce,
    CoerceRef,
    CoerceMut,
    /// Erased changes of full cell permissions (RFC 0111).
    CoerceCells,
    Recast,
    /// The first cell of a nonempty borrowed grant is aligned.
    GrantsAligned,
    /// Reborrow the same region, retaining its mode.
    View,
    ViewMut,
    /// Initialize a value whose class admits the all-zero representation.
    Zeroed,
    /// Only memory, as witnessed by a real borrow, has this bound.
    SliceBound,
    /// Element stride of a slice. One for other sources, which do not
    /// have the zero-stride ambiguity of a slice.
    ViewStride,
    /// Equality of the two structural type keys (types.same).
    SameType,
    /// Observe the address of a pointer, or of the first byte of a slice.
    PtrAddress,
    /// Encode and inspect a single word without discarding its provenance.
    TagSet,
    TagClear,
    TagBits,
    /// `static_get<T>(h: static T) -> &T` (`types.static.read`): the place
    /// that `h` is the address of. No permission is needed to read it.
    StaticGet,
    /// `X() -> &T`, with what it needs (`static.shared`): the place of the
    /// shared static `x`. Its contract says nothing, so two calls are not
    /// known to give places with one value.
    SharedStatic {
        x: Name,
    },
    /// A cell's content (`cell.primitive`): a value put into one, taken out
    /// again, and the address of the one that a place lent with `&` holds.
    /// The first two change no byte. What may be done at the address is for
    /// a right to say (`cell.right`), not for the borrow. The last two lend
    /// the content as a place, for as long as the cell and the right are both
    /// lent.
    CellNew,
    CellInto,
    CellAt,
    CellGet,
    CellGetMut,
}

impl MemOp {
    /// The operation hands out the bytes of a mem block, so that a program is
    /// not built if it does so to a block that has none (`mem.block.uninit`).
    pub fn lends_bytes(self) -> bool {
        matches!(self, MemOp::EnterInline | MemOp::InlineBytes)
    }
}

/// The orders of an atomic step (`mach.atomic`), those of C++20.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Order {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

/// An atomic step (`mach.atomic`). All but `Fence` are at the pointer that is
/// their first argument, on an integer, a `bool` or a pointer:
///
/// - `load(p) -> T`, `store(p, v)`, and `swap(p, v) -> T`, which gives the
///   old value;
/// - `compare_exchange(p, expected, v) -> (bool, T)` writes `v` if the place
///   holds `expected`, and tells whether it did and what the place held;
/// - the others leave the old value combined with `v` and give the old
///   value. `Add` and `Sub` wrap.
///
/// Each takes its order after these, as a value of a type parameter: a struct
/// declared to be that order ([`StructDecl::order`]). `CompareExchange` takes
/// a second one, for when it only loads.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum AtomicOp {
    Load,
    Store,
    Swap,
    CompareExchange,
    Add,
    Sub,
    And,
    Or,
    Xor,
    Min,
    Max,
    Fence,
}

impl AtomicOp {
    /// How many pointers the step takes.
    pub fn places(self) -> usize {
        usize::from(self != AtomicOp::Fence)
    }

    /// How many values of the place's type the step takes.
    pub fn values(self) -> usize {
        match self {
            AtomicOp::Load | AtomicOp::Fence => 0,
            AtomicOp::CompareExchange => 2,
            _ => 1,
        }
    }

    /// How many orders the step takes.
    pub fn orders(self) -> usize {
        if self == AtomicOp::CompareExchange {
            2
        } else {
            1
        }
    }
}

/// The primitive operation a bodyless function is (`core.check.prim`).
/// Elaboration sets it from the standard library item's language
/// attribute, and erasure maps it to the machine operation; nothing reads a
/// function's name to find it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum Intrinsic {
    Arith {
        op: ArithOp,
        mode: OpMode,
    },
    Cmp {
        op: CmpOp,
    },
    Not,
    Neg {
        mode: OpMode,
    },
    Convert {
        mode: OpMode,
    },
    /// A float and its same-width unsigned bits, in either direction.
    FloatBits,
    CharFrom,
    CharCode,
    /// `drop<T>(move p)` (`core.ctx.drop`): ends a whole value of a type
    /// that is `Discard` and not plain.
    Drop,
    /// A total operation on an integer's bits (`ops.int.bit-methods`,
    /// `ops.int.rotate`).
    Bits {
        op: BitsOp,
    },
    /// An integer to or from its bytes (`ops.int.bytes`).
    Bytes {
        op: BytesOp,
    },
    /// `abort(&a) -> !` (`ops.abort.authority`): ends the run. Its one
    /// parameter, the authority, is lent; Core does not name its type,
    /// which only `std` can build (RFC 0080 D7).
    Abort,
    /// A memory operation (`mach.model`).
    Mem {
        op: MemOp,
    },
    /// An atomic step (`mach.atomic`).
    Atomic {
        op: AtomicOp,
    },
}

/// The operations on an integer's `W`-bit representation
/// (`ops.int.bit-methods`, `ops.int.rotate`): counts return `u32`; a
/// rotation takes a `u32` count; all are total.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum BitsOp {
    CountOnes,
    CountZeros,
    LeadingZeros,
    TrailingZeros,
    RotateLeft,
    RotateRight,
    SwapBytes,
}

/// An integer of width `W` to or from `[u8; W/8]`, least or most
/// significant byte first (`ops.int.bytes`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum BytesOp {
    ToLe,
    ToBe,
    FromLe,
    FromBe,
}

impl Intrinsic {
    /// The operation takes a proof that its result is exact.
    pub fn proved(self) -> bool {
        matches!(
            self,
            Intrinsic::CharFrom
                | Intrinsic::Arith {
                    mode: OpMode::Proved,
                    ..
                }
                | Intrinsic::Neg {
                    mode: OpMode::Proved
                }
                | Intrinsic::Convert {
                    mode: OpMode::Proved
                }
        )
    }
}

/// An enum: each variant with its payload types, which may mention the
/// type parameters.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct EnumDecl {
    /// Its representation is fixed by the source (layout.repr.common).
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub fixed_layout: bool,
    /// The parameters, type and logical, that it bounds `Closed`
    /// (`gen.any.closed`).
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub closed: Vec<String>,
    /// Declared `!Discard` independently of the payloads.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub linear: bool,
    pub name: String,
    pub type_params: Vec<TyParam>,
    pub variants: Vec<(String, Vec<Ty>)>,
    /// Declared with no cleanup of its own: not `!Discard`, and no `Drop`
    /// but a derived one. The enum is
    /// plain when this holds and every payload is plain.
    #[serde(default)]
    pub plain: bool,
    /// Declared `Copy` (`types.class.copy`). The enum is Copy when this
    /// holds and every payload is Copy.
    #[serde(default)]
    pub copy: bool,
    /// The `drop` method of its `Drop` implementation
    /// (`core.check.drop-def`).
    #[serde(default)]
    pub drop: Option<String>,
    /// That implementation is derived: it only lets the parts go, so a value
    /// may be taken apart instead (`values.drop.derive`).
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub derived_drop: bool,
    /// Its structural model type (`core.syntax.terms`): the inductive type
    /// that elaboration declares for it, applied to those of its type
    /// parameters' logical variables (each `a`'s snapshot type `a` and
    /// model type `a::model`) that its fields' models mention. It is what
    /// its values are in a trait's logical members (`core.check.trait`).
    #[serde(default)]
    pub model: Option<Tm>,
    /// A union (`types.union`): its tag is logical, so it has no `case`
    /// (`core.check.select`) and holds no tag at run time.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub union: bool,
    /// A checked observation of the active variant (layout.repr.common).
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub storage: Option<Tm>,
    /// A register's type (`asm.reg`): in asm code a value is in the
    /// register that its first type argument names.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub in_register: bool,
    /// The type of an instruction's operand in memory (`core.asm.mem`): a
    /// union of nothing and of a value of its one type parameter.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub in_memory: bool,
    /// The type of a declared tag, an integer (`layout.repr.tag`): a
    /// value is a struct of C of the tag and a union of the payloads. Any other
    /// enum has a tag of the compiler's choice, or none.
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub tag: Option<Ty>,
    /// The tag bit patterns in variant order. Empty for a compiler-chosen tag.
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub tag_values: Vec<u64>,
    /// Declared `Phantom` (`types.class.phantom`): no runtime
    /// representation. It has at most one variant, and every payload is
    /// Phantom (`core.check.phantom`).
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub phantom: bool,
}

impl EnumDecl {
    /// `foreign.result`: an enum of two variants, each of which holds nothing
    /// or one value of a type parameter, such as `Option` and `Result`. Without
    /// cleanup of its own, nothing is lost when its parts go into a struct of
    /// C: a derived `drop` only ends the parts.
    pub fn is_tagged(&self) -> bool {
        !self.union
            && self.tag.is_none()
            && !self.linear
            && (self.drop.is_none() || self.derived_drop)
            && self.variants.len() == 2
            && self.variants.iter().all(|(_, held)| match &held[..] {
                [] => true,
                [Ty::Param { name }] => self.type_params.iter().any(|p| &p.name == name),
                _ => false,
            })
    }
}

/// A struct; a field's type may mention the type parameters and indices.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct StructDecl {
    /// Its representation is fixed by the source (layout.repr.common).
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub fixed_layout: bool,
    /// The unique field with bytes of a transparent newtype (coerce.match).
    /// Classified before substitution, even for a zero-size instantiation.
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub coerce_field: Option<usize>,
    /// The parameters, type and logical, that it bounds `Closed`
    /// (`gen.any.closed`).
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub closed: Vec<String>,
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub c_abi: bool,
    /// The register the struct names (`asm.reg`).
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub register: Option<Register>,
    /// `Address`, which stands for an address as a number
    /// (`core.asm.addr`).
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub address: bool,
    pub name: String,
    pub type_params: Vec<TyParam>,
    /// Its logical parameters, each with its type over the type parameters
    /// and those before it.
    pub indices: Vec<(String, LogicalTy)>,
    /// The logical parameters whose types are propositions, which elaboration
    /// knows from the source: what tells an exact type nothing is a proof
    /// (`mach.type`).
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub proof_indices: Vec<String>,
    pub fields: Vec<(String, Ty)>,
    /// The fields whose types are propositions, which elaboration knows
    /// from the source: a proof field's snapshot is the proof
    /// (`types.logical.snapshot`).
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub proofs: Vec<String>,
    /// What its proof fields say of its numbers (`core.check.spare`).
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub conditions: Vec<conditions::Condition>,
    /// Declared with no cleanup of its own: not `!Discard`, and no `Drop`
    /// but a derived one. The struct is
    /// plain when this holds and every field is plain.
    pub plain: bool,
    /// Declared `!Discard`: an open place of it keeps an enclosing
    /// obligation until `destruct`.
    #[serde(default)]
    pub linear: bool,
    /// Declared `Copy` (`types.class.copy`). The struct is Copy when this
    /// holds and every field is Copy.
    #[serde(default)]
    pub copy: bool,
    /// The `drop` method of its `Drop` implementation
    /// (`core.check.drop-def`).
    #[serde(default)]
    pub drop: Option<String>,
    /// That implementation is derived: it only lets the parts go, so a value
    /// may be taken apart instead (`values.drop.derive`).
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub derived_drop: bool,
    /// Its structural model type (`core.syntax.terms`): the inductive type
    /// that elaboration declares for it, applied to those of its type
    /// parameters' logical variables (each `a`'s snapshot type `a` and
    /// model type `a::model`) that its fields' models mention. It is what
    /// its values are in a trait's logical members (`core.check.trait`).
    #[serde(default)]
    pub model: Option<Tm>,
    /// Its own model, from its `Model` implementation, which replaces the
    /// structural one wherever the struct is modeled
    /// (`types.logical.model.replace`).
    #[serde(default)]
    pub own: Option<OwnModel>,
    /// Declared `Phantom` (`types.class.phantom`): no runtime
    /// representation. Every field is Phantom (`core.check.phantom`).
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub phantom: bool,
    /// The module whose code sees the type and every field (`mod.vis.default`), when
    /// the type or a field is not visible everywhere: only a body of that module or
    /// of one of its descendants builds, unpacks or destructs the struct
    /// (`core.check.sealed`).
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub sealed: Option<String>,
    /// The type of an object that foreign code makes
    /// (`foreign.object.foreign`). Its fields are logical and only contracts
    /// read them. The last one, [`FOREIGN_REST`], stands for everything the
    /// declaration does not say, so that no two objects are proved equal
    /// (`foreign.object.fields`).
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub foreign: bool,
    /// Declared `#[repr(align(n))]` (`layout.repr.align`): its values are
    /// aligned to `n`, where that is a [`proverb_target::alignment`] and they would be
    /// aligned to less. A const parameter may stand for `n`.
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub align: Option<Len>,
    /// `Merged<A, B>` (`core.check.merged`): the sides are its two fields.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub merged: bool,
    /// The order of atomic steps that the struct is (`mach.atomic`), which
    /// has no type parameters, indices or fields.
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub order: Option<Order>,
    /// What the content of a cell is (`cell.primitive`), its type parameter:
    /// a value has the bytes of one and no field, so nothing in the logic
    /// tells its content. Only a trusted function builds one, opens it or
    /// reaches a part.
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub cell: Option<Ty>,
}

impl StructDecl {
    /// The types of what a value holds: its fields, and what a cell hides
    /// (`StructDecl.parts`). A question about size, cleanup, `Send` or
    /// ownership goes over these, and one about its snapshot over the
    /// fields alone.
    pub fn parts(&self) -> impl Iterator<Item = &Ty> + Clone {
        self.fields.iter().map(|f| &f.1).chain(&self.cell)
    }

    /// The fields of a value at run time: a cell's content is one
    /// (`StructDecl.stored`).
    pub fn stored(&self) -> impl Iterator<Item = (&str, &Ty)> {
        let fields = self.fields.iter().map(|(f, t)| (f.as_str(), t));
        fields.chain(self.cell.iter().map(|t| ("content", t)))
    }

    /// The logical parameters that are no proofs, as positions
    /// (`Kernel.valueArgs`).
    pub fn values(&self) -> Vec<usize> {
        let value = |i: &usize| !self.proof_indices.contains(&self.indices[*i].0);
        (0..self.indices.len()).filter(value).collect()
    }

    /// The number that the struct is declared aligned to, at the type
    /// arguments `types`, where it is known.
    pub fn align_number(&self, types: &[(Name, Ty)]) -> Option<u64> {
        match self.align.as_ref()?.subst(types) {
            Len::Lit { n } => Some(n),
            Len::Param { .. } => None,
        }
    }

    /// The alignment in bytes that the struct is declared with, at the type
    /// arguments `types`: that number if it is a
    /// [`proverb_target::alignment`]. No program is built with a value of
    /// the type if it is not.
    pub fn declared_align(&self, types: &[(Name, Ty)]) -> Option<u64> {
        self.align_number(types).and_then(proverb_target::alignment)
    }
}

impl StructDecl {
    /// `foreign.own.cross`: a sealed linear struct over a type that may stand
    /// for a foreign object, whose first field is a pointer to it and whose
    /// other fields are logical. Its module alone can say what holding one
    /// means, and the pointer is all of it that runs, so it crosses to foreign
    /// code as that pointer.
    pub fn owns_foreign(&self) -> bool {
        let ([param], [(_, Ty::Ptr { target }), rest @ ..]) =
            (&self.type_params[..], &self.fields[..])
        else {
            return false;
        };
        param.maybe_foreign
            && self.sealed.is_some()
            && self.linear
            && self.drop.is_none()
            && self.indices.is_empty()
            && matches!(&**target, Ty::Param { name } if *name == param.name)
            && rest.iter().all(|(_, t)| t.is_logical())
    }

    /// `foreign.own.cross`: a sealed struct that holds one value of its
    /// first type parameter where a pointer leads, such as std's `Box`. The
    /// pointer is its first field, and its other fields leave nothing that
    /// runs: they are logical, or of a type that `phantom` knows. So it crosses
    /// to foreign code as that pointer, and foreign code that gives one back
    /// gives what it was given (`foreign.caller`).
    pub fn owns_object(&self, phantom: impl Fn(&str) -> bool) -> bool {
        let ([param, ..], [(_, Ty::Ptr { target }), rest @ ..]) =
            (&self.type_params[..], &self.fields[..])
        else {
            return false;
        };
        !param.maybe_foreign
            && self.sealed.is_some()
            // what it holds is ended by name, or by the type's own `drop`, which
            // doesn't run on what foreign code is given (`values.drop.discharges`)
            && (self.linear || self.drop.is_some())
            && self.indices.is_empty()
            && matches!(&**target, Ty::Param { name } if *name == param.name)
            && rest.iter().all(|(_, t)| {
                t.is_logical() || matches!(t, Ty::Named { name, .. } if phantom(name))
            })
    }
}

/// The field of a foreign object that stands for what its declaration does
/// not say. No source name has this form.
pub const FOREIGN_REST: &str = "%rest";

/// A struct's own model: its model type, a term over the logical
/// variables of the struct's type parameters (each `a`'s snapshot type
/// `a`, model type `a::model` and model function `a::model_of`), and the
/// definition that reads a snapshot into it, which takes those variables in
/// the order of the parameters, then the variables `bounds` of the
/// parameters' bounds, which the snapshot's type may name, then the
/// snapshot.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OwnModel {
    pub ty: Tm,
    #[serde(rename = "fn")]
    pub r#fn: String,
    pub bounds: Vec<String>,
    /// The form of `ty` over the struct's type parameters
    /// (`core.type.logical`).
    #[serde(default, skip_serializing_if = "Form::omit")]
    pub form: Form,
}

/// A trait as the logic sees it: the family of the types of its logical
/// members and laws.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TraitDecl {
    /// Flags and bounds of the parameters after Self. Older inputs with
    /// names only describe ordinary, discardable, unbounded parameters.
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub param_decls: Vec<TyParam>,
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub marked_params: Vec<Name>,
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub marked_assocs: Vec<Name>,
    pub name: String,
    pub interface: Tm,
    /// The trait's type parameters after the receiver.
    #[serde(default)]
    pub params: Vec<Name>,
    /// The trait's logical indices, with their types, which may mention
    /// `Self` and `params` (`gen.trait.logical`). A member's signature and
    /// the supertraits may mention them by name; the interface leaves them
    /// out (`core.check.trait`).
    #[serde(default)]
    pub indices: Vec<(String, LogicalTy)>,
    /// Its associated types (`core.ty.assoc`).
    #[serde(default)]
    pub assocs: Vec<Name>,
    /// Associated types explicitly declared `?Discard` (`gen.assoc.discard`).
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub maybe_linear_assocs: Vec<Name>,
    /// Its `Self` is marked `?Send` (`types.class.send`): it may be
    /// implemented for types without `Send`.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub maybe_local: bool,
    /// Associated types marked `?Send`.
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub maybe_local_assocs: Vec<Name>,
    /// Those of `params` that are marked `?Discard`.
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub maybe_linear_params: Vec<Name>,
    /// Those of `params` that are marked `?Send`.
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub maybe_local_params: Vec<Name>,
    /// Associated types declared `Copy` (`gen.assoc.copy`).
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub copy_assocs: Vec<Name>,
    /// Associated types that stand for permissions that a member borrows, so
    /// an implementation may define one as a `Merged`
    /// (`gen.trait.perm.modes`). A place of one is only lent
    /// (`core.check.merged`).
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub lent_assocs: Vec<Name>,
    /// Bounds required of an associated type, over Self and the trait parameters.
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub assoc_bounds: Vec<(Name, Bound)>,
    /// The logical parameters of an associated type that takes them
    /// (`gen.assoc`: `type Inside<k: Key>`), with their types, written over
    /// `Self` and the trait's parameters as a member's signature is.
    #[serde(default)]
    pub assoc_params: Vec<(Name, Vec<(String, Ty)>)>,
    /// `trait I: I' + ..`: its supertraits, which every implementer also
    /// implements and every bound `a: I` brings (`core.check.trait`).
    #[serde(default)]
    pub supers: Vec<Bound>,
    /// The supertraits whose dictionaries its interface takes after its
    /// associated types, over `Self` and the trait's parameters, each after
    /// the supertraits it lists itself: a logical member's type may name a
    /// supertrait's members through them (`core.check.trait`).
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub super_dicts: Vec<Bound>,
    /// Its runtime members, the receiver written as the type parameter
    /// `Self` (`core.syntax.decls`).
    #[serde(default)]
    pub members: Vec<(Name, FnSig)>,
    /// For a member with a default body, the function that is its body: it
    /// takes `Self: I` and the trait's parameters first, then the member's
    /// own; an implementation that names no function for the member uses
    /// it at its receiver and arguments (`core.check.trait`).
    #[serde(default)]
    pub defaults: Vec<(Name, Name)>,
}

/// An implementation: the term it gives for the trait's family at the type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Impl {
    /// The parameters, type and logical, that it bounds `Closed`
    /// (`gen.any.closed`).
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub closed: Vec<String>,
    /// Evidence of the bounds of the trait's arguments, in parameter order.
    #[serde(default, skip_serializing_if = "terms::omit_empty")]
    pub argument_evidence: Vec<Ev>,
    /// Its name, by which evidence names it (`core.check.evidence`):
    /// unique in the program.
    #[serde(default)]
    pub name: String,
    /// `impl<a..>`: the parameters its receiver and arguments are written
    /// in. Each occurs in the receiver or an argument, and each of its
    /// functions takes them first, by these names (`core.syntax.decls`).
    #[serde(default)]
    pub type_params: Vec<TyParam>,
    /// `impl<..; i..>`: its logical indices, with their types, after its
    /// type parameters. Each occurs as an index of the receiver, of an
    /// argument or of the trait (`core.check.trait`); each of its functions
    /// takes them first among its logical parameters.
    #[serde(default)]
    pub indices: Vec<(String, LogicalTy)>,
    pub ty: Ty,
    pub r#trait: String,
    pub witness: Tm,
    /// The trait's arguments after the receiver.
    #[serde(default)]
    pub args: Vec<Ty>,
    /// The trait's logical indices.
    #[serde(default)]
    pub trait_indices: Vec<Tm>,
    /// The associated types it gives.
    #[serde(default)]
    pub assoc_tys: Vec<(Name, Ty)>,
    /// For an associated type with logical parameters, the names its
    /// definition binds them to (`type Inside<k: Lifetime> = Ref<k, T>`).
    #[serde(default)]
    pub assoc_binders: Vec<(Name, Vec<String>)>,
    /// The function it names for each runtime member.
    #[serde(default)]
    pub members: Vec<(Name, Name)>,
    /// The evidence that its receiver meets each supertrait of its trait,
    /// in the trait's order, at its head and under its own parameters and
    /// bounds (`core.check.evidence`).
    #[serde(default)]
    pub supers: Vec<Ev>,
    /// For each associated type it gives, the evidence that its definition
    /// meets each bound the trait declares on it, in the trait's order
    /// (`core.check.evidence`).
    #[serde(default)]
    pub assoc_evidence: Vec<(Name, Vec<Ev>)>,
    /// For each member it gives its own function in place of a default that
    /// asks more of an associated type: for each hidden type parameter of
    /// the member, fixed to a projection whose receiver does not meet its
    /// trait by this implementation or by a bound of the member, the
    /// evidence by which the receiver does. The function's signature is
    /// compared at the types these give. One left out leaves its projection
    /// as written (`core.check.evidence`).
    #[serde(default)]
    pub member_evidence: Vec<(String, Vec<(String, Ev)>)>,
}

/// The kernel's prelude as the Lean model exports it
/// (`litmus-chapter13/prelude.json`): what every program is checked after
/// (`Program::after`).
pub fn prelude() -> &'static Program {
    &prelude_parts().0
}

type Prelude = (Program, std::sync::Arc<proverb_store::terms::Store>);
static CHECKED: std::sync::OnceLock<()> = std::sync::OnceLock::new();

/// The embedded prelude as it is read, before its check. The check itself
/// looks definitions up here (`prelude::defines_list_operation`), which
/// therefore must not wait for [`prelude`].
pub(crate) fn read_prelude() -> &'static Prelude {
    static READ: std::sync::OnceLock<Prelude> = std::sync::OnceLock::new();
    READ.get_or_init(|| {
        let mut st = proverb_store::terms::Store::new();
        let mut program: Program = terms::with_store(&mut st, || {
            serde_json::from_str(include_str!("../../../../litmus-chapter13/prelude.json"))
        })
        .expect("the exported prelude reads as a program");
        program.inductives.freeze();
        program.definitions.freeze();
        (program, std::sync::Arc::new(st))
    })
}

/// Read and check the embedded terms once. A private store for the
/// admission keeps the term numbering of the exported program intact.
fn prelude_parts() -> &'static Prelude {
    let parts = read_prelude();
    CHECKED.get_or_init(|| {
        let mut scratch = proverb_store::terms::Store::over_sealed(parts.1.clone());
        kernel::check_prelude(&mut scratch, &parts.0).expect("the exported prelude checks");
    });
    parts
}

/// The store of the prelude's terms, sealed.
pub fn prelude_store() -> &'static std::sync::Arc<proverb_store::terms::Store> {
    &prelude_parts().1
}

/// A store for a program checked after the prelude: the prelude's terms
/// are its base, so the prelude's ids mean the same in it.
pub fn new_store() -> proverb_store::terms::Store {
    proverb_store::terms::Store::over_sealed(prelude_parts().1.clone())
}

/// A program, without the kernel's own prelude (`Kernel.Exported`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Program {
    /// Width in bits. Headerless legacy inputs use the 64-bit model.
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub pointer_width: Option<u32>,
    /// How the target aligns scalars (`Kernel.ScalarAlign`).
    #[serde(default, skip_serializing_if = "terms::omit_natural")]
    pub scalar_align: proverb_target::ScalarAlign,
    /// Omitted on the original little-endian targets.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub big_endian: bool,
    /// The logical inductive types (RFC 0031), admitted before the
    /// definitions.
    #[serde(default)]
    pub inductives: LayeredVec<crate::proof_kernel::Inductive>,
    pub definitions: crate::proof_kernel::Definitions,
    /// The snapshot types of the structs, enums and unions that have one
    /// (`Kernel.Program.snaps`). `inductives` and `definitions` have what the
    /// proof kernel admits for each ([`snaps::SnapDecl`]). A stored library
    /// has them. A portable program is written without, since they follow
    /// from its declarations ([`Program::without_snapshots`]).
    #[serde(default, skip_serializing_if = "terms::omit_derived")]
    pub snaps: LayeredVec<snaps::SnapDecl>,
    pub structs: LayeredVec<StructDecl>,
    pub enums: LayeredVec<EnumDecl>,
    pub traits: LayeredVec<TraitDecl>,
    pub impls: LayeredVec<Impl>,
    pub fns: Signatures,
    /// Erased functions that must have a body; they call each other with
    /// no cycle (`fn.erase.body`).
    pub erased_fns: LayeredVec<(String, (FnSig, Option<Stmt>))>,
    pub bodies: Bodies,
    #[serde(default)]
    pub statics: LayeredVec<StaticDecl>,
    /// The standard library's declarations bound to the prelude's by
    /// language item (`Kernel.Program.bound`, `core.check.bound`): each
    /// prelude declaration's name, with the library's declaration of it as
    /// elaboration lowered it.
    #[serde(default)]
    pub bound: LayeredVec<(String, BoundDecl)>,
    /// The prelude's inductive types no program builds or takes apart
    /// (`Kernel.Program.reserved`, `core.check.reserved`): their
    /// constructors and recursor may not be named.
    #[serde(default)]
    pub reserved: LayeredVec<String>,
    /// The definitions of the `open` logic fns, which proof search reads
    /// through their bodies (`logic.fn.open`). Core trusts none of it: a
    /// proof that relies on a body converts by the definition. A stored
    /// library has it, and a portable program is written without.
    #[serde(default, skip_serializing_if = "terms::omit_derived")]
    pub open: LayeredVec<String>,
    /// The trait that is `std`'s language item `scope` (`core.check.enter`),
    /// if the program has it.
    #[serde(default)]
    pub scope_trait: Option<String>,
    /// The trait that is `std`'s language item `scope_mut`: a scope entered
    /// through an exclusive hold (`core.check.enter`), if the program has it.
    #[serde(default)]
    pub scope_trait_mut: Option<String>,
    /// The traits that are `std`'s language items `during` and
    /// `during_mut`: scopes entered for a key that already exists
    /// (`core.check.enter.key`), if the program has them.
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub during_trait: Option<String>,
    #[serde(default, skip_serializing_if = "terms::omit_none")]
    pub during_trait_mut: Option<String>,
    /// The struct that is `std`'s language item `one_thread`: a type that
    /// reaches it has no `Send` (`types.class.send`).
    #[serde(default)]
    pub one_thread: Option<String>,
}

/// A library declaration bound to the prelude's of the same name
/// (`Kernel.BoundDecl`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum BoundDecl {
    Inductive { d: crate::proof_kernel::Inductive },
    Trait { d: Box<TraitDecl> },
}

/// `static X: T = c` or `static mut X: T = c` (`core.syntax.programs`): its
/// initializer is data. A string literal is a static of type `str`
/// with no name in the source (`Kernel.StaticDecl`).
///
/// The type of a `static mut` is the one of its place, a `StaticMut<T>`
/// ([`kernel::Kernel::static_mut_of`]), and its initializer is of type `T`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct StaticDecl {
    pub name: String,
    pub ty: Ty,
    pub init: Datum,
    #[serde(default)]
    pub mutable: bool,
    /// `static X: T = c` where `T` holds a cell (`static.shared`): its value
    /// may change while it is lent with `&`. Only the function that gives its
    /// place names it ([`MemOp::SharedStatic`]), and no proof knows its value.
    #[serde(default, skip_serializing_if = "terms::omit_false")]
    pub shared: bool,
}

impl Program {
    /// The program with the holes and current values of each body written
    /// in as `fills` resolves them (`elab.hole`).
    pub fn filled(mut self, st: &mut proverb_store::terms::Store, fills: &Fills) -> Program {
        if fills.is_empty() {
            return self;
        }
        // Resolve before mutation so a library prefix stays shared when
        // every requested body belongs to the client.
        let functions = functions::Functions::new(&self);
        let writes: Vec<_> = fills
            .iter()
            .filter_map(|(n, fs)| Some((functions.get(n)?.body?.0, fs)))
            .collect();
        drop(functions);
        let snaps = self.snaps.clone();
        for (slot, fs) in writes {
            slot.edit(&mut self, |body| body.fill(st, &snaps, fs));
        }
        self
    }

    /// The program with its bodies' terms and logical types taken out,
    /// as a checked library is stored (`proverb std build`): its bodies
    /// are checked once, then only erasure reads them, which ignores
    /// every term. Each term becomes the constant `$erased`, which no
    /// check accepts, so a body read as unchecked is refused.
    pub fn without_body_terms(mut self, st: &mut proverb_store::terms::Store) -> Program {
        struct Erased(Tm);
        impl fill::Map for Erased {
            fn tm(&mut self, _: Tm) -> Tm {
                self.0
            }
            fn lty(&mut self, _: &LogicalTy) -> LogicalTy {
                LogicalTy::None
            }
        }
        let mut m = Erased(terms::mk::c(st, "$erased", &[]));
        self.edit_bodies(|_, body| body.map(&mut m));
        self
    }

    /// The program as a checked library is stored: its bodies without
    /// their terms ([`Program::without_body_terms`]) and each proof among
    /// its definitions as its statement alone, opaque with no value. A
    /// build checks its own program after it with those definitions taken
    /// as checked (`check::check_program_over`). `logic` is what this
    /// program was admitted to (`check::check_and_fill_library`).
    pub fn stored_library(
        self,
        st: &mut proverb_store::terms::Store,
        mut logic: crate::proof_kernel::CheckedLogicEnv,
    ) -> Result<Program, String> {
        let mut out = self.without_body_terms(st);
        logic.with_store(st, |env| {
            let mut defs = std::mem::take(&mut out.definitions).into_vec();
            for d in &mut defs {
                if env.is_proof(d)? {
                    d.value = crate::proof_kernel::Term::Sort { level: 0.into() }.into();
                    d.opaque_body = true;
                }
            }
            out.definitions = defs.into();
            Ok::<(), String>(())
        })?;
        Ok(out)
    }

    /// The program's own declarations ([`Self::declarations_after`] a
    /// library whose last definition is `last`) without what follows from
    /// them: its snapshot types, with the kernel's declarations for each.
    /// [`Self::complete_after`] adds them again.
    pub fn without_snapshots(mut self, last: Option<&str>) -> Program {
        let names: std::collections::HashSet<String> = std::mem::take(self.snaps.make_mut())
            .into_iter()
            .map(|d| d.name)
            .collect();
        let derived = |c: &str| snaps::owner(c).is_some_and(|n| names.contains(n));
        // An inductive type placed after a definition that goes is placed
        // after the last one before it that stays.
        let mut stays = last.map(str::to_owned);
        let mut moved = std::collections::HashMap::new();
        self.definitions.retain(|d| {
            let own = !derived(&d.name);
            if own {
                stays = Some(d.name.clone());
            } else {
                moved.insert(d.name.clone(), stays.clone());
            }
            own
        });
        let mut inductives = std::mem::take(self.inductives.make_mut());
        inductives.retain(|i| !derived(&i.name));
        for i in &mut inductives {
            if let Some(to) = i.after.as_ref().and_then(|a| moved.get(a)) {
                i.after = to.clone();
            }
        }
        self.inductives = inductives.into();
        self
    }

    /// Export only the program's own declarations. The consumer
    /// reconstructs the exact checked prefix from the toolchain.
    pub fn declarations_after(self, base: &Program) -> Option<Program> {
        if !self.extends_library(base) {
            return None;
        }
        Some(Program {
            pointer_width: self.pointer_width,
            scalar_align: self.scalar_align,
            big_endian: self.big_endian,
            inductives: self.inductives.into_suffix(base.inductives.len()).collect(),
            definitions: self.definitions.suffix(base.definitions.len()),
            snaps: self.snaps.into_suffix(base.snaps.len()).collect(),
            structs: self.structs.into_suffix(base.structs.len()).collect(),
            enums: self.enums.into_suffix(base.enums.len()).collect(),
            traits: self.traits.into_suffix(base.traits.len()).collect(),
            impls: self.impls.into_suffix(base.impls.len()).collect(),
            fns: self.fns.suffix(base.fns.len()),
            erased_fns: self.erased_fns.into_suffix(base.erased_fns.len()).collect(),
            bodies: self.bodies.suffix(base.bodies.len()),
            statics: self.statics.into_suffix(base.statics.len()).collect(),
            bound: self.bound.into_suffix(base.bound.len()).collect(),
            reserved: self.reserved.into_suffix(base.reserved.len()).collect(),
            open: self.open.into_suffix(base.open.len()).collect(),
            // each scope item is declared once, in the library or the program
            scope_trait: self
                .scope_trait
                .filter(|i| base.scope_trait.as_ref() != Some(i)),
            scope_trait_mut: self
                .scope_trait_mut
                .filter(|i| base.scope_trait_mut.as_ref() != Some(i)),
            during_trait: self
                .during_trait
                .filter(|i| base.during_trait.as_ref() != Some(i)),
            during_trait_mut: self
                .during_trait_mut
                .filter(|i| base.during_trait_mut.as_ref() != Some(i)),
            one_thread: self
                .one_thread
                .filter(|i| base.one_thread.as_ref() != Some(i)),
        })
    }

    /// The same program, all of it shared by its clones and by the
    /// programs after it ([`crate::layered`]).
    pub fn freeze(&mut self) {
        self.inductives.freeze();
        self.definitions.freeze();
        self.snaps.freeze();
        self.structs.freeze();
        self.enums.freeze();
        self.traits.freeze();
        self.impls.freeze();
        self.fns.freeze();
        self.erased_fns.freeze();
        self.bodies.freeze();
        self.statics.freeze();
    }

    /// Make a copy of the program, and a comparison with one, cost only
    /// what differs: its own declarations move to shared pages, and the
    /// library's stay as they are.
    pub fn share_clients(&mut self) {
        let Program {
            pointer_width: _,
            scalar_align: _,
            big_endian: _,
            inductives,
            definitions,
            snaps,
            structs,
            enums,
            traits,
            impls,
            fns,
            erased_fns,
            bodies,
            statics,
            bound,
            reserved,
            open,
            scope_trait: _,
            scope_trait_mut: _,
            during_trait: _,
            during_trait_mut: _,
            one_thread: _,
        } = self;
        inductives.share_clients();
        definitions.share_clients();
        snaps.share_clients();
        structs.share_clients();
        enums.share_clients();
        traits.share_clients();
        impls.share_clients();
        fns.share_clients();
        erased_fns.share_clients();
        bodies.share_clients();
        statics.share_clients();
        bound.share_clients();
        reserved.share_clients();
        open.share_clients();
    }

    /// Every declaration retained from a checked library, in order.
    /// Test before deriving any local declarations or skipping checks.
    pub(super) fn extends_library(&self, base: &Program) -> bool {
        let keeps = |mine: &Option<String>, base: &Option<String>| base.is_none() || mine == base;
        let extends = || {
            // a base that names no width, as the prelude, is for every target
            (base.pointer_width.is_none()
                || (self.pointer_width == base.pointer_width
                    && self.scalar_align == base.scalar_align
                    && self.big_endian == base.big_endian))
                && keeps(&self.scope_trait, &base.scope_trait)
                && keeps(&self.scope_trait_mut, &base.scope_trait_mut)
                && keeps(&self.during_trait, &base.during_trait)
                && keeps(&self.during_trait_mut, &base.during_trait_mut)
                && keeps(&self.one_thread, &base.one_thread)
                && self.inductives.starts_with(&base.inductives)
                && self.definitions.starts_with(&base.definitions)
                && self.snaps.starts_with(&base.snaps)
                && self.structs.starts_with(&base.structs)
                && self.enums.starts_with(&base.enums)
                && self.traits.starts_with(&base.traits)
                && self.impls.starts_with(&base.impls)
                && self.fns.starts_with(&base.fns)
                && self.erased_fns.starts_with(&base.erased_fns)
                && self.bodies.starts_with(&base.bodies)
                && self.statics.starts_with(&base.statics)
                && self.bound.starts_with(&base.bound)
                && self.reserved.starts_with(&base.reserved)
                && self.open.starts_with(&base.open)
        };
        exactly(extends)
    }

    pub fn linked_after(mut self, library: &Program) -> Program {
        let fns: std::collections::HashSet<&str> =
            library.fns.names().map(String::as_str).collect();
        let inductives: std::collections::HashSet<&str> =
            library.inductives.iter().map(|i| i.name.as_str()).collect();
        self.fns.retain(|(n, _)| !fns.contains(n.as_str()));
        self.inductives
            .retain(|i| !inductives.contains(i.name.as_str()));
        self.after(library)
    }

    /// The program after `prelude`: its declarations follow the
    /// prelude's, which are shared, not copied, when the prelude is frozen
    /// ([`Program::freeze`]).
    pub fn after(self, prelude: &Program) -> Program {
        Program {
            pointer_width: self.pointer_width.or(prelude.pointer_width),
            scalar_align: self.scalar_align,
            big_endian: self.big_endian,
            inductives: self.inductives.after(&prelude.inductives),
            definitions: self.definitions.after(&prelude.definitions),
            snaps: self.snaps.after(&prelude.snaps),
            structs: self.structs.after(&prelude.structs),
            enums: self.enums.after(&prelude.enums),
            traits: self.traits.after(&prelude.traits),
            impls: self.impls.after(&prelude.impls),
            fns: self.fns.after(&prelude.fns),
            erased_fns: self.erased_fns.after(&prelude.erased_fns),
            bodies: self.bodies.after(&prelude.bodies),
            statics: self.statics.after(&prelude.statics),
            bound: self.bound.after(&prelude.bound),
            reserved: self.reserved.after(&prelude.reserved),
            open: self.open.after(&prelude.open),
            // each scope item is declared once, in the prelude or the program
            scope_trait: self.scope_trait.or_else(|| prelude.scope_trait.clone()),
            scope_trait_mut: self
                .scope_trait_mut
                .or_else(|| prelude.scope_trait_mut.clone()),
            during_trait: self.during_trait.or_else(|| prelude.during_trait.clone()),
            during_trait_mut: self
                .during_trait_mut
                .or_else(|| prelude.during_trait_mut.clone()),
            one_thread: self.one_thread.or_else(|| prelude.one_thread.clone()),
        }
    }
}

impl Program {
    /// [`Self::after`] for a program that nothing has elaborated, such as
    /// one read from the Lean model's export, which leaves out what follows
    /// from the declarations: with the snapshot types of its structs and
    /// enums ([`snaps::with_snapshots`]).
    pub fn complete_after(
        self,
        st: &mut proverb_store::terms::Store,
        prelude: &Program,
    ) -> Program {
        snaps::with_snapshots(st, &self.after(prelude), prelude)
    }
}

/// One program of a corpus, with the model's verdict and, for a rejection,
/// its message (`Kernel.Fixture`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Fixture {
    pub name: String,
    pub accept: bool,
    pub error: Option<error::CoreError>,
    pub program: Program,
    /// For a program elaboration fills in (`elab.hole`): what each hole
    /// and current value resolves to, by function and id. The verdict is
    /// then the fill's.
    #[serde(default)]
    pub fills: Option<Fills>,
}

/// What each hole and current value resolves to (`elab.hole`): by
/// function, each id with its term.
pub type Fills = Vec<(String, Vec<(u32, Tm)>)>;

impl Fixture {
    /// The fixture's program after `prelude`, with what its fill resolves
    /// written in: the program a later stage receives.
    pub fn whole(self, st: &mut proverb_store::terms::Store, prelude: &Program) -> Program {
        let p = self.program.complete_after(st, prelude);
        match &self.fills {
            Some(fs) => p.filled(st, fs),
            None => p,
        }
    }
}

/// An `i128` as a decimal string in JSON.
/// A mathematical integer in the range of the integer types, from
/// `-2^127` to `2^128 - 1`: a sign and a magnitude. It is written as a
/// decimal string, so a value beyond 64 bits survives a reader that holds
/// JSON numbers as floats.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Integer {
    negative: bool,
    magnitude: u128,
}

impl Integer {
    /// `-magnitude` if `negative`, else `magnitude`; `None` below `-2^127`.
    pub fn new(negative: bool, magnitude: u128) -> Option<Integer> {
        if negative && magnitude > 1u128 << 127 {
            return None;
        }
        Some(Integer {
            negative: negative && magnitude != 0,
            magnitude,
        })
    }

    pub fn is_negative(self) -> bool {
        self.negative
    }

    /// The absolute value.
    pub fn magnitude(self) -> u128 {
        self.magnitude
    }

    pub fn to_i128(self) -> Option<i128> {
        if self.negative {
            0i128.checked_sub_unsigned(self.magnitude)
        } else {
            i128::try_from(self.magnitude).ok()
        }
    }

    pub fn to_u128(self) -> Option<u128> {
        (!self.negative).then_some(self.magnitude)
    }

    /// The two's complement bits of the value in `width` bits.
    pub fn bits(self, width: u32) -> u128 {
        let v = if self.negative {
            self.magnitude.wrapping_neg()
        } else {
            self.magnitude
        };
        if width >= 128 {
            v
        } else {
            v & ((1u128 << width) - 1)
        }
    }

    /// Whether the value is in the range of the integer type.
    pub fn fits(self, width: u32, signed: bool) -> bool {
        match (signed, width) {
            (_, 0) => self.magnitude == 0,
            (false, w) => !self.negative && (w >= 128 || self.magnitude < 1u128 << w),
            (true, w) if w > 128 => true,
            (true, w) => {
                let half = 1u128 << (w - 1);
                if self.negative {
                    self.magnitude <= half
                } else {
                    self.magnitude < half
                }
            }
        }
    }
}

impl From<i128> for Integer {
    fn from(v: i128) -> Integer {
        Integer {
            negative: v < 0,
            magnitude: v.unsigned_abs(),
        }
    }
}

impl From<u128> for Integer {
    fn from(v: u128) -> Integer {
        Integer {
            negative: false,
            magnitude: v,
        }
    }
}

impl std::fmt::Display for Integer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.negative {
            write!(f, "-")?;
        }
        write!(f, "{}", self.magnitude)
    }
}

impl std::str::FromStr for Integer {
    type Err = String;

    fn from_str(text: &str) -> Result<Integer, String> {
        let (negative, digits) = match text.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, text),
        };
        let magnitude = digits.parse::<u128>().map_err(|e| format!("{text}: {e}"))?;
        Integer::new(negative, magnitude).ok_or_else(|| format!("{text}: below -2^127"))
    }
}

impl Serialize for Integer {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for Integer {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Integer, D::Error> {
        let text = String::deserialize(d)?;
        text.parse().map_err(serde::de::Error::custom)
    }
}

pub mod any;
pub mod asm;
pub mod check;
pub mod coerce;
mod common;
pub mod conditions;
mod consts;
pub mod context;
pub mod erase;
pub mod error;
pub mod exact;
pub mod fill;
pub mod followed;
mod foreign;
pub mod form;
pub mod founded;
mod functions;
pub use functions::Functions;
mod idle;
pub mod ids;
pub mod kernel;
pub mod layout;
mod levels;
pub use levels::instantiate as instantiate_levels;
pub mod lookup;
pub mod lower;
pub mod mentions;
mod names;
mod naming;
mod overlap;
pub mod print;
pub mod protection;
mod retyped;
mod send;
pub mod snaps;
pub mod terms;
pub mod tree;
pub mod typeid;

#[cfg(test)]
mod tests;
