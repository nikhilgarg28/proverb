//! The typed tree of one declaration: what type checking hands to
//! elaboration, and what the Lean elaboration model reads
//! (`lean/Reference/Typed.lean`), so that elaboration is tested alone.
//!
//! The tree is self-contained. Types live in the declaration's own type
//! table and nodes refer to them by [`TyId`]; terms that types mention (the
//! indices of a type) live in its term table, by [`TermId`]; item paths in
//! its path table, by [`PathId`]. Other declarations are named by their
//! canonical path, never by a number of another table. A declaration that
//! uses a form type checking does not cover yet gets no tree. Tables are filled in
//! first-use order, so the tree of a declaration is the same bytes whatever
//! the number of threads.
//!
//! Nothing is left for elaboration to infer: every implicit step of the
//! source is a node (a move or a copy, an automatic borrow or dereference,
//! a method or an operator as a call with the implementation chosen for
//! each bound). Every node keeps its syntax node id, so a diagnostic or a
//! core error maps back to its span.

pub use proverb_intern::Name;
use serde::{Deserialize, Serialize};

/// The index of a canonical item path in [`TypedDecl::paths`]: a path such
/// as `std::option::Option`, `app::Point::norm`, or `std::ops::Add::add`
/// for a trait member.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct PathId(pub u32);

/// The index of a type in [`TypedDecl::tys`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct TyId(pub u32);

/// The index of a term in [`TypedDecl::terms`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct TermId(pub u32);

/// The index of a local in [`FnDecl::locals`]: a runtime binding or a
/// logical one (a generic logical parameter, a quantifier's or a witness
/// pattern's binder, a `needs` or `gives` name, `result`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct LocalId(pub u32);

/// A syntax node of the declaration's file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct NodeId(pub u32);

/// One declaration with its tables. The crate holds no hash map, so the
/// serialized form is byte-identical from run to run.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypedDecl {
    /// The declaration's own path is `paths[path]`.
    pub path: PathId,
    pub paths: Vec<Name>,
    pub file: u32,
    /// The path of the module of the declaration's file, such as
    /// `std::perm`: where its body is, for sealing (`core.check.sealed`).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub module: String,
    pub node: NodeId,
    pub tys: Vec<Ty>,
    pub terms: Vec<Expr>,
    pub kind: DeclKind,
    /// The language item the declaration is (`#[attr(Lang { item: .. })]`,
    /// std only; RFC 0018).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lang: Option<String>,
    /// The language items among the declarations the tree names without
    /// a tree of their own to say so (`Share`, which the checker builds
    /// in): each path's item, std only.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub langs: Vec<(PathId, String)>,
    /// Direct body dependencies of explicit `unfold!` expressions, in
    /// first-use order. Only the expression itself licenses proof transport.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub opened_bodies: Vec<PathId>,
    /// The types whose sizes ([`ExprKind::Size`]) the tree names, in the
    /// order of their first use.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub sized: Vec<PathId>,
    /// For each instance in `tys` of a struct or enum whose type parameters
    /// have trait bounds, what meets each bound, in the order of the
    /// parameters and then of the bounds on each, where this declaration
    /// writes it (`core.check.instance`, `core.check.evidence`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_impls: Vec<(TyId, Vec<ImplRef>)>,
    /// How values end of each type here, or of a part of one, whose `drop`
    /// borrows or gives something (`values.drop.call`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub drops: Vec<DropOf>,
    /// The types with a `drop` that does not hold of them in this
    /// declaration (`values.drop.param`), which makes them linear.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub undropped: Vec<TyId>,
    /// What finds the proof at a node, in node order: at a [`ExprKind::Hole`]
    /// or [`ExprKind::Prove`] of `prove!(..) by s`, or a [`PrimProof::By`].
    /// `check` finds every proof whose node has no entry.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub strategies: Vec<(NodeId, Strategy)>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum DeclKind {
    /// A runtime function, method, trait member body or closure body.
    Fn(FnDecl),
    /// A `logic fn`: its body has the role of a term or a proposition.
    LogicFn(FnDecl),
    Static {
        ty: TyId,
        mutable: bool,
        /// its type holds a cell (`static.shared`)
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        shared: bool,
        init: Expr,
    },
    Struct(StructDecl),
    Enum(EnumDecl),
    Perm(PermDecl),
    Prop(PropDecl),
    Trait(TraitDecl),
    Impl(ImplDecl),
}

/// A declared proposition (`logic.prop.decl`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PropDecl {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_params: Vec<TyParam>,
    pub params: Vec<LogicalParam>,
    /// One local per parameter, in order, then those of the arms.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub locals: Vec<LocalDecl>,
    /// Its ways to be proved, in order. `None` for one declared with `;`
    /// (`logic.prop.opaque`), `prop Dead(k: Lifetime);`: it holds where a
    /// rule that gives it says so.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub arms: Option<Vec<PropArm>>,
}

/// `Via(middle: State) => { .. }`: a way to prove a proposition.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PropArm {
    pub name: String,
    pub witnesses: Vec<LocalId>,
    /// What its block binds before the condition.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub stmts: Vec<Stmt>,
    /// The operands of the `&&` that is its condition, in order, or the
    /// condition alone (`logic.prop.decl.parts`).
    pub parts: Vec<PropPart>,
}

/// A part of an arm's condition; `(h: c)` names its proof for the parts
/// after it.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PropPart {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<LocalId>,
    pub prop: Expr,
}

/// How a parameter or a borrow holds its place.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Mode {
    Val,
    Shr,
    Mut,
}

impl Mode {
    pub fn val() -> Self {
        Mode::Val
    }

    pub fn is_val(&self) -> bool {
        *self == Mode::Val
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TyParam {
    pub name: String,
    pub bounds: Vec<TraitRef>,
    pub default: Option<TyId>,
    /// `T: ?Discard`: a value of the parameter may have no drop.
    #[serde(default)]
    pub maybe_linear: bool,
    /// `T: ?Send`: a value of the parameter may have to stay on one thread.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub maybe_local: bool,
    /// `T: Copy`: a value of the parameter is copied, not moved.
    #[serde(default)]
    pub copy: bool,
    /// `T: Logical`, written or through a supertrait (`Charter`): a value
    /// of the parameter is a logical value (`types.logical`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub logical: bool,
    /// A function parameter requiring closed type arguments (`gen.any.closed`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub closed: bool,
    /// The parameter of std's `Foreign`, which may stand for a foreign object
    /// (`foreign.object.foreign`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub maybe_foreign: bool,
    /// `const N: usize`: its arguments are [`Ty::Const`]
    /// (`types.param.const`). It has no bounds and no class of its own.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub r#const: bool,
}

/// `Trait<T..>` as a bound or an implemented trait.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TraitRef {
    pub r#trait: PathId,
    pub args: Vec<TyId>,
    /// Its logical arguments, at the trait's opaque index parameters
    /// (`Tagged<a>`, `types.logical.opaque`): terms, outside selection.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub indices: Vec<TermId>,
    /// `Trait<.., N = U>`: each associated type the bound fixes, by name,
    /// in the order written.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bindings: Vec<(String, TyId)>,
}

/// A `where` predicate whose receiver is not a type parameter,
/// `ModelOf<Self>: Sum<ModelOf<Rhs>>`; a parameter's own bounds are on
/// its `TyParam`, and so are those on its model in a declaration of logic
/// alone, where the parameter stands for that model.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct WhereBound {
    pub ty: TyId,
    pub bound: TraitRef,
}

/// A logical parameter `y: A`, with an optional default.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LogicalParam {
    pub name: String,
    pub ty: TyId,
    pub default: Option<Expr>,
    /// Typed by an opaque index type (`k: Lifetime`), a type whose
    /// representation is private (`types.logical.opaque`): elaboration
    /// chooses how such an index is represented.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub opaque: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Param {
    pub local: LocalId,
    pub mode: Mode,
    pub ty: TyId,
}

/// An entry of `needs`: a proposition or a permission, with its mode.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Need {
    pub local: LocalId,
    pub mode: Mode,
    pub ty: TyId,
    /// A permission taken by `&mut` and given back at another type.
    pub after: Option<TyId>,
}

/// An entry of `gives`: a name and its type (a proposition or a
/// permission), which may mention the parameters, `result` and `final x`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Give {
    /// Accessor evidence mentioning a final place is bound when the
    /// caller releases the result, not when the accessor yields it.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub at_release: bool,
    pub local: LocalId,
    pub ty: TyId,
}

/// An entry that the block, `if`, `match` or `using` at `form` hands on
/// (`fn.contract.tail`): the local `local`, in scope where the form stands,
/// takes what each path through the form gives. A proof is taken at the end
/// of a form with branches, and `from` has one local for each branch that
/// reaches it: a call's, or that of a form that the branch ends in.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PassedOn {
    pub form: NodeId,
    pub local: LocalId,
    /// The local of the [`Give`] of the last call on each path.
    pub from: Vec<LocalId>,
}

#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct FnAttrs {
    /// Generated definition of a structural model comparison. This is
    /// provenance from derive expansion, never a source attribute.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub structural_comparison: bool,
    pub erased: bool,
    /// `#[attr(Erase)]`: an ordinary function whose calls are removed from
    /// the compiled program (`fn.erase`, RFC 0080). Unlike `erased`, its
    /// body is runtime code, checked as erasable.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub erase: bool,
    /// Source cleanup must check implicit calls too (const.fn).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub const_fn: bool,
    pub trusted: bool,
    pub c_abi: bool,
    /// The language item it is (`#[attr(Lang { item: .. })]`, std only).
    pub lang: Option<String>,
    /// A logical constant (`const.logical`): a logic fn with no
    /// parameters whose value logical code sees through, as a constant's.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub constant: bool,
    /// `#[instruction("..")]` of `foundation::arch` (`asm.instr`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub instruction: Option<Instruction>,
    /// `open logic fn` (`logic.fn.open`): proof search sees its body.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub open: bool,
}

/// An instruction of an architecture: the text the assembler reads, with
/// `{d}` where the operand `d` goes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Instruction {
    pub arch: String,
    pub text: String,
    /// The label that a jump goes to, by its name in the text (`asm.jump`).
    /// It is no parameter of the function here.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub jump: Option<String>,
}

/// A register of an architecture, by the assembler's name (`asm.reg`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Register {
    pub arch: String,
    pub name: String,
    /// A flag, which no instruction names as an operand.
    pub flag: bool,
}

/// The language items of the only functions that build a `Ref` or a `RefMut`
/// from its fields (`mod.std.trusted.checked`). Type checking holds every
/// other function to that.
pub const PROJECTIONS: [&str; 7] = [
    "lifetime.project_ref",
    "lifetime.project_mut",
    "lifetime.split_mut",
    "lifetime.view_shared",
    "lifetime.view_exclusive",
    "lifetime.cut_shared",
    "lifetime.cut_exclusive",
];

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LocalDecl {
    /// A Some binder with ?Discard is an obligation at the source level.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub opaque_linear: bool,
    pub name: String,
    pub ty: TyId,
    pub mutable: bool,
    pub node: NodeId,
}

/// What decides the proposition that a logic fn states.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Decidable {
    /// The decider written from the fn's body.
    Body,
    /// The one that `proof`, named at `node`, is about
    /// (`logic.decide.fn.proof`).
    By { proof: PathId, node: NodeId },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OpaqueUse {
    /// Public logical proposition, before erasing the caller's witnesses.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proposition: Option<TermId>,
    /// Positions of type arguments mentioning a hidden parameter. A call
    /// returning unit can still establish facts about these arguments.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub arguments: Vec<(usize, TyId)>,
    /// The same for the arguments of the implementation that a call of a
    /// trait member selects.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub implementation: Vec<(usize, TyId)>,
    /// The call reaches a trait member through a public bound of a hidden
    /// type. Its contract is the trait's, not the private implementation's.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub through_bound: bool,
    /// The source type, with a distinct parameter for each hidden type.
    /// The accompanying substitutions are used only when specializing proofs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub public: Option<(TyId, Vec<(String, TyId)>)>,
    pub by_move: bool,
    /// Product paths which must be consumed, even for plain representations.
    pub linear: Vec<Vec<String>>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FnDecl {
    /// Source ownership of opaque values, keyed by binding or expression.
    /// The lowered TyId alone describes only the representation.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub opaque: Vec<(NodeId, OpaqueUse)>,
    pub type_params: Vec<TyParam>,
    /// Its `where` predicates on types other than its parameters.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub wheres: Vec<WhereBound>,
    /// The generic logical group, each with its default (RFC 0027).
    pub generic: Vec<(LocalId, Option<Expr>)>,
    pub params: Vec<Param>,
    pub needs: Vec<Need>,
    /// The parameters taken by `&` or `&mut`, and the fields of them, whose
    /// pointer the signature names (`core.place.ptr.param`), in order.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub pointers: Vec<(LocalId, Vec<String>)>,
    /// The parameters of an instruction whose form its signature names, each
    /// with the type `Operand` (`core.asm.form`), in order.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub forms: Vec<(LocalId, TyId)>,
    pub ret: TyId,
    /// An accessor's result mode, `-> &T` or `-> &mut T` (`fn.accessor`):
    /// its body yields a place. `val` for every other function.
    #[serde(default = "Mode::val", skip_serializing_if = "Mode::is_val")]
    pub ret_mode: Mode,
    /// The mode of each component of a result that is a tuple of places,
    /// `-> (&mut A, &mut B)` (`fn.accessor.one`); `ret` is the tuple of
    /// their types. Empty for any other result.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ret_places: Vec<Mode>,
    /// The name of the result in `gives`, `-> (r: T)`.
    pub result: Option<LocalId>,
    /// The names of the result's parts, `-> (q: u32, rem: u32)`: the
    /// result is the tuple of them, and `gives` may name each one.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub result_parts: Vec<LocalId>,
    /// A trusted std fn's opaque logical results (`-> (key: Lifetime,
    /// reference: Ref<key, T>)`): binders the result's types and `gives`
    /// name, not parts of the result, each a local at its type.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub logical_results: Vec<LocalId>,
    pub gives: Vec<Give>,
    /// What the blocks and the forms with branches of the body hand on, in
    /// the order of the forms' nodes (`fn.contract.tail`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub passed_on: Vec<PassedOn>,
    /// A logic fn's measure, `#[decreases(e)]` (`logic.fn.total`): a
    /// `Nat` or `Int` over its parameters that each recursive call makes
    /// smaller.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decreases: Option<Expr>,
    /// `#[decidable]`, on a logic fn that returns `Prop`
    /// (`logic.decide.fn`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decidable: Option<Decidable>,
    pub attrs: FnAttrs,
    /// Every binding of the body, parameters first, in source order.
    pub locals: Vec<LocalDecl>,
    /// The `needs` entries and named proofs that the source never names
    /// (RFC 0050 U2): unused unless a proof that elaboration or the core
    /// checker finds uses one.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unwritten: Vec<LocalId>,
    pub body: Option<Block>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FieldDecl {
    pub name: String,
    pub ty: TyId,
    pub public: bool,
}

/// The fields `left` and `right` of a `Merged`, by names that no field of a
/// program has.
pub const LEFT_SIDE: &str = "%left";
pub const RIGHT_SIDE: &str = "%right";

/// The name of the field `field` of a `Merged` in a typed tree.
pub fn merged_side(field: &str) -> &str {
    match field {
        "left" => LEFT_SIDE,
        "right" => RIGHT_SIDE,
        _ => field,
    }
}

/// Whether an associated type of this name only says what a method borrows
/// (`gen.trait.perm.modes`), so that it can be an unsized type.
pub fn lent_assoc(name: &str) -> bool {
    matches!(name, "Needs" | "NeedsMut")
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct StructDecl {
    /// Its representation is fixed by the source (layout.repr.common).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub fixed_layout: bool,
    /// The field of a transparent declaration that can be projected
    /// by coerce.match, before checking visibility at the call site.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub coerce_field: Option<usize>,
    /// A checked, public empty constructor for missing contract entries.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub ambient: bool,
    #[serde(default)]
    pub c_abi: bool,
    /// `foundation::arch::Address` (`core.asm.addr`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub address: bool,
    /// The type of an object that foreign code makes
    /// (`foreign.object.foreign`): its fields are logical, and are not all
    /// there is to it.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub foreign_object: bool,
    /// `foundation::perm::Merged` (`perm.merged`): its two fields,
    /// [`LEFT_SIDE`] and [`RIGHT_SIDE`], may be one place.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub merged: bool,
    /// The type that this one, the content of a cell, holds
    /// (`cell.primitive`). It is written as a field, and is none here, since
    /// nothing but the operations on a cell may name it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cell: Option<TyId>,
    pub type_params: Vec<TyParam>,
    pub indices: Vec<LogicalParam>,
    pub fields: Vec<FieldDecl>,
    /// The struct itself at each integer type that meets the bounds of a type
    /// parameter, for each that is the type of a field beside a proof field
    /// (`core.check.spare`), with the position of that parameter.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub at_integers: Vec<(usize, TyId)>,
    /// Declared `struct Name(..)` (RFC 0025): fields `0`, `1`, ..
    pub tuple: bool,
    /// One local per index, in order, then, where a field's type names
    /// fields (`small: @(n < 100)`), one local per field, in order: the
    /// terms of the field types read them.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub locals: Vec<LocalDecl>,
    pub logical: bool,
    /// Declared `Copy`; a value is copied when its fields are `Copy` at
    /// its arguments.
    #[serde(default)]
    pub copy: bool,
    /// Declared `!Discard`: a value is never dropped implicitly.
    #[serde(default)]
    pub linear: bool,
    /// Implements `Drop`.
    #[serde(default)]
    pub drops: bool,
    /// The `drop` method of its `Drop` implementation.
    #[serde(default)]
    pub drop: Option<PathId>,
    /// That implementation is derived (`values.drop.derive`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub derived_drop: bool,
    /// Declared `Phantom` (`types.class.phantom`): no runtime
    /// representation.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub phantom: bool,
    /// The register it names (`asm.reg`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub register: Option<Register>,
    /// The module whose code sees every field, when some field is not
    /// visible everywhere (`mod.vis`, `perm.struct`): only there is the
    /// struct built, unpacked or taken apart.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sealed: Option<String>,
    /// The number of `#[repr(align(n))]` (`layout.repr.align`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub align: Option<LenKey>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EnumDecl {
    /// Calls to IntoBytes::bytes for payloads of a fixed union.
    /// The receiver identifies the field type. The witnesses use
    /// the same trait selection as an explicit call in this scope.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub byte_writers: Vec<Callee>,
    /// The visible, instantiated data fields of a fixed payload with
    /// no writer of its own. Arrays refer to the element type once.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub byte_fields: Vec<(TyId, Vec<FieldDecl>)>,
    /// Its representation is fixed by the source (layout.repr.common).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub fixed_layout: bool,
    pub type_params: Vec<TyParam>,
    pub variants: Vec<(String, Vec<FieldDecl>)>,
    /// The type of a declared tag (`layout.repr.tag`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tag: Option<IntTy>,
    /// The tag bit patterns in variant order. Empty for a compiler-chosen tag.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tag_values: Vec<u64>,
    pub logical: bool,
    /// Declared `Copy`, as for a struct.
    #[serde(default)]
    pub copy: bool,
    /// Declared `!Discard`, as for a struct.
    #[serde(default)]
    pub linear: bool,
    /// Implements `Drop`.
    #[serde(default)]
    pub drops: bool,
    /// The `drop` method of its `Drop` implementation.
    #[serde(default)]
    pub drop: Option<PathId>,
    /// That implementation is derived (`values.drop.derive`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub derived_drop: bool,
    /// Declared `union` (`types.union`): its tag is logical.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub union: bool,
    /// What the register its first type argument names holds (`asm.reg`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub in_register: bool,
    /// What a place in memory that an instruction writes holds
    /// (`asm.operand.memory`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub in_memory: bool,
    /// Declared `Phantom` (`types.class.phantom`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub phantom: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PermDecl {
    pub type_params: Vec<TyParam>,
    pub indices: Vec<LogicalParam>,
    /// None for an opaque permission, `perm Alive(k: Lifetime);`, which
    /// only trusted rules give.
    pub fields: Vec<FieldDecl>,
    /// Declared `!Discard` (`perm.linear`): it must be consumed.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub linear: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TraitDecl {
    /// Whether Self is Logical directly or through a supertrait.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub logical: bool,
    pub type_params: Vec<TyParam>,
    /// `trait T: ?Send`: a type that stays on one thread may implement it.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub maybe_local: bool,
    /// Its opaque index parameters (`trait Tagged<by: AllocId>`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub indices: Vec<LogicalParam>,
    /// One local per index, in order, which the terms of its types read.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub locals: Vec<LocalDecl>,
    /// Its `where` predicates on types other than its parameters.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub wheres: Vec<WhereBound>,
    pub supertraits: Vec<TraitRef>,
    pub assocs: Vec<String>,
    /// Members, by the path of their declaration.
    pub members: Vec<(String, PathId)>,
    /// The associated types declared with more than a name: indices,
    /// classes or bounds.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assoc_decls: Vec<AssocDecl>,
}

/// An associated type's declaration: `type Bound<p: Prop>: Copy;`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AssocDecl {
    pub name: String,
    /// Its logical parameters, by name, with their types.
    pub indices: Vec<(String, TyId)>,
    /// Declared `Copy`.
    pub copy: bool,
    /// Declared `?Discard`.
    pub maybe_linear: bool,
    /// Declared `?Send`.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub maybe_local: bool,
    /// Declared `Logical`: a value of it is a logical value
    /// (`types.logical`), as one of a parameter with that bound is.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub logical: bool,
    /// Its trait bounds; `Self::Name` is the receiver of each.
    pub bounds: Vec<TraitRef>,
}

/// An implementation's value of an associated type with indices,
/// `type Bound<p: Prop> = @p;`: the indices are locals of the value, after
/// the implementation's own.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AssocValue {
    pub name: String,
    pub indices: Vec<LocalId>,
    pub locals: Vec<LocalDecl>,
    pub value: TyId,
    /// What meets each bound the trait declares on it, as in
    /// [`ImplDecl::assoc_impls`], over the indices as the value is.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub met: Vec<TraitMet>,
}

/// A bound's trait and what meets it, none where that is structural.
pub type TraitMet = (PathId, Option<ImplRef>);

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ImplDecl {
    pub type_params: Vec<TyParam>,
    /// Its logical index parameters, `impl<k: Lifetime, T> Ref<k, T>`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub indices: Vec<LogicalParam>,
    /// One local per index, in order, which the terms of its types read.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub locals: Vec<LocalDecl>,
    /// Its `where` predicates on types other than its parameters.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub wheres: Vec<WhereBound>,
    /// What meets each `where` bound of the implemented trait (the
    /// trait's `wheres`, in order) at this implementation's type and
    /// arguments.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub where_impls: Vec<ImplRef>,
    /// Evidence for bounds on each type argument after Self.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub argument_impls: Vec<Vec<TraitMet>>,
    /// What meets each supertrait with logical members of the implemented
    /// trait, and with associated types where that trait has logical
    /// members, at this implementation's type and arguments, by the
    /// supertrait's path: the witness of an interface that takes its
    /// dictionary takes it too (`core.check.trait`). Those the trait
    /// declares come first, in its order; one trait may be there at
    /// several arguments.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub super_impls: Vec<(PathId, ImplRef)>,
    /// Each associated type of those supertraits at this implementation's
    /// type, by the supertrait's path and its name, where the implemented
    /// trait has logical members, which may name it. One with logical
    /// parameters is left out.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub super_types: Vec<(PathId, String, TyId)>,
    /// What meets each bound the implemented trait declares on each of its
    /// associated types without indices, at the type this implementation gives it: each
    /// such associated type with each bound's trait and evidence, in the
    /// trait's order, none where what meets it is structural (a permission
    /// class, say) and has no evidence (`core.check.evidence`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assoc_impls: Vec<(String, Vec<TraitMet>)>,
    /// For each member whose default asks more of an associated type and
    /// which this implementation gives its own function: what meets the
    /// trait of each projection a hidden type parameter `$whereN` of the
    /// member is fixed to, by N, where its receiver is not `Self`
    /// (`core.check.evidence`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub member_impls: Vec<(String, Vec<(u32, ImplRef)>)>,
    pub r#trait: Option<TraitRef>,
    /// For the byte classes, the instantiated unsized field of a
    /// transparent wrapper. It determines the receiver's byte count
    /// predicate, including through the trait's abstract Self.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub byte_tail: Option<TyId>,
    pub self_ty: TyId,
    pub assoc_tys: Vec<(String, TyId)>,
    pub members: Vec<(String, PathId)>,
    /// The values of the associated types with indices, and of those that
    /// have proofs, whose propositions name locals of their own.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assoc_values: Vec<AssocValue>,
}

/// What an expression is in the logic's eyes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Role {
    Runtime,
    Term,
    Prop,
    /// An expression whose type is `@P`.
    Proof,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Expr {
    pub node: NodeId,
    pub ty: TyId,
    pub role: Role,
    pub kind: ExprKind,
}

impl Expr {
    /// Whether this operand can require statements before the containing
    /// call or aggregate. Even a place can invoke an indexer or accessor.
    pub fn may_emit(&self) -> bool {
        match &self.kind {
            ExprKind::Lit(_) | ExprKind::FnItem(_) | ExprKind::Handle(_) => false,
            ExprKind::Use { place, .. } | ExprKind::Borrow { place, .. } => {
                // what a register holds is read where it is
                !matches!(place.kind, ExprKind::Local(_) | ExprKind::Held { .. })
            }
            _ => true,
        }
    }
}

/// `b.index(r, k).at(n)`: an address in registers (`asm.mem.address`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Address {
    /// What the base register holds.
    pub base: Expr,
    /// What another register holds, and the scale it counts in.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub index: Option<(Expr, u64)>,
    #[serde(default)]
    pub offset: i64,
}

/// An operand of an instruction that is memory at an address
/// (`asm.mem.address`). Indices in its place are terms.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Memory {
    pub address: Address,
    /// The use or the borrow of the place.
    pub operand: Expr,
}

/// A literal, typed after literal fallback.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Lit {
    /// A layout constant. Keep the original type, since its snapshot need
    /// not occupy the same bytes.
    Offset {
        record: TyId,
        field: String,
    },
    /// Decimal digits, so a literal of any width round-trips.
    Int(String),
    Float(String),
    Bool(bool),
    Char(u32),
    Str(String),
    Unit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum UseMode {
    Move,
    Copy,
}

/// The closed set of logical operators (chapter 5).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum LogicOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Neg,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// `===`
    StrictEq,
    /// `!==`
    StrictNe,
    And,
    Or,
    /// On a proposition, and on a `bool` (its negation, a `bool`).
    Not,
    Implies,
    Iff,
    /// `&`, `|`, `^` on `Nat` and `Int`: the set operations on their bits
    /// (`ops.trait.logic`)
    BitAnd,
    BitOr,
    BitXor,
    /// `a << n` is `a * pow2(n)`, `a >> n` the floor of `a / pow2(n)`
    Shl,
    Shr,
    /// `!a` on an `Int`: `-a - 1`
    Complement,
    /// The logical Nat shared by usize::BITS and isize::BITS (ops.by.prop).
    PointerWidth,
    /// The mathematical value of a bounded integer or the bits of a float snapshot.
    SnapshotValue,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Quantifier {
    Forall,
    Exists,
}

/// The implementation that meets one bound of a callee.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ImplRef {
    /// A declared implementation at these type arguments, with what
    /// meets each of its own bounds, in the order of [`Callee::impls`].
    Impl {
        path: PathId,
        args: Vec<TyId>,
        /// Its arguments at its opaque index parameters
        /// (`types.logical.opaque`), which `args` leaves out.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        indices: Vec<TermId>,
        impls: Vec<ImplRef>,
    },
    /// A bound in scope, or one it implies: the requirement as met, in the
    /// caller's terms (`T: Ord` met by `T: Ord`, or by a bound whose
    /// trait has `Ord` as a supertrait).
    Bound(TraitRef, TyId),
    /// The one the compiler provides: for a tuple (`gen.scope.tuple`), with
    /// what meets the trait at each component, or `Drop` of the one type in
    /// `elems`, which is `Discard` and has no `drop` of its own
    /// (`values.drop.discard`).
    Builtin {
        r#trait: PathId,
        elems: Vec<TyId>,
        impls: Vec<ImplRef>,
    },
}

/// What the compiler declares on a type about the size of its values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum SizeMember {
    /// `T::measure(s)`, of a type with no type parameters.
    Size,
    /// `T::measure_by(s, f1, ..)`, given the size of each type argument.
    By,
    /// The equation at a variant, by its position, or at the fields of a
    /// struct.
    Equation(u32),
}

/// The `drop` that ends a value of type `ty`, and what its contract asks
/// and gives there.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DropOf {
    pub ty: TyId,
    pub by: ImplRef,
    /// Borrowed by `&`.
    pub needs: TyId,
    /// Borrowed by `&mut`.
    pub needs_mut: TyId,
    pub gives: TyId,
}

/// A called function or trait member, with every argument the source left
/// implicit.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Callee {
    pub item: PathId,
    /// Permissions and explicitly bound step proofs by position in `gives`.
    /// Even an unnamed permission output introduces a new local.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub outputs: Vec<(usize, Give)>,
    pub types: Vec<TyId>,
    pub logical: Vec<Expr>,
    /// One per bound of the callee and of its trait: those of each type
    /// parameter together, as `TyParam::bounds` has them, then the others.
    pub impls: Vec<ImplRef>,
    /// Where a proof argument found a logical parameter as another term
    /// than the one that stands (`logic.call.infer.agree`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub agree: Vec<Agreement>,
}

/// A proof argument's own finding of a logical parameter: the argument is
/// moved to its parameter along `term === ` the standing value, a proof
/// the search finds (`logic.call.infer.agree`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Agreement {
    /// The argument, by its parameter's position among the callee's
    /// parameters (`self` not counted).
    pub param: u32,
    /// The parameter, by its position in `Callee::logical`.
    pub logical: u32,
    pub term: Expr,
}

/// The `Iterator` members a `for` loop proves its facts with, at the loop's
/// iterator (`gen.std.iter.within`): with `it₁` the iterator before the first
/// step and `it₀` at a step's call of `next`, the loop builds
/// `within(it₁, it₀)` by `within_start(it₁)` and then `within_step` after
/// each call, whose `gives` proves the step.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ForWithin {
    pub within: Callee,
    pub start: Callee,
    pub step: Callee,
    /// `for x # (st, w) in ..`: the step and `within(it₁, it₀)`, in the body
    /// and the `else` block, typed `@_` (their propositions are the loop's).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub st: Option<LocalId>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub w: Option<LocalId>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Capture {
    pub local: LocalId,
    pub mode: Mode,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Closure {
    /// The closure type's generated item (RFC 0024).
    pub ty: PathId,
    pub is_move: bool,
    pub captures: Vec<Capture>,
    pub params: Vec<Param>,
    pub body: Box<Expr>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Arm {
    pub pat: Pat,
    pub guard: Option<Expr>,
    pub body: Expr,
    /// `h: p =>` (`ops.match.named`): the local `h`, a proof that the
    /// scrutinee's model equals `p` read as a term, in the guard and body.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<LocalId>,
}

/// A link of an `if` or `while` condition (`ops.match.if-let`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Link {
    /// A Boolean expression: the chain goes on when it is true.
    Test(Expr),
    /// `let pat = value`: the chain goes on when the value matches.
    Let { pat: Pat, value: Expr },
    /// `(h: c)` (`logic.facts.flow.named`): a Boolean link, `h` proving
    /// it in the later links only; `h` is typed `Proof(t)`, `terms[t]`
    /// what the link states.
    Named { local: LocalId, test: Expr },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum PrimProof {
    Term(Box<Expr>),
    /// Found by the strategy at this node ([`TypedDecl::strategies`]).
    By(NodeId),
}

/// What finds a proof (`logic.prove.strategy`), other than `check` of
/// `std::proof`, which finds each that no entry of
/// [`TypedDecl::strategies`] is for.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Strategy {
    /// A generated reader's proof that a field fits its record. Never
    /// selected by a written hole or a source strategy.
    ReaderField,
    /// `std::proof::compute`, by itself.
    Compute,
    /// `std::proof::linear`, by itself.
    Linear,
    /// A logical value of type `Goal -> Option<Proof>`, run on the goal.
    Run(Box<Expr>),
}

/// A name in `names!(..)` (`logic.strategy.names`): a logic fn, whose
/// result is a proof where it is a lemma.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct StrategyName {
    pub path: PathId,
    pub lemma: bool,
}

/// An `asm` block (`asm.block`). Its registers are locals of the block.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Asm {
    pub arch: String,
    /// The registers that go in, each with the value it is set to.
    pub inputs: Vec<(LocalId, Expr)>,
    /// The other registers that the block names.
    pub new: Vec<LocalId>,
    /// The registers that its value reads, after its last instruction.
    pub kept: Vec<LocalId>,
    pub body: Block,
}

/// A label of asm code (`asm.label`). Its place in the block's statements is
/// where it stands.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Label {
    pub node: NodeId,
    pub name: String,
    /// What every way in proves.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub needs: Vec<LoopGive>,
    /// The statement before which its paths split (`asm.label.facts`).
    pub branch: u32,
    /// The statements on the paths from there to the label.
    pub paths: Vec<u32>,
}

/// The call of an instruction that may jump (`asm.jump`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Jump {
    /// Its result says whether it jumped; one that always jumps has none.
    pub call: Expr,
    /// The label's name.
    pub to: String,
    /// The proofs for the label's `needs`, in their order.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub entries: Vec<Entry>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ExprKind {
    // Values and places.
    Lit(Lit),
    Local(LocalId),
    Static(PathId),
    /// A handle to a value of the compiled program (`types.static.form`):
    /// to the static this names, or to the constant that it writes out. The
    /// value of a handle to a slice is an array.
    Handle(Box<Expr>),
    /// The place in the compiled program of the constant that this writes
    /// out, where a part of it is read or it is lent (`const.use`). It is
    /// never written.
    Constant(Box<Expr>),
    /// A function item as a value, with its arguments.
    FnItem(Callee),
    /// A struct or tuple field; a tuple's fields are `0`, `1`, ..
    Field {
        base: Box<Expr>,
        field: String,
    },
    /// `base[index]`; `via` is the `Index` member when not built in.
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
        via: Option<Callee>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        proof: Option<PrimProof>,
    },
    /// `base[start..end]` on a built-in array or slice (`elab.element`):
    /// the range place, a slice. A missing start is 0 and a missing end
    /// the length.
    IndexRange {
        base: Box<Expr>,
        start: Option<Box<Expr>>,
        end: Option<Box<Expr>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        proof: Option<PrimProof>,
    },
    /// A logical update of one element, or a bounded overwrite of
    /// `start..end`. Both preserve the original sequence length.
    SequenceWrite {
        base: Box<Expr>,
        start: Box<Expr>,
        end: Option<Box<Expr>>,
        value: Box<Expr>,
    },
    /// `base.len()` on a built-in array, slice or `str`: its length, a
    /// `usize`.
    Len {
        base: Box<Expr>,
    },
    /// `x.*`, written or left out before a dot or a bracket: the place
    /// that this call of `Deref::deref` or `DerefMut::deref_mut` yields
    /// (`ops.deref`).
    Deref(Box<Expr>),
    /// A place read by value: every read is marked a move or a copy.
    Use {
        mode: UseMode,
        place: Box<Expr>,
    },
    /// The field at `path` read straight off `value`, which is not a place:
    /// it is moved or copied out and the value ends at once
    /// (`values.place.fresh`).
    FreshField {
        mode: UseMode,
        value: Box<Expr>,
        path: Vec<String>,
    },
    /// `&p` or `&mut p`, written or automatic, as an argument or match scrutinee: the
    /// language has no reference types, so its type is the place's.
    Borrow {
        mode: Mode,
        place: Box<Expr>,
    },
    /// `&(p, ..)` or `&mut (p, ..)` (RFC 0024). Each part is a place, a
    /// proof about the places (RFC 0136), or again such a tuple. With
    /// `merged`, the two sides of a `Merged` (`perm.merged`).
    PlaceTuple {
        mode: Mode,
        parts: Vec<Expr>,
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        merged: bool,
    },

    /// A const parameter (`types.param.const.value`): its value, a `usize`,
    /// in code that runs, and the number that it is, a `Nat`, in a proof.
    ConstParam(String),

    // Construction.
    Tuple(Vec<Expr>),
    Array(Vec<Expr>),
    Repeat {
        value: Box<Expr>,
        len: LenKey,
    },
    Struct {
        fields: Vec<(String, Expr)>,
        base: Option<Box<Expr>>,
    },
    Variant {
        variant: String,
        fields: Vec<Expr>,
    },
    Closure(Box<Closure>),
    /// `Any<..>(value)` (`gen.any.construct`): a trait value of the
    /// expression's type, with one witness per binder, and `value` of the
    /// body's type at the witnesses.
    AnyMk {
        witnesses: Vec<TyId>,
        /// Evidence in binder order, then bound order.
        impls: Vec<ImplRef>,
        value: Box<Expr>,
    },

    /// An operator on primitive operands (`ops.split`): the operation the
    /// compiler provides, named by the operator rather than by a path.
    Prim {
        op: PrimOp,
        args: Vec<Expr>,
        /// The proof of its obligation given with `by` (RFC 0036), role
        /// `Proof`; `None` when it is found (a hole).
        #[serde(default, skip_serializing_if = "Option::is_none")]
        proof: Option<PrimProof>,
    },

    // Calls: a method, an overloaded operator and an overloaded form are
    // all `Call`.
    Call {
        callee: Callee,
        args: Vec<Expr>,
        /// One per entry of the callee's `needs`, in order.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        needs: Vec<Entry>,
    },
    /// A call through a function pointer (`fn.pointer.call`).
    CallPtr {
        f: Box<Expr>,
        args: Vec<Expr>,
        /// One per entry of the pointer type's `needs`, in order.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        needs: Vec<Entry>,
        /// What the type's `gives` lists, as `Callee::outputs`.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        outputs: Vec<(usize, Give)>,
    },
    /// `value by h` or `value by (h, ..)` (`logic.transport`, RFC 0080):
    /// `value`, moved, at a type whose logical arguments differ from its
    /// own only where a proof, a logical term typed `Proof` or a `Hole`,
    /// shows the two equal. The expression's type is the value's with
    /// those arguments unknown; elaboration finds the target type.
    Transport {
        value: Box<Expr>,
        proofs: Vec<Expr>,
    },
    Cast {
        value: Box<Expr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        proof: Option<PrimProof>,
    },

    // Control.
    /// Evaluate the place once, read its value, apply the primitive
    /// operation and write back to the same place (`ops.by.target`).
    CompoundAssign {
        place: Box<Expr>,
        op: PrimOp,
        rhs: Box<Expr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        proof: Option<PrimProof>,
    },
    /// `place = value`.
    Assign {
        place: Box<Expr>,
        value: Box<Expr>,
    },
    Block(Block),
    /// `asm x86_64 [rax = e] { .. }` (`asm.block`).
    Asm(Box<Asm>),
    /// A jump, a statement of asm code.
    Jump(Box<Jump>),
    /// What the register `register` holds (`asm.reg.read`): a place, whose
    /// use needs a proof that the register is `Set`.
    Held {
        register: Box<Expr>,
    },
    /// `p.ptr()` as an input of an `asm` block (`asm.input`): the address of
    /// the place, a `u64`.
    Address {
        place: Box<Expr>,
    },
    /// A pointer as an input of an `asm` block (`asm.input`): its address, a
    /// `u64`, and 0 for `None`.
    PointerAddress {
        pointer: Box<Expr>,
    },
    /// `r.ptr(q)` (`asm.reg.read`): the pointer `q`, a term, whose address
    /// `register`, a `Held`, is shown to be.
    PointerAt {
        register: Box<Expr>,
        pointer: Box<Expr>,
    },
    /// `b.index(r, k).at(n).mem(&p)` (`asm.mem.right`): `operand`, which
    /// reads or lends a place, reached by an address in registers.
    Memory(Box<Memory>),
    /// An input of an instruction that is the lowest bits of what
    /// `register`, a `Held`, stands for, as the unsigned type of this
    /// expression (`core.asm.part`).
    Part {
        register: Box<Expr>,
        /// Whether all of the number has to fit in them.
        fits: bool,
    },
    /// An address as a number (`core.asm.addr`).
    Sum(Box<Address>),
    If {
        cond: Box<Expr>,
        then: Block,
        els: Option<Box<Expr>>,
        /// `if h: c` (`ops.match.named`): `h`, typed `@c`, proves `c` in
        /// `then` and `!c` in `els`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        name: Option<LocalId>,
    },
    /// `if` whose condition has a `let` link (`ops.match.if-let`):
    /// the links run in order, and the first that fails runs `els`. A
    /// `let` link's bindings are in scope in the later links and `then`.
    IfLet {
        links: Vec<Link>,
        then: Block,
        els: Option<Box<Expr>>,
        /// `if h: let ..` (`ops.match.named.let`): `h` proves the links'
        /// propositions in `then`; `els` knows no name.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        name: Option<LocalId>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<Arm>,
    },
    /// `matches!(e, p if g)` (`logic.matches`, `ops.matches`): a `bool` at
    /// run time, a proposition in logic. A run-time place is matched where
    /// it is, its bindings shared borrows; `p`'s bindings are in scope in
    /// `g` only.
    Matches {
        scrutinee: Box<Expr>,
        pat: Pat,
        guard: Option<Box<Expr>>,
    },
    /// `(h: c)` in logic (`logic.facts.flow.named`): only as the first
    /// argument of `LogicOp::{And, Or, Implies}`, which are right-nested
    /// over a chain that names an operand. `local` is typed `Proof(t)`:
    /// `terms[t]` is `cond` under `And` and `Implies`, `!cond` under `Or`;
    /// it is in scope in the second argument.
    Named {
        local: LocalId,
        cond: Box<Expr>,
    },
    Loop {
        label: Option<String>,
        body: Block,
        /// What the loop gives at its exits (`ops.loop.gives`).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        gives: Vec<LoopGive>,
    },
    While {
        label: Option<String>,
        cond: Box<Expr>,
        body: Block,
        /// `while h: c` (`ops.loop.named`): `h` proves `c` in `body` and
        /// `!c` in `els`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        name: Option<LocalId>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        gives: Vec<LoopGive>,
        /// The code of the exit where the condition is false.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        els: Option<Block>,
        /// The entries the tail `v # (p)` of `els` passes at that exit;
        /// empty: each a hole.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        else_entries: Vec<Entry>,
    },
    /// `while` whose condition has a `let` link (`ops.match.while-let`):
    /// the links run before each iteration, and the first that fails
    /// leaves the loop.
    WhileLet {
        label: Option<String>,
        links: Vec<Link>,
        body: Block,
        /// `while h: let ..` (`ops.match.named.let`): `h` proves the links'
        /// propositions in `body`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        name: Option<LocalId>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        gives: Vec<LoopGive>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        els: Option<Block>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        else_entries: Vec<Entry>,
    },
    /// `for pat in head { body } else { els }` (`ops.for.iter`,
    /// `ops.for.place`): `iter` is the iterator, a local of the loop's own
    /// that `head` initializes, or the place `head` names for
    /// `for x in &mut it`; each step is the link `let Some(pat) = next`,
    /// `next` a call of `Iterator::next` on `&mut iter`.
    For {
        label: Option<String>,
        head: Box<Expr>,
        /// The loop's own iterator; none when it steps `head` in place.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        iter: Option<LocalId>,
        /// The loop's own local for what a step's `next` returns, which
        /// `step` matches.
        item: LocalId,
        /// `Iterator::next(&mut it)`, each step's call.
        next: Box<Expr>,
        /// `let Some(pat) = item`: the body runs when it matches.
        step: Box<Link>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        gives: Vec<LoopGive>,
        body: Block,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        els: Option<Block>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        else_entries: Vec<Entry>,
        /// What the loop knows of its iterator from where it started
        /// (`gen.std.iter.within`); none when std has no `Iterator`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        within: Option<Box<ForWithin>>,
    },
    /// `try { body }` (`ops.try.block`): the body runs once; its tail is
    /// already the carrier's `Try::from_output` of the written tail, and
    /// each `?` that fails inside leaves to it as a `break` with `label`,
    /// which no source label can be. An unlabeled `break` or `continue`
    /// in the body is of the loop around the block, not of it.
    TryBlock {
        label: String,
        body: Block,
    },
    /// The proof `let x # known = e?;` binds (`ops.try.fact`): the local's,
    /// which the `gives` of `Try::branch` proves of the branch it returned,
    /// read where that branch is known to be `Continue(x)`.
    Continued(LocalId),
    /// `using<K> (h, ..) as P { body }` (RFC 0030): one head or several,
    /// each a place entered as a scope (`std::lifetime::Scope`, the
    /// language item `scope`); a tuple of them is entered part by part,
    /// left to right, and exited right to left (`gen.scope.tuple`). `P`
    /// binds what is inside: the one head's, or the tuple of each head's.
    /// Every place is held first. Then each of `periods` begins, and the
    /// heads are entered; on each way out the periods end, and then the
    /// heads are exited (`ops.using.period.one`).
    Using {
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        periods: Vec<UsingPeriod>,
        heads: Vec<UsingHead>,
        pat: Option<Pat>,
        body: Block,
    },
    Break {
        label: Option<String>,
        value: Option<Box<Expr>>,
        /// One per entry of the loop's `gives`, in order: `break # (p)`
        /// gives them, and none written is every one a hole.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        entries: Vec<Entry>,
    },
    Continue {
        label: Option<String>,
    },
    Return(Option<Box<Expr>>),
    /// `v # (p, ..)` returning `v` (the function body's tail, or the value
    /// of a `return`): one entry for each of the function's `gives`, in
    /// order; one written `_` or left unnamed is a hole
    /// (`fn.contract.return`).
    Giving {
        value: Box<Expr>,
        entries: Vec<Entry>,
    },
    Abort,

    // Logical forms.
    /// An operator of the logic, used where the role is `Term` or `Prop`;
    /// never a trait call. Operand types are as typed.
    LogicOp {
        op: LogicOp,
        args: Vec<Expr>,
    },
    Quant {
        quantifier: Quantifier,
        binders: Vec<LocalId>,
        body: Box<Expr>,
    },
    Prove(Box<Expr>),
    /// `|x: A, ..| e` in logic: a function of the logic, typed the curried
    /// `Arrow` over its parameters' types; each parameter is a local, with
    /// its type here.
    Lambda {
        params: Vec<(LocalId, TyId)>,
        body: Box<Expr>,
    },
    /// A term of `Arrow` type applied to terms, `p(a, ..)`: its type is
    /// what is left after one parameter per argument. A logic function's
    /// call is a `Call`.
    Apply {
        fun: Box<Expr>,
        args: Vec<Expr>,
    },
    /// `unfold!(f(args))` (RFC 0046): a term of the call's type, one
    /// layer of the callee's body at the arguments (its role the call's).
    /// `call` is the logic call term. Written in a declaration's body or
    /// signature, it also licenses opening that application where a proof
    /// is converted (`logic.unfold.open`).
    Unfold {
        call: Box<Expr>,
    },
    /// `h(a, ..)`: the proof `h` of a `forall` applied to terms, each at
    /// its model type; the type is `Proof(t)`, `terms[t]` a hole at
    /// `Prop`, which elaboration reads from `h`'s proposition.
    ApplyProof {
        proof: Box<Expr>,
        args: Vec<Expr>,
    },
    /// `Dead(k)` in `@Dead(k)`: a declared proposition at its arguments,
    /// each a term of its parameter's type; the role is `Prop`.
    PropApp {
        prop: PathId,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        types: Vec<TyId>,
        args: Vec<Expr>,
    },
    /// `P::Arm(w, ..) @ h` or `P::Arm(w, ..) @ (h1, .., hn)`
    /// (`logic.prop.build`): a proof of `P` from the witnesses of an arm
    /// and the proof of its condition, or one proof per part. Which
    /// proposition it proves is the one due where it stands.
    PropBuild {
        prop: PathId,
        arm: String,
        witnesses: Vec<Expr>,
        proofs: Vec<Expr>,
    },
    Assume(Box<Expr>),
    /// `decide!(p)` (`logic.decide`): the `bool` that decides the
    /// proposition `p`, a comparison of numbers or of `bool`s or a
    /// connective of such; `true` exactly when `p` holds.
    Decide(Box<Expr>),
    /// `a === b` in `decide!`, at a type whose `DecidableEq::same` decides
    /// it (`logic.decide.forms`): the proposition is the equation of the
    /// two `args`, and its decider a call of `callee` on them.
    Same {
        callee: Callee,
        args: Vec<Expr>,
    },
    /// A `call` in `decide!` of a fn with `#[decidable(p)]`: the
    /// proposition is the call, and its decider the one that `by` states,
    /// `p` at the call's type arguments (`logic.decide.fn.proof`).
    Decided {
        call: Box<Expr>,
        by: Callee,
    },
    /// `classical!(p)` (`logic.classical`): the `bool` that is `true`
    /// exactly when the proposition `p` holds, for any `p`. It has no value
    /// that evaluation finds.
    Classical(Box<Expr>),
    Model(Box<Expr>),
    /// A `Nat` where run-time code takes an `Int`: that `Int`.
    ToInt(Box<Expr>),
    Snap(Box<Expr>),
    /// `x.ptr()` in logical code: the pointer of the place `x`
    /// (`asm.mem.address`).
    Pointer(Box<Expr>),
    /// `operand!(x)`: how the operand `x` stands in an instruction
    /// (`asm.operand.form`).
    Form(Box<Expr>),
    /// `final!(x)`: the model of what `x` holds when its exclusive borrow
    /// ends.
    Final(LocalId),
    Take(Box<Expr>),
    /// `_` where a proof is expected: the proof is found later (the
    /// kernel fills it), by the strategy at its node. Its type is the
    /// proof type expected.
    Hole,
    /// `names!(f, ..)`, a `List<Name>` of what a strategy may use.
    Names(Vec<StrategyName>),
    /// In an index of a type inside a tuple type with no names of its
    /// own, as a call's result (`types.tuple.dependent`): component
    /// `index` of the tuple type `depth` tuple types out from the innermost
    /// one around it. In the type of a permission a call gives, the tuple is
    /// the call's result (`fn.result.logical`), whose parts have a name only
    /// where a binding takes them.
    Component {
        depth: u32,
        index: u32,
    },
    /// The chapter 20 forms (`assert!`, `debug!`, `held!`, format
    /// strings), lowered by elaboration.
    Builtin {
        name: String,
        args: Vec<Expr>,
    },
    /// A size declaration of the type `of` (`types.logical.size`,
    /// `types.snapshot.size`), at arguments or, where none are written, as a
    /// function.
    Size {
        member: SizeMember,
        of: TyId,
        args: Option<Vec<Expr>>,
    },
    /// `prove!(P) by e`. The outer type requires P and the supplied
    /// expression retains its own type, even for another proof request.
    ByProof(Box<Expr>),
}

/// An entry of a loop's `gives` (`ops.loop.gives`): its proof's type,
/// `Proof` of a proposition over what is in scope before the loop, and the
/// local `let _ # (e) = loop ..` binds it to, if any.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LoopGive {
    pub ty: TyId,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub local: Option<LocalId>,
}

/// What a call passes for one entry of the callee's `needs`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Entry {
    /// A proposition with nothing written: the callee's proposition at
    /// the call's arguments, proved later (the kernel fills it).
    Hole,
    /// A proof written at the call (role `Proof`).
    Given(Box<Expr>),
    /// A permission written as anything but a local, `# (&n.0)` or
    /// `# (mk(a))`: an ordinary argument, evaluated after the others.
    Passed(Box<Expr>),
    /// A permission, with its exact type at this call.
    Perm {
        ty: TyId,
        mode: Mode,
        /// A written `#` argument reserves its local before implicit lookup.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        explicit: Option<LocalId>,
    },
}

/// A primitive operator (`ops.split`): binary `+ - * / % << >> & | ^`
/// and comparisons, unary `!` and `-`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum PrimOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    BitAnd,
    BitOr,
    BitXor,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Not,
    Neg,
}

impl PrimOp {
    /// The operation of logic on the models of two numbers that this one is
    /// on the numbers. `!` is none: it is another operation on a `bool`.
    pub fn in_logic(self) -> Option<LogicOp> {
        Some(match self {
            PrimOp::Add => LogicOp::Add,
            PrimOp::Sub => LogicOp::Sub,
            PrimOp::Mul => LogicOp::Mul,
            PrimOp::Div => LogicOp::Div,
            PrimOp::Rem => LogicOp::Rem,
            PrimOp::Shl => LogicOp::Shl,
            PrimOp::Shr => LogicOp::Shr,
            PrimOp::BitAnd => LogicOp::BitAnd,
            PrimOp::BitOr => LogicOp::BitOr,
            PrimOp::BitXor => LogicOp::BitXor,
            PrimOp::Eq => LogicOp::Eq,
            PrimOp::Ne => LogicOp::Ne,
            PrimOp::Lt => LogicOp::Lt,
            PrimOp::Le => LogicOp::Le,
            PrimOp::Gt => LogicOp::Gt,
            PrimOp::Ge => LogicOp::Ge,
            PrimOp::Neg => LogicOp::Neg,
            PrimOp::Not => return None,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum BindMode {
    ByValue,
    ByRef,
    ByRefMut,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Pat {
    pub node: NodeId,
    pub ty: TyId,
    pub kind: PatKind,
}

impl Pat {
    /// RFC 0239 counts only explicit alternatives at the scrutinee root.
    pub fn names_variant(&self, name: &str) -> bool {
        match &self.kind {
            PatKind::Variant { variant, .. } => variant == name,
            PatKind::Or(ps) => ps.iter().any(|p| p.names_variant(name)),
            _ => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum PatKind {
    Wild,
    /// A binding, after default binding modes.
    Bind {
        local: LocalId,
        mode: BindMode,
        sub: Option<Box<Pat>>,
    },
    Lit(Lit),
    Range {
        lo: Option<Lit>,
        hi: Option<Lit>,
        inclusive: bool,
    },
    Tuple(Vec<Pat>),
    Struct {
        fields: Vec<(String, Pat)>,
        rest: bool,
    },
    Variant {
        variant: String,
        fields: Vec<Pat>,
    },
    /// `P::Arm(w, ..) @ h` or `P::Arm(w, ..) @ (h1, .., hn)` on a proof of
    /// `P` (`logic.prop.match`): one name for the condition, or one per
    /// part, each `None` where `_` is written.
    Proof {
        prop: PathId,
        arm: String,
        witnesses: Vec<Pat>,
        names: Vec<Option<LocalId>>,
    },
    Slice {
        prefix: Vec<Pat>,
        rest: Option<Box<Pat>>,
        suffix: Vec<Pat>,
    },
    Or(Vec<Pat>),
    /// Through a reference, written or by default binding modes.
    Deref(Box<Pat>),
    /// `Any::<S..>(p)` (`gen.any.destructure`): takes a trait value apart.
    /// Each binder of the pattern's trait value type becomes the type
    /// parameter `params[i]` for the rest of the scope, and `sub` matches
    /// the payload, of the body's type with the binders replaced by them.
    Any {
        params: Vec<String>,
        sub: Box<Pat>,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Stmt {
    Let {
        pat: Pat,
        init: Option<Expr>,
        els: Option<Block>,
        /// `h: let p = e else { .. };` (`ops.match.named.let`): `h` proves
        /// what the arm `h: p =>` of a `match` on `e` would, after it.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        name: Option<LocalId>,
    },
    Expr(Expr),
    /// `'next: needs(..)` in asm code.
    Label(Box<Label>),
}

/// The time that scopes of one `using` head share: a key of a type that
/// implements `std::lifetime::Period` (`ops.using.period`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct UsingPeriod {
    /// The first head entered during it.
    pub node: NodeId,
    /// The key's type, and what makes it a `Period`.
    pub ty: TyId,
    pub period: ImplRef,
    /// What is held until it ends: `<P as Period>::Held<k>` at the key.
    pub held: TyId,
    /// The locals that are the key and what is held.
    pub key: LocalId,
    pub pin: LocalId,
}

/// One place a `using` block enters (`ExprKind::Using`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct UsingHead {
    /// The place: a written `&p` or `&mut p` stands for `p`.
    pub place: Expr,
    /// What makes the place's type a scope: `Scope`, or `ScopeMut` where
    /// it is entered by `&mut`.
    pub scope: ImplRef,
    /// The scope is entered by `&mut`, as `std::lifetime::ScopeMut`, not
    /// by `&`, as `Scope` (`ops.using.exclusive`).
    #[serde(default)]
    pub exclusive: bool,
    /// Which of the block's `periods` the scope is entered during, as
    /// `std::lifetime::During` or `DuringMut`: `held`, `key` and `pin` are
    /// that period's. None for a `Scope`, which has its own.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub period: Option<u32>,
    /// What entering the scope binds inside: `<S as Scope>::Inside<k>`
    /// at its key (`ops.using.head`).
    pub inside: TyId,
    /// What is held while inside: `<S as Scope>::Held<k>` at its key
    /// (`ops.using.deed`).
    pub held: TyId,
    /// The local that is the scope's key: named by `using<k>`, or by a
    /// type that mentions it (`ops.using.key`).
    pub key: LocalId,
    /// The local that is what is held while inside, which calls in the body
    /// that need it are passed (`ops.using.deed`).
    pub pin: LocalId,
    /// A tuple of scopes is entered as its components, left to right
    /// (`gen.scope.tuple`): each one's head, with its own key and held
    /// value, `key` being the tuple of their keys. Empty for any other
    /// scope.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub parts: Vec<UsingHead>,
}

impl UsingHead {
    /// Add its key and those of its components to `out`.
    pub fn keys(&self, out: &mut Vec<LocalId>) {
        out.push(self.key);
        for part in &self.parts {
            part.keys(out);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Block {
    pub node: NodeId,
    pub ty: TyId,
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
}

/// A source type, closed and canonical.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Ty {
    /// `usize` and `u64` are distinct types (`types.primitive`).
    Int(IntTy),
    Bool,
    Char,
    Float {
        width: u32,
    },
    Str,
    Never,
    Tuple(Vec<TyId>),
    /// A tuple type with named components (`types.tuple.dependent`):
    /// `names[i]` is the local that stands for component `i` in the types
    /// of the components after it, when it has a name. Elaboration binds
    /// them by position, so two such types that differ only in their
    /// names are the same type.
    Dependent {
        parts: Vec<TyId>,
        names: Vec<Option<LocalId>>,
    },
    Array {
        elem: TyId,
        len: LenKey,
    },
    Slice(TyId),
    Ptr(TyId),
    /// The address of a value in the compiled program (`types.static`).
    Static(TyId),
    /// A struct, enum, union or `perm` (its declaration says which): its
    /// indices are terms, outside type identity.
    Adt {
        path: PathId,
        args: Vec<TyId>,
        indices: Vec<TermId>,
    },
    Param(String),
    /// A const argument (`types.arg.const`), which stands among the
    /// arguments of a declaration where it has a const parameter. It is the
    /// type of nothing.
    Const(LenKey),
    /// `<args[0] as Trait<args[1..]>>::Name`. An associated type with
    /// logical parameters (`A::Bound<{P}>`) has its index terms, outside
    /// type identity; at a call they are the callee's, read from its
    /// signature, and left empty here.
    Assoc {
        r#trait: PathId,
        name: String,
        args: Vec<TyId>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        indices: Vec<TermId>,
    },
    FnPtr {
        modes: Vec<Mode>,
        params: Vec<TyId>,
        ret: TyId,
        /// The entries of its `needs`, and of its `gives`.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        needs: Vec<(Mode, TyId)>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        gives: Vec<TyId>,
        /// What the propositions in `gives` call the result.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        result: Option<LocalId>,
    },
    /// `extern fn(P1, .., Pn) -> R` (`fn.pointer.extern`)
    ExternFn {
        modes: Vec<Mode>,
        params: Vec<TyId>,
        ret: TyId,
    },
    Closure(PathId),
    // Logical types.
    /// `A -> B`, a function of the logic; `A -> B -> C` is
    /// `Arrow(A, Arrow(B, C))`.
    Arrow {
        param: TyId,
        ret: TyId,
    },
    Nat,
    IntLogic,
    Prop,
    /// `@P`, the type of a proof of the proposition term `P`.
    Proof(TermId),
    /// `Snap<T>`: a snapshot of a `T` value (`logic.capture`), apart from
    /// its model `ModelOf<T>`.
    Snap(TyId),
    /// A type that only the propositions of proofs fix: a type argument of
    /// a call of a logic fn that appears in no value it is given, such as
    /// `T` of `sym<T, a: T, b: T>(h: @(a === b))`. Elaboration finds it
    /// from the types of the proofs, and stops where they do not fix it.
    Infer,
    /// `Any<|S: B, ..| -> Body>`, a trait value type (`gen.any.type`): one
    /// type binder per entry of `binders`, and `body`, which writes a
    /// binder as `Bound`.
    Any {
        binders: Vec<AnyBinder>,
        body: TyId,
    },
    /// Binder `index` of the trait value type `depth` trait value types
    /// out from the innermost one around it (0 is that one).
    Bound {
        depth: u32,
        index: u32,
    },
}

/// A type binder of a trait value type: its bound's traits, each with the
/// binder as receiver and its arguments after it, in trait declaration
/// order, and its classes.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct AnyBinder {
    /// `?Send`: the hidden type may be local to this thread.
    #[serde(default)]
    pub maybe_local: bool,
    pub bounds: Vec<TraitRef>,
    /// `?Discard`: the hidden type may have no drop.
    #[serde(default)]
    pub maybe_linear: bool,
    /// `Copy`: the hidden type's values are copied.
    #[serde(default)]
    pub copy: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum IntTy {
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
}

/// A const argument as part of a type's identity, an array's length
/// included: a number, or a const parameter by the name its `TyParam` has.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum LenKey {
    Lit(u64),
    Param(String),
}

/// A proof or a nonempty tuple consisting entirely of proofs has no
/// runtime representation. A unit or mixed tuple is not a proof.
pub fn is_evidence(tys: &[Ty], id: TyId) -> bool {
    match &tys[id.0 as usize] {
        Ty::Proof(_) => true,
        Ty::Tuple(parts) => !parts.is_empty() && parts.iter().all(|&p| is_evidence(tys, p)),
        _ => false,
    }
}

impl TypedDecl {
    pub fn ty(&self, id: TyId) -> &Ty {
        &self.tys[id.0 as usize]
    }

    pub fn term(&self, id: TermId) -> &Expr {
        &self.terms[id.0 as usize]
    }

    pub fn path_of(&self, id: PathId) -> &str {
        &self.paths[id.0 as usize]
    }

    pub fn name_of(&self, id: PathId) -> Name {
        self.paths[id.0 as usize]
    }

    /// What finds the proof at `node`; none for `check`.
    pub fn strategy(&self, node: NodeId) -> Option<&Strategy> {
        let at = self.strategies.binary_search_by_key(&node, |(n, _)| *n);
        at.ok().map(|i| &self.strategies[i].1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The JSON form reads back unchanged.
    #[test]
    fn a_declaration_round_trips_through_json() {
        let unit = TyId(1);
        let decl = TypedDecl {
            lang: None,
            langs: vec![],
            opened_bodies: vec![],
            strategies: vec![],
            path: PathId(0),
            paths: vec!["app::main".into()],
            file: 0,
            module: "app".into(),
            node: NodeId(3),
            tys: vec![Ty::Bool, Ty::Tuple(vec![])],
            terms: vec![],
            type_impls: vec![],
            drops: vec![],
            undropped: vec![],
            kind: DeclKind::Fn(FnDecl {
                opaque: vec![],
                passed_on: vec![],
                wheres: vec![],
                type_params: vec![],
                generic: vec![],
                params: vec![],
                needs: vec![],
                ret: unit,
                ret_mode: Mode::Val,
                ret_places: Vec::new(),
                result: None,
                result_parts: Vec::new(),
                logical_results: Vec::new(),
                gives: vec![],
                pointers: vec![],
                forms: vec![],
                decreases: None,
                decidable: None,
                attrs: FnAttrs::default(),
                locals: vec![],
                unwritten: vec![],
                body: Some(Block {
                    node: NodeId(4),
                    ty: unit,
                    stmts: vec![],
                    tail: None,
                }),
            }),
            sized: vec![],
        };
        let text = serde_json::to_string(&decl).unwrap();
        let back: TypedDecl = serde_json::from_str(&text).unwrap();
        assert_eq!(back, decl);
    }
}
