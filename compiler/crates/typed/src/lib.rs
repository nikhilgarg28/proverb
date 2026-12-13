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

use serde::{Deserialize, Serialize};

pub mod place;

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
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct NodeId(pub u32);

/// One declaration with its tables. The crate holds no hash map, so the
/// serialized form is byte-identical from run to run.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypedDecl {
    /// The declaration's own path is `paths[path]`.
    pub path: PathId,
    pub paths: Vec<String>,
    pub file: u32,
    pub node: NodeId,
    pub tys: Vec<Ty>,
    pub terms: Vec<Expr>,
    pub kind: DeclKind,
    /// The language item the declaration is (`#[attr(Lang { item: .. })]`,
    /// std only; RFC 0018).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lang: Option<String>,
    /// The uses of macros whose templates were placed in this declaration
    /// (`macro.use.expansion`), for a report about placed code.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub placed: Vec<Placed>,
}

/// What running a macro's own code yields (`macro.use.expansion`): a tree
/// of the templates it built, down to the arguments of the use and the
/// values it computed.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Made {
    /// A template of the macro, by the path of its typed declaration,
    /// with what each of its splices places, in the order written.
    Template {
        template: String,
        parts: Vec<Made>,
        /// the type the template has for each type parameter of the
        /// macro or function it is of, where it is a function's that
        /// builds code (`macro.fn.code`)
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        types: Vec<Made>,
    },
    /// The argument the use gives for this parameter, as its code.
    Argument(u32),
    /// The type argument the use gives for this type parameter of its
    /// macro.
    TypeArgument(u32),
    /// A type the macro's code named, by the path of its shape, with the
    /// type each type parameter of the shape's owner has.
    Type { shape: String, parts: Vec<Made> },
    /// A value of a literal type, placed as the literal that builds it.
    Lit(Lit),
    /// What a filler places (`macro.template.fill`): one of its bodies,
    /// by the body's path, with what each of the body's splices places and
    /// then what each filler of its own places.
    Body { body: String, parts: Vec<Made> },
    /// What a filler places: these, one after another, each as a
    /// statement.
    Seq(Vec<Made>),
}

/// A macro as what follows type checking has it (`macro.fn`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Macro {
    pub path: String,
    /// Each template of the macro, as a function whose parameters stand
    /// for what its splices place, in the order written; its type
    /// parameters and bounds are the macro's. The `k`th has the path
    /// `{path}::template#{k}`.
    pub templates: Vec<TypedDecl>,
    /// For each template, how many fillers are its own: what the macro
    /// yields gives one part for each after the parts of its parameters.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fills: Vec<u32>,
    /// The body of every filler of every template, with its parts.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bodies: Vec<BodyParts>,
    /// For each parameter, whether it is code (`Expr<T>`); the others
    /// take constant arguments, which the macro's code reads.
    pub code: Vec<bool>,
    /// What the macro yields when that is known without running it: its
    /// body is one template, each splice of which names a parameter.
    pub fixed: Option<Made>,
    /// The macro's own code, to run where `fixed` is `None`: its function,
    /// in which each type parameter is `()` and each template is a call of
    /// a function with no body, and those functions, by the templates'
    /// paths.
    pub run: Vec<TypedDecl>,
    /// Why the macro's own code is not lowered yet, where it is not: `run`
    /// is then empty.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unrunnable: Option<String>,
    /// A function that builds code, not a macro (`macro.fn`): it has no
    /// uses, and its templates are placed where a macro's code that calls
    /// it yields them.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub helper: bool,
    /// Each type the macro's own code names as a type argument of a
    /// function that builds code, as a function with no body whose result
    /// is that type, written with the macro's type parameters. The `k`th
    /// has the path `Macro::shape_path(path, k)`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub shapes: Vec<TypedDecl>,
    /// How many type parameters the macro or function has: its own code
    /// takes a value that stands for each, before its other parameters.
    #[serde(default)]
    pub type_params: u32,
    /// A function the compiler supplies while macro code runs
    /// (`macro.value.array`), by its language item: it has no body, and
    /// the run computes its result.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub supplied: Option<String>,
}

impl Macro {
    /// The path of the `k`th template of the macro at `path`.
    pub fn template_path(path: &str, k: usize) -> String {
        format!("{path}::template#{k}")
    }

    /// The path of the function that stands for the `j`th `require` call
    /// of the macro's code at `path`, its calls in the order written
    /// (`macro.require`).
    pub fn require_path(path: &str, j: usize) -> String {
        format!("{path}::require#{j}")
    }

    /// The `require` call a function's path names, if it names one.
    pub fn require_of(path: &str) -> Option<(&str, usize)> {
        let (owner, j) = path.rsplit_once("::require#")?;
        Some((owner, j.parse().ok()?))
    }

    /// The path of the `b`th body of the `j`th filler of the template at
    /// `template`, its fillers counted in the order written.
    pub fn body_path(template: &str, j: usize, b: usize) -> String {
        format!("{template}::fill#{j}::body#{b}")
    }

    /// The path of the macro or function whose template or filler body is
    /// at `path`.
    pub fn owner_of(path: &str) -> &str {
        path.split_once("::template#")
            .or_else(|| path.split_once("::type#"))
            .map_or(path, |(owner, _)| owner)
    }

    /// The path of the `k`th shape of a type the code at `path` names.
    pub fn shape_path(path: &str, k: usize) -> String {
        format!("{path}::type#{k}")
    }

    /// Whether `path` is that of a function standing for a filler that
    /// places nothing.
    pub fn is_nothing(path: &str) -> bool {
        path.ends_with("::fill#nothing")
    }

    /// Whether `path` is that of the function that stands, in the macro's
    /// own code, for what a `$for` placed so far followed by one more body.
    pub fn is_seq(path: &str) -> bool {
        path.ends_with("::fill#seq")
    }

    /// The path of that function.
    pub fn seq_path(path: &str) -> String {
        format!("{path}::fill#seq")
    }

    /// The path of the function that stands, in the macro's own code, for
    /// a filler that places nothing.
    pub fn nothing_path(path: &str) -> String {
        format!("{path}::fill#nothing")
    }

    /// The parameters of the template or filler body at `path`, and how
    /// many fillers are its own.
    pub fn parts_of(&self, path: &str) -> Option<(&TypedDecl, &[Param], u32)> {
        for (k, t) in self.templates.iter().enumerate() {
            let (DeclKind::Fn(f) | DeclKind::LogicFn(f)) = &t.kind else {
                continue;
            };
            if t.path_of(t.path) == path {
                return Some((t, &f.params, self.fills.get(k).copied().unwrap_or(0)));
            }
        }
        let b = self.bodies.iter().find(|b| b.path == path)?;
        let t = self.templates.get(b.template as usize)?;
        Some((t, &b.params, b.fills))
    }
}

/// One body of a filler in a template (`macro.template.fill`): the body of
/// `$for`, a branch of `$if`, an arm of `$match`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FillBody {
    /// `Macro::body_path`
    pub path: String,
    /// what each splice of the body places, in the order written, as the
    /// parameters of a template are
    pub params: Vec<Param>,
    /// how many fillers in `code` are the body's own
    pub fills: u32,
    pub code: Expr,
}

/// The parts of one body of a filler, as `Macro::bodies` lists them.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BodyParts {
    pub path: String,
    /// the template it is in, by its index in `Macro::templates`, whose
    /// tables its types are in
    pub template: u32,
    pub params: Vec<Param>,
    pub fills: u32,
}

/// A use of a macro that placement replaced by the macro's template.
/// Every node of the placed code is the node of the use; this says whose
/// template the code is.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Placed {
    /// the use, a node of the declaration's file
    pub node: NodeId,
    /// the macro's file
    pub file: u32,
    /// the macro's template, a node of the macro's file
    pub template: NodeId,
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
        init: Expr,
    },
    Struct(StructDecl),
    Enum(EnumDecl),
    Perm(PermDecl),
    /// A declared proposition with no ways to prove it written,
    /// `prop Dead(k: Lifetime);` (`logic.prop.decl`): its parameters, in
    /// order. It holds where a rule that gives it says so.
    Prop {
        params: Vec<LogicalParam>,
    },
    Trait(TraitDecl),
    Impl(ImplDecl),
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
    /// `T: Copy`: a value of the parameter is copied, not moved.
    #[serde(default)]
    pub copy: bool,
    /// `T: Closed` (`gen.any.closed`): compiled once per argument.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub closed: bool,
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
/// its `TyParam`.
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
    pub local: LocalId,
    pub ty: TyId,
}

#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct FnAttrs {
    pub erased: bool,
    pub trusted: bool,
    pub c_abi: bool,
    /// The language item it is (`#[attr(Lang { item: .. })]`, std only).
    pub lang: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LocalDecl {
    pub name: String,
    pub ty: TyId,
    pub mutable: bool,
    pub node: NodeId,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FnDecl {
    pub type_params: Vec<TyParam>,
    /// Its `where` predicates on types other than its parameters.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub wheres: Vec<WhereBound>,
    /// The generic logical group, each with its default (RFC 0027).
    pub generic: Vec<(LocalId, Option<Expr>)>,
    pub params: Vec<Param>,
    pub needs: Vec<Need>,
    pub ret: TyId,
    /// An accessor's result mode, `-> &T` or `-> &mut T` (`fn.accessor`):
    /// its body yields a place. `val` for every other function.
    #[serde(default = "Mode::val", skip_serializing_if = "Mode::is_val")]
    pub ret_mode: Mode,
    /// The name of the result in `gives`, `-> (r: T)`.
    pub result: Option<LocalId>,
    /// The names of the result's parts, `-> (q: u32, rem: u32)`: the
    /// result is the tuple of them, and `gives` may name each one.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub result_parts: Vec<LocalId>,
    pub gives: Vec<Give>,
    /// A logic fn's measure, `#[decreases(e)]` (`logic.fn.total`): a
    /// `Nat` or `Int` over its parameters that each recursive call makes
    /// smaller.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decreases: Option<Expr>,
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

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct StructDecl {
    pub type_params: Vec<TyParam>,
    pub indices: Vec<LogicalParam>,
    pub fields: Vec<FieldDecl>,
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
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EnumDecl {
    pub type_params: Vec<TyParam>,
    pub variants: Vec<(String, Vec<FieldDecl>)>,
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
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PermDecl {
    pub type_params: Vec<TyParam>,
    pub indices: Vec<LogicalParam>,
    pub fields: Vec<FieldDecl>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TraitDecl {
    pub type_params: Vec<TyParam>,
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
    /// Its trait bounds; `Self::Name` is the receiver of each.
    pub bounds: Vec<TraitRef>,
}

/// An implementation's value of an associated type with indices,
/// `type Bound<p: Prop> = @p;`: the indices are locals of the value.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AssocValue {
    pub name: String,
    pub indices: Vec<LocalId>,
    pub locals: Vec<LocalDecl>,
    pub value: TyId,
}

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
    pub r#trait: Option<TraitRef>,
    pub self_ty: TyId,
    pub assoc_tys: Vec<(String, TyId)>,
    pub members: Vec<(String, PathId)>,
    /// The values of the associated types with indices.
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

/// A literal, typed after literal fallback.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Lit {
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
    /// meets each of its own bounds, in declaration order.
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
    /// One the compiler provides: a tuple's classes, a tuple scope
    /// (RFC 0030), a closure type's trait (RFC 0024).
    Builtin { r#trait: PathId, ty: TyId },
}

/// A called function or trait member, with every argument the source left
/// implicit.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Callee {
    pub item: PathId,
    pub types: Vec<TyId>,
    pub logical: Vec<Expr>,
    /// One per bound of the callee and of its trait, in declaration order.
    pub impls: Vec<ImplRef>,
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
pub enum ExprKind {
    // Values and places.
    Lit(Lit),
    Local(LocalId),
    Static(PathId),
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
    },
    /// `base[start..end]` on a built-in array or slice (`elab.element`):
    /// the range place, a slice. A missing start is 0 and a missing end
    /// the length.
    IndexRange {
        base: Box<Expr>,
        start: Option<Box<Expr>>,
        end: Option<Box<Expr>>,
    },
    /// `base.len()` on a built-in array, slice or `str`: its length, a
    /// `usize`.
    Len {
        base: Box<Expr>,
    },
    /// `*base`, written or automatic; `via` is the `Deref` member when not
    /// built in.
    Deref {
        base: Box<Expr>,
        via: Option<Callee>,
    },
    /// A place read by value: every read is marked a move or a copy.
    Use {
        mode: UseMode,
        place: Box<Expr>,
    },
    /// `&p` or `&mut p`, written or automatic, as an argument: the
    /// language has no reference types, so its type is the place's.
    Borrow {
        mode: Mode,
        place: Box<Expr>,
    },
    /// `&(p, ..)` or `&mut (p, ..)` (RFC 0024).
    PlaceTuple {
        mode: Mode,
        places: Vec<Expr>,
    },

    // Construction.
    Tuple(Vec<Expr>),
    Array(Vec<Expr>),
    Repeat {
        value: Box<Expr>,
        len: u64,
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
        proof: Option<Box<Expr>>,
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
    CallPtr {
        f: Box<Expr>,
        args: Vec<Expr>,
    },
    Cast {
        value: Box<Expr>,
    },

    // Control.
    /// `place = value`; a compound assignment is written out as one.
    Assign {
        place: Box<Expr>,
        value: Box<Expr>,
    },
    Block(Block),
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
    /// `using<K> (h, ..) as P { body }` (RFC 0030): one head or several.
    Using {
        key: Option<Pat>,
        heads: Vec<Expr>,
        pat: Option<Pat>,
        scope: ImplRef,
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
    /// `e?` with the `Try` protocol's members.
    Try {
        value: Box<Expr>,
        protocol: Callee,
    },
    Abort,
    /// `$for`, `$if`, `$match` in a template (`macro.template.fill`): it
    /// places what the macro's code chose, which is part `part` of the
    /// enclosing template or filler body.
    Fill {
        part: u32,
        bodies: Vec<FillBody>,
    },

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
        args: Vec<Expr>,
    },
    Assume(Box<Expr>),
    Model(Box<Expr>),
    Snap(Box<Expr>),
    /// `final!(x)`: the model of what `x` holds when its exclusive borrow
    /// ends.
    Final(LocalId),
    Take(Box<Expr>),
    /// `_` where a proof is expected: the proof is found later (the
    /// kernel fills it). Its type is the proof type expected.
    Hole,
    /// The chapter 20 forms (`assert!`, `debug!`, `held!`, format
    /// strings), lowered by elaboration.
    Builtin {
        name: String,
        args: Vec<Expr>,
    },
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
    /// A permission, with its exact type at this call: the value consumed
    /// or borrowed is chosen from what is in scope.
    Perm { ty: TyId, mode: Mode },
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
    /// `rewrite from => to using proof;` (`logic.rewrite`): `from` and `to`
    /// are terms of one type, or two propositions; `proof` proves
    /// `from === to`, or `from <==> to` for propositions, and `None` is a
    /// hole. It holds from here to the end of the enclosing block.
    Rewrite {
        from: Box<Expr>,
        to: Box<Expr>,
        proof: Option<Box<Expr>>,
    },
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
    Array {
        elem: TyId,
        len: LenKey,
    },
    Slice(TyId),
    Ptr(TyId),
    /// A struct, enum, union or `perm` (its declaration says which): its
    /// indices are terms, outside type identity.
    Adt {
        path: PathId,
        args: Vec<TyId>,
        indices: Vec<TermId>,
    },
    Param(String),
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

/// An array length as part of a type's identity.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum LenKey {
    Lit(u64),
    Param(String),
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
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The JSON form reads back unchanged.
    #[test]
    fn a_declaration_round_trips_through_json() {
        let unit = TyId(1);
        let decl = TypedDecl {
            placed: Vec::new(),
            lang: None,
            path: PathId(0),
            paths: vec!["app::main".into()],
            file: 0,
            node: NodeId(3),
            tys: vec![Ty::Bool, Ty::Tuple(vec![])],
            terms: vec![],
            kind: DeclKind::Fn(FnDecl {
                wheres: vec![],
                type_params: vec![],
                generic: vec![],
                params: vec![],
                needs: vec![],
                ret: unit,
                ret_mode: Mode::Val,
                result: None,
                result_parts: Vec::new(),
                gives: vec![],
                decreases: None,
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
        };
        let text = serde_json::to_string(&decl).unwrap();
        let back: TypedDecl = serde_json::from_str(&text).unwrap();
        assert_eq!(back, decl);
    }
}
