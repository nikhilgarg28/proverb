//! Checking the runtime code of one function body.
//!
//! Types are inferred inside a body, bidirectionally: what an expression
//! is expected to be is passed down, and what it is found to be is
//! unified with that. A literal's type is a variable until something fixes
//! it. Nothing is inferred across a declaration: a signature is what it
//! says (`mod.declaration.complete`).

use crate::codes;

mod by;
pub(crate) mod chain;
mod patterns;
mod unused;
pub(crate) mod usefulness;
use crate::items::{
    AdtKind, AdtSig, Filled, FnId, FnSig, Generic, GenericKind, ImplId, Lower, Mode, Reader, Sigs,
    TraitApplication, index_binding, is_type_node, last_args, last_segment, segments, std_name,
};
use crate::ty::{
    FastMap, HIDDEN_COPY, HIDDEN_LINEAR, HIDDEN_LOGICAL, IntTy, Interner, Kind, List, Std, Store,
    Ty, Types,
};
pub(crate) use patterns::{ConstValue, const_value};
use proverb_resolve::names::Standing;
use proverb_resolve::{Def, FileId, ItemId, ItemKind, Vis};
use proverb_syntax::diag::{Edit, Help};
use proverb_syntax::{Diagnostic, Kind as K, Node, Source, Span};

/// The largest tuple std gives comparison impls (gen.std.tuple-impl).
const MAX_COMPARABLE_TUPLE: usize = 12;

/// A literal's suffix.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Suffix {
    Int(IntTy),
    Float(u8),
}

/// Keep the suffix even when the magnitude exceeds u128, so the range
/// diagnostic can name the written type.
fn integer_literal(text: &str) -> Option<(Option<u128>, Option<Suffix>)> {
    let s: String = text.chars().filter(|c| *c != '_').collect();
    let (radix, body) = if let Some(r) = s.strip_prefix("0x") {
        (16, r)
    } else if let Some(r) = s.strip_prefix("0o") {
        (8, r)
    } else if let Some(r) = s.strip_prefix("0b") {
        (2, r)
    } else {
        (10, s.as_str())
    };
    // a suffix starts at an `i` or `u`, or an `f` in a decimal number
    let cut = body
        .char_indices()
        .find(|(_, c)| *c == 'i' || *c == 'u' || (radix == 10 && *c == 'f'))
        .map_or(body.len(), |(i, _)| i);
    let (digits, suffix) = body.split_at(cut);
    let suffix = match suffix {
        "" => None,
        "f32" => Some(Suffix::Float(32)),
        "f64" => Some(Suffix::Float(64)),
        s => Some(Suffix::Int(IntTy::from_name(s)?)),
    };
    Some((u128::from_str_radix(digits, radix).ok(), suffix))
}

pub(crate) fn int_value(text: &str) -> Option<(u128, Option<Suffix>)> {
    let (value, suffix) = integer_literal(text)?;
    Some((value?, suffix))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum VarKind {
    Any,
    Int,
    Float,
}

#[derive(Clone, Copy, Debug)]
struct Var {
    kind: VarKind,
    bound: Option<Ty>,
    /// a type parameter of a logic function: a runtime value given for
    /// it is its model, whatever its type
    model: bool,
    /// a numeral of logical code that no arithmetic used: it may be a
    /// value of a bounded integer type (`types.logical.snapshot.int`)
    numeral: bool,
}

/// Why an expression is expected to have a type: a place to point at, and
/// what to say of it. The text is made only for an error.
#[derive(Clone, Debug)]
struct Why<'r> {
    file: FileId,
    span: Span,
    reason: Reason<'r>,
}

#[derive(Clone, Copy, Debug)]
enum Reason<'r> {
    /// the type is expected because of what is there
    Plain,
    Returns,
    Annotated,
    Param(&'r str),
    Field(&'r str),
    FirstBranch,
    FirstArm,
    FirstBreak,
    Said(&'static str),
}

impl Reason<'_> {
    /// What to say, where `want` is the type expected.
    fn text(self, want: &str) -> String {
        match self {
            Reason::Plain => format!("`{want}` is expected because of this"),
            Reason::Returns => format!("the function returns `{want}`"),
            Reason::Annotated => format!("annotated as `{want}`"),
            // a function pointer's parameters have no names
            Reason::Param("") => format!("the parameter is `{want}`"),
            Reason::Param(name) => format!("the parameter `{name}` is `{want}`"),
            Reason::Field(name) => format!("the field `{name}` is `{want}`"),
            Reason::FirstBranch => format!("the first branch is `{want}`"),
            Reason::FirstArm => format!("the first arm is `{want}`"),
            Reason::FirstBreak => format!("the first `break` gives `{want}`"),
            Reason::Said(text) => text.to_string(),
        }
    }
}

#[derive(Clone, Debug)]
struct Exp<'r> {
    ty: Ty,
    why: Option<Why<'r>>,
}

#[derive(Clone, Debug)]
struct Local {
    name: String,
    ty: Ty,
    mutable: bool,
    /// how the body holds it: owned, or held by `&` or `&mut` (a
    /// parameter so taken, an alias, a binding of a `match` on a borrow)
    mode: Mode,
    span: Span,
    /// `let x;`: declared without a value, to be assigned one later
    deferred: bool,
    origin: Origin,
}

/// A type a destructure introduced (`gen.any.destructure`).
#[derive(Clone, Copy, Debug)]
struct Opened {
    /// its parameter, `Param(index)`, in the extended scope
    index: u32,
    /// the trait value type it came from, and its binder there
    any: Ty,
    binder: u32,
    /// the block or `match` arm it is in scope in (`gen.any.scope`)
    scope: Span,
    ended: bool,
    /// the pattern that introduces it
    pattern: u32,
}

/// What declared a local: for saying how to make it changeable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Origin {
    Param,
    Receiver,
    /// a `needs` entry
    Need,
    /// a named result
    Result,
    /// `let x = e;` or a pattern of one
    Let,
    /// `let x = &p;`
    Alias,
    /// a binding of a `match` on a borrow
    Match,
}

/// What a method's name finds.
enum Method {
    Fn(FnId, Option<ImplId>),
    /// one exists, and its signature is not declared to this stage
    Unknown,
    /// none; the error is reported
    Missing,
    /// several, each a member of an implementation of one trait at its
    /// own arguments: the call names the trait's member, the trait's
    /// arguments found from the call's (`mod.method.clash`)
    Member(FnId),
}

/// How a struct or enum is read in logical code: as its structural model
/// or as its snapshot.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum View {
    Model,
    Snap,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LoopKind {
    Loop,
    While,
    For,
}

struct LoopCx<'r> {
    kind: LoopKind,
    /// what a `break` gives: what the loop is expected to be, or what its
    /// first `break` gave
    value: Option<Exp<'r>>,
    /// whether a `break` leaves it
    breaks: bool,
    /// its `gives` block (`ops.loop.gives`)
    gives: Option<Node<'r>>,
}

/// The parts of a loop after its head: its `gives`, its body and the
/// `else` block of `while` or `for` (`ops.loop.gives`).
pub(crate) fn loop_parts(n: Node<'_>) -> (Option<Node<'_>>, Option<Node<'_>>, Option<Node<'_>>) {
    let gives = n.child(K::Gives);
    let blocks: Vec<Node<'_>> = match n.kind() {
        K::WhileExpr => n
            .conditional_parts()
            .map(|(_, body, els)| [Some(body), els].into_iter().flatten().collect())
            .unwrap_or_default(),
        // after the head, which may be a block itself
        K::ForExpr => exprs(n).into_iter().skip(1).collect(),
        _ => exprs(n),
    };
    (gives, blocks.first().copied(), blocks.get(1).copied())
}

/// The tail `v # (p, ..)` or `v # {h: p}` of a loop's `else` block, which
/// passes the loop's entries at its exit as a function body's tail passes
/// the function's (`ops.loop.gives`): a `#` list after an expression that
/// is not a call. A call's own entries stay its: `(f(x) # (q)) # (p)`.
pub(crate) fn exit_tail(block: Node<'_>) -> Option<Node<'_>> {
    let last = block.children().filter(|c| !c.is_token()).last()?;
    let e = if last.kind() == K::ExprStmt {
        if last.children().any(|c| c.kind() == K::Semi) {
            return None;
        }
        last.children().find(|c| !c.is_token())?
    } else {
        last
    };
    is_entries_after_value(e).then_some(e)
}

/// Whether `e` is `v # (..)` after a `v` that is not a call: entries
/// passed at an exit, not a call's own.
pub(crate) fn is_entries_after_value(e: Node<'_>) -> bool {
    e.kind() == K::WithPerms
        && first_expr(e).is_some_and(|v| !matches!(v.kind(), K::CallExpr | K::MethodCall))
}

/// Structural operations selected by the checker (partial.partible).
#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
pub enum PartialOp {
    Finish,
    Open,
    Empty,
    Full,
}

/// What a body's check found.
#[derive(Default)]
pub struct FnResult {
    /// with the file each is in
    pub diags: Vec<(FileId, Diagnostic)>,
    /// each local the body binds, with the type found for it
    pub locals: Vec<(Span, String, String)>,
    /// the types found, when asked to keep them
    pub body: Option<Body>,
    /// For a function whose body is not checked as runtime code: the types
    /// found in the logical code of its signature, when asked to keep them.
    pub logical: Option<Body>,
    /// the function each call of the body calls, by the call's node
    pub callees: Vec<(u32, FnId)>,
}

/// The types found in one body, for the stages after this one: of each
/// expression, by its node in the file's tree, and of each local, by the
/// token that declares it. A type made for the body alone is in `local`.
#[derive(Default)]
pub struct Body {
    pub local: Interner,
    pub exprs: FastMap<u32, Ty>,
    /// What each pattern takes apart.
    pub pats: FastMap<u32, Ty>,
    pub locals: FastMap<u32, BodyLocal>,
    /// Resolved declaration and inferred arguments retained for elaboration.
    pub calls: FastMap<u32, BodyCall>,
    /// Checked structural operations, by call node.
    pub partial_conversions: FastMap<u32, PartialOp>,
    /// Concrete dictionaries needed by checked calls and operators in this body.
    pub implementations: Vec<ImplId>,
    /// Opaque argument positions fixed before unifying the call's result.
    pub call_input_indices: FastMap<u32, Vec<usize>>,
    pub lends: FastMap<u32, Lending>,
    /// The expressions of logical code whose `bool` value stands where a
    /// proposition is expected, and is the proposition `b === true`
    /// (`types.logical.bool`), sorted.
    pub props: Vec<u32>,
    /// The expressions of logical code whose `Int` value stands where a
    /// `Nat` is expected: each is converted by std's `to_nat`, its proof
    /// left to search (`types.logical`; issues/narrowing-conversions.md),
    /// sorted.
    pub to_nat: Vec<u32>,
    /// The `needs` entries and the names of proofs that nothing in the
    /// source names, by declaring token, sorted: whether a proof found by
    /// search uses each is elaboration's to say (RFC 0050 U2).
    pub unwritten: Vec<u32>,
    /// The hidden types the body takes apart (`gen.any.destructure`), each
    /// a generic parameter after the signature's, by parameter index.
    pub opened: Vec<BodyOpened>,
}

/// A hidden type a trait value pattern takes apart: the parameter
/// `Param(index)` of the body, which no signature declares.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct BodyOpened {
    /// the pattern `Any::<S>(p)` that introduces it
    pub pattern: u32,
    pub index: u32,
    /// its name in the pattern, or the binder's position name when
    /// unnamed
    pub name: String,
    /// the trait value type taken apart, and the binder there: its bound
    /// gives the parameter's traits and associated types, with every
    /// binder of the pattern replaced by its parameter
    pub any: Ty,
    pub binder: u32,
}

impl CallImpl {
    /// Each implementation it selects, nested ones too.
    fn collect_impls(&self, into: &mut Vec<ImplId>) {
        if let CallImpl::Impl { id, nested, .. } = self {
            into.push(*id);
            for n in nested {
                n.collect_impls(into);
            }
        }
    }

    /// The same, with every type mapped; `None` if one does not map.
    pub(crate) fn map_types(&self, f: &mut impl FnMut(Ty) -> Option<Ty>) -> Option<CallImpl> {
        Some(match self {
            CallImpl::Bound(a) => CallImpl::Bound(TraitApplication {
                interface: a.interface,
                receiver: f(a.receiver)?,
                arguments: a.arguments.iter().map(|t| f(*t)).collect::<Option<_>>()?,
            }),
            CallImpl::Impl { id, args, nested } => CallImpl::Impl {
                id: *id,
                args: args.iter().map(|t| f(*t)).collect::<Option<_>>()?,
                nested: nested
                    .iter()
                    .map(|c| c.map_types(f))
                    .collect::<Option<_>>()?,
            },
        })
    }

    /// The same evidence with each trait and implementation it names
    /// mapped; none if one fails to map.
    pub(crate) fn map_names(
        &self,
        trait_of: &mut impl FnMut(ItemId) -> Option<ItemId>,
        impl_of: &mut impl FnMut(ImplId) -> Option<ImplId>,
    ) -> Option<CallImpl> {
        Some(match self {
            CallImpl::Bound(a) => CallImpl::Bound(TraitApplication {
                interface: trait_of(a.interface)?,
                receiver: a.receiver,
                arguments: a.arguments.clone(),
            }),
            CallImpl::Impl { id, args, nested } => CallImpl::Impl {
                id: impl_of(*id)?,
                args: args.clone(),
                nested: nested
                    .iter()
                    .map(|c| c.map_names(trait_of, impl_of))
                    .collect::<Option<_>>()?,
            },
        })
    }
}

/// The trait and member an operator calls on a type that compares through
/// its own implementation (`ops.trait.compare`): `==` and `!=` call `eq`
/// (`!=` negating it), `<`, `<=`, `>`, `>=` call `lt`, `le`, `gt`, `ge`.
fn comparison_member(op: &str) -> (&'static str, &'static str) {
    match op {
        "<" => ("PartialOrd", "lt"),
        "<=" => ("PartialOrd", "le"),
        ">" => ("PartialOrd", "gt"),
        ">=" => ("PartialOrd", "ge"),
        _ => ("PartialEq", "eq"),
    }
}

/// Whether every implementation named is one of `count`.
fn retain_implementations(into: &mut Vec<ImplId>, selected: impl IntoIterator<Item = ImplId>) {
    for id in selected {
        if !into.contains(&id) {
            into.push(id);
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Lending {
    pub place: u32,
    pub mode: Mode,
}

#[derive(Debug)]
pub struct BodyCall {
    pub function: FnId,
    pub arguments: Vec<Ty>,
    /// The type of each permission entry of the callee's contract at this
    /// call, by the entry's node: its type at the call's arguments, with
    /// the projections known here replaced by their values.
    pub contract: Vec<(u32, Ty)>,
    /// What meets each bound of the callee, in the order of its
    /// `bounds`; `None` when this stage could not find it.
    pub impls: Option<Vec<CallImpl>>,
}

/// What meets one requirement of a call.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum CallImpl {
    /// A bound of the caller, or one it implies: the requirement, in the
    /// caller's terms.
    Bound(TraitApplication),
    /// An implementation at these arguments, with what meets each of its
    /// own bounds.
    Impl {
        id: ImplId,
        args: Vec<Ty>,
        nested: Vec<CallImpl>,
    },
}

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct BodyLocal {
    pub ty: Ty,
    /// owned, or held by `&` or `&mut`
    pub mode: Mode,
    pub mutable: bool,
}

pub(crate) struct Cx<'r> {
    pub foreign: &'r crate::foreign::Values<'r>,
    pub reader: Reader<'r>,
    pub sigs: &'r Sigs,
    pub shared_reference: Option<(ItemId, ItemId)>,
    pub mutable_reference: Option<(ItemId, ItemId)>,
    /// keep the types found: of each local, to be shown, and of each
    /// expression, for the stages after this one
    pub locals: bool,
    /// some implementation's bound fixes an associated type,
    /// `impl<I: Tr<N = U>> ..`, which each use of it must meet
    pub impl_equalities: bool,
}

/// An explicit parameter of a call, with the default it takes if the
/// body's inference leaves it unfixed.
struct CallDefault {
    var: Ty,
    default: Option<Ty>,
    param: String,
    function: String,
    at: Span,
}

struct Fcx<'c, 'r> {
    cx: &'c Cx<'r>,
    /// the written references of the signature and the body that took
    /// defaults
    filled: Vec<Filled>,
    /// the explicit parameters of calls that take their defaults if the
    /// body's inference leaves them unfixed (`gen.param.default.call`)
    call_defaults: Vec<CallDefault>,
    /// what an expression's type took from a default, said by a
    /// diagnostic about it
    default_notes: FastMap<u32, String>,
    file: FileId,
    text: &'r str,
    /// the scope: the function's signature, extended in a body by the
    /// types each destructure of a trait value introduces
    f: std::borrow::Cow<'r, FnSig>,
    /// the function's signature as declared
    sig: &'r FnSig,
    tys: Types<'r>,
    vars: Vec<Var>,
    locals: FastMap<u32, Local>,
    loops: Vec<LoopCx<'r>>,
    /// with the file each is in
    diags: Vec<(FileId, Diagnostic)>,
    /// integer literals to hold to their type's range: where, the type,
    /// the value with its sign
    literals: Vec<(Span, Ty, Option<u128>, bool)>,
    /// Compare the inferred receiver once all numeric defaults and later uses are known.
    /// Each runtime comparison: its key, the comparison or chain it is a
    /// link of, the operator and the operands' type.
    comparisons: Vec<(u32, u32, Span, Ty)>,
    /// the string and float literals patterns compare against, by text
    pattern_literals: Vec<String>,
    /// the type each `let` link takes apart, by the link's node
    link_types: Vec<(u32, Ty)>,
    /// inside a guard: the locals it may not change, the scrutinee's
    /// and the arm's bindings (`ops.match.order`)
    /// what a guard may not change: the scrutinee place, as its root and
    /// field path, and the arm's bindings, whole (`ops.match.order`)
    guarded: Vec<(u32, Vec<String>)>,
    /// negations to hold to signed types
    negations: Vec<(Span, Ty)>,
    /// the expression about to be checked is the function's result: the
    /// value of its body, or of a `return`. An accessor may end in a borrow.
    result: bool,
    common: Common,
    /// the type of each expression checked, when they are kept
    exprs: Vec<(u32, Ty)>,
    pats: Vec<(u32, Ty)>,
    /// `Body::unwritten`
    unwritten: Vec<u32>,
    calls: Vec<(u32, FnId, Vec<Ty>)>,
    partial_conversions: FastMap<u32, PartialOp>,
    /// checking the call of `f(..) # (..)`, which records its target
    contract_call: bool,
    /// the iterator the `for` loop being checked steps (`ops.for.iter`)
    for_iterator: Option<Ty>,
    /// the tails `v # (p)` of loops' `else` blocks about to be checked,
    /// with the loop's `gives` (`ops.loop.gives`)
    exit_tails: Vec<(u32, Option<Node<'r>>)>,
    /// the results `v # (p)` that pass the function's own `gives`: its
    /// body's tail and a `return`'s value (`fn.contract.return`)
    return_tails: Vec<u32>,
    call_input_indices: FastMap<u32, Vec<usize>>,
    lends: FastMap<u32, Lending>,
    /// where a `bool` stands for a proposition
    props: Vec<u32>,
    to_nat: Vec<u32>,
    lending_blocks: FastMap<u32, Span>,
    named_scope_keys: FastMap<u32, (u32, ItemId)>,
    lexical_block: Option<Span>,
    normalizations: FastMap<Ty, Ty>,
    /// checking logical code: a proposition, a quantifier, a proof
    logic: bool,
    /// An immediate argument of a logical call, or one whose signature
    /// is unavailable. Its context does not establish a runtime read.
    logical_arg: Option<u32>,
    /// integer literals of logical code, which are `Nat`s unless something
    /// fixes another type (`types.logical`)
    logic_literals: Vec<(Ty, bool)>,
    /// checking the operation before a `by`: each type is recorded, for
    /// what it owes (`ops.by.ops`)
    by_operands: bool,
    /// The type a constructor about to be checked is expected to have,
    /// where that is the structural model of a runtime struct or enum
    /// (RFC 0044 T6): its arguments are found there, and its parts read
    /// at their models.
    model_expected: Option<Ty>,
    /// the trait value type a call is expected to give, for bare `Any(e)`
    any_expected: Option<Ty>,
    /// each trait value built here (`gen.any.construct`): the call, its
    /// type and the witness found for each binder, checked against the
    /// bounds once the body's types are known
    constructions: Vec<(u32, Ty, Vec<Ty>)>,
    /// each type a destructure introduced (`gen.any.destructure`): its
    /// parameter in the extended scope, the trait value type it came
    /// from, its binder, and the block or arm it is in scope in
    opened: Vec<Opened>,
    /// the `match` arm whose pattern is being checked, if any
    arm_scope: Option<Span>,
    by_types: Vec<(u32, Ty)>,
    /// each `unfold!` of the body, by its call's node, for the access
    /// rules once the call's types are known (`logic.unfold.lookup`)
    unfolds: Vec<(u32, Span)>,
    /// how many of `f.bounds`, after the signature's, the scope's
    /// bounds imply through `where` clauses (`implied_where_bounds`)
    implied_bounds: usize,
}

/// The types made most often, made once.
struct Common {
    unit: Ty,
    bool: Ty,
    unknown: Ty,
    error: Ty,
    never: Ty,
}

/// Generic arguments written at this call, excluding the receiver's
/// own arguments. Shared with typed emission so the two agree.
pub(crate) fn call_generics(n: Node<'_>) -> Option<Node<'_>> {
    if n.kind() == K::MethodCall {
        n.child(K::GenericArgs)
    } else {
        n.children().find(|n| is_expr(n.kind())).and_then(|callee| {
            if callee.kind() == K::QualifiedExpr {
                callee.child(K::GenericArgs)
            } else {
                last_args(callee)
            }
        })
    }
}

pub(crate) fn own_generics(declaration: Node<'_>) -> usize {
    declaration.child(K::Generics).map_or(0, |g| {
        g.children().filter(|p| p.child(K::Ident).is_some()).count()
    })
}

fn is_expr(k: K) -> bool {
    !k.is_token()
        && !matches!(
            k,
            K::Error
                | K::Args
                | K::UsingKey
                | K::MatchArm
                | K::FieldInit
                | K::PathSeg
                | K::GenericArgs
                | K::ValueArgs
                | K::Params
                | K::ClosureParam
                | K::Gives
                | K::PermBinds
        )
        && !is_pattern(k)
        && !crate::items::is_type_node(k)
}

fn is_pattern(k: K) -> bool {
    matches!(
        k,
        K::WildPat
            | K::IdentPat
            | K::LitPat
            | K::RefPat
            | K::TuplePat
            | K::PathPat
            | K::TupleStructPat
            | K::StructPat
            | K::RestPat
            | K::WitnessPat
            | K::BindPat
            | K::OrPat
            | K::RangePat
            | K::SlicePat
            | K::ParenPat
    )
}

fn block_like(k: K) -> bool {
    matches!(
        k,
        K::IfExpr
            | K::MatchExpr
            | K::WhileExpr
            | K::LoopExpr
            | K::ForExpr
            | K::Block
            | K::UsingExpr
    )
}

/// The expressions directly inside a node.
pub(crate) fn exprs(n: Node<'_>) -> Vec<Node<'_>> {
    n.children().filter(|c| is_expr(c.kind())).collect()
}

/// The first expression directly inside a node.
/// The names a pattern binds, by their tokens.
pub(super) fn binders(p: Node<'_>, out: &mut Vec<u32>) {
    if p.kind() == K::IdentPat
        && let Some(n) = p.child(K::Ident)
    {
        out.push(n.index());
    }
    for c in p.children() {
        if is_pattern(c.kind()) {
            binders(c, out);
        } else if c.kind() == K::FieldPat {
            // `name` alone binds the field to `name`
            match c.children().find(|f| is_pattern(f.kind())) {
                Some(sub) => binders(sub, out),
                None => out.extend(c.child(K::Ident).map(|n| n.index())),
            }
        }
    }
}

pub(crate) fn first_expr(n: Node<'_>) -> Option<Node<'_>> {
    n.children().find(|c| is_expr(c.kind()))
}

/// A body written as `{ .. }`: elided, not checked.
pub(crate) fn elided(block: Node<'_>) -> bool {
    let stmts: Vec<Node<'_>> = block.children().filter(|c| !c.is_token()).collect();
    match stmts.as_slice() {
        [s] => {
            let inner = s.children().find(|c| !c.is_token());
            inner.is_some_and(|e| e.kind() == K::RangeExpr && exprs(e).is_empty())
        }
        _ => false,
    }
}

pub(crate) fn check_fn(cx: &Cx<'_>, id: FnId) -> FnResult {
    let sigs = cx.sigs;
    let f = &sigs.fns[id.0 as usize];
    let decl = cx.reader.node(f.file, f.node);
    let block = decl.child(K::Block);
    // where the syntax is wrong, the tree may be the parser's guess; a
    // syntax error inside the declaration is in its own text
    let file = cx.reader.unrecorded().world.file(f.file);
    let span = decl.span();
    if !file.parsed.diags.is_empty()
        && (decl.has_error()
            || file
                .parsed
                .diags
                .iter()
                .any(|d| (span.start..=span.end).contains(&d.primary.span.start)))
    {
        return FnResult::default();
    }
    if let Some(diagnostic) = crate::foreign::function(&cx.reader, cx.foreign, f) {
        return FnResult {
            diags: vec![(f.file, diagnostic)],
            ..FnResult::default()
        };
    }
    let written = block.filter(|b| !elided(*b));
    // a logic fn's body is logical code (`logic.fn`)
    let logic = f.logic && !f.permission_step;
    let names = |tok: u32| cx.reader.def(f.file, tok);
    if written.is_none() && !has_propositions(decl, &names) {
        return FnResult::default();
    }
    let mut fcx = Fcx::new(cx, f);
    fcx.params(decl);
    fcx.signature(decl);
    fcx.measure(decl);
    let Some(body) = written else {
        let mut result = fcx.finish();
        result.logical = result.body.take();
        // the locals listed are a body's
        result.locals.clear();
        return result;
    };
    let why = f.ret_span.map(|span| Why {
        file: f.file,
        span,
        reason: Reason::Returns,
    });
    if logic {
        fcx.logical(|s| s.body(body, f.ret, why));
        fcx.unused_locals(decl);
        let mut result = fcx.finish();
        result.logical = result.body.take();
        return result;
    }
    if let Some(t) = exit_tail(body) {
        fcx.return_tails.push(t.index());
    }
    fcx.body(body, f.ret, why);
    fcx.unused_locals(decl);
    fcx.finish()
}

impl<'c, 'r> Fcx<'c, 'r> {
    /// A checker of code in the scope of `f`: its generics, bounds, `Self`
    /// and owner.
    fn new(cx: &'c Cx<'r>, f: &'r FnSig) -> Self {
        let mut fcx = Fcx {
            cx,
            file: f.file,
            text: cx.reader.text(f.file),
            f: std::borrow::Cow::Borrowed(f),
            sig: f,
            tys: Types::new(&cx.sigs.interner),
            vars: Vec::new(),
            locals: FastMap::default(),
            loops: Vec::new(),
            diags: Vec::new(),
            literals: Vec::new(),
            comparisons: Vec::new(),
            pattern_literals: Vec::new(),
            link_types: Vec::new(),
            guarded: Vec::new(),
            negations: Vec::new(),
            result: false,
            exprs: Vec::new(),
            pats: Vec::new(),
            unwritten: Vec::new(),
            calls: Vec::new(),
            partial_conversions: FastMap::default(),
            contract_call: false,
            for_iterator: None,
            exit_tails: Vec::new(),
            return_tails: Vec::new(),
            call_input_indices: FastMap::default(),
            lends: FastMap::default(),
            props: Vec::new(),
            to_nat: Vec::new(),
            lending_blocks: FastMap::default(),
            named_scope_keys: FastMap::default(),
            lexical_block: None,
            normalizations: FastMap::default(),
            filled: f.filled.clone(),
            call_defaults: Vec::new(),
            default_notes: FastMap::default(),
            logic: false,
            logical_arg: None,
            logic_literals: Vec::new(),
            by_operands: false,
            model_expected: None,
            any_expected: None,
            constructions: Vec::new(),
            opened: Vec::new(),
            arm_scope: None,
            by_types: Vec::new(),
            unfolds: Vec::new(),
            implied_bounds: 0,
            common: Common {
                unit: Ty::default(),
                bool: Ty::default(),
                unknown: Ty::default(),
                error: Ty::default(),
                never: Ty::default(),
            },
        };
        fcx.common = Common {
            unit: fcx.tys.unit(),
            bool: fcx.tys.mk(Kind::Bool),
            unknown: fcx.tys.mk(Kind::Unknown),
            error: fcx.tys.mk(Kind::Error),
            never: fcx.tys.mk(Kind::Never),
        };
        fcx.implied_where_bounds();
        fcx
    }

    /// The `where` bounds the scope's bounds imply, through their traits
    /// and supertraits (`core.check.trait.acyclic`), whose
    /// receiver is not the bound's own receiver (`PartialOrd`'s
    /// `where ModelOf<Self>: PartialOrder` under `T: PartialOrd`): assumed
    /// in the scope as written bounds are (`gen.trait.assoc-bound`). A
    /// supertrait stays implied by its trait.
    fn implied_where_bounds(&mut self) {
        let model = self.cx.sigs.model_trait;
        let mut seen: Vec<TraitApplication> = self.f.bounds.clone();
        let mut todo = seen.clone();
        let mut implied = Vec::new();
        while let Some(b) = todo.pop() {
            // a reported cycle of supertraits (`trait Tr<T>: Tr<(T, T)>`)
            // is cut off
            if seen.len() > 256 {
                break;
            }
            let Some(t) = self.cx.sigs.traits.get(&b.interface) else {
                continue;
            };
            let args: Vec<Ty> = std::iter::once(b.receiver)
                .chain(b.arguments.iter().copied())
                .collect();
            for sup in &t.bounds {
                if Some(sup.interface) == model {
                    continue;
                }
                // a supertrait leads on to its own requirements; an implied
                // bound's own are the solver's to read from its trait, and
                // following them could go on without end
                // (`where Self::Item: Tr`)
                let supertrait = matches!(self.tys.kind(sup.receiver), Kind::Param(0));
                let mut app = TraitApplication {
                    interface: sup.interface,
                    receiver: self.tys.subst(sup.receiver, &args),
                    arguments: sup
                        .arguments
                        .iter()
                        .map(|&a| self.tys.subst(a, &args))
                        .collect(),
                };
                if !supertrait {
                    app.receiver = self.resolved_type(app.receiver);
                    for k in 0..app.arguments.len() {
                        app.arguments[k] = self.resolved_type(app.arguments[k]);
                    }
                }
                if seen.contains(&app) {
                    continue;
                }
                seen.push(app.clone());
                if supertrait {
                    todo.push(app);
                } else {
                    implied.push(app);
                }
            }
        }
        if !implied.is_empty() {
            self.implied_bounds = implied.len();
            self.f.to_mut().bounds.extend(implied);
        }
    }
}

/// The logical code of an implementation's value of an associated type
/// with indices, `type Bound<p: Prop> = @(p && q);`: checked in the
/// implementation's scope, each index a value of the type it is declared
/// with (`gen.assoc`).
pub(crate) fn check_associated(cx: &Cx<'_>, id: ImplId, k: usize) -> FnResult {
    let imp = &cx.sigs.impls[id.0 as usize];
    let a = &imp.associated[k];
    let member = cx.reader.node(imp.file, a.node);
    let (true, Some(ret), Some(value)) = (
        a.indexed,
        a.value,
        member.children().find(|c| is_type_node(c.kind())),
    ) else {
        return FnResult::default();
    };
    let names = |tok: u32| cx.reader.def(imp.file, tok);
    let mut found = Vec::new();
    if value.kind() == K::ProofType {
        found.push(value);
    } else {
        propositions_in(value, &names, &mut found);
    }
    if found.is_empty() {
        return FnResult::default();
    }
    // the implementation's scope; the member yields its value
    let token = cx.reader.node(imp.file, a.token);
    let scope = FnSig {
        name: a.name.clone(),
        file: imp.file,
        node: a.node,
        name_span: token.span(),
        vis: Vis::File,
        visibility_file: imp.file,
        generics: imp.generics.clone(),
        logical_results: Vec::new(),
        logical_tys: Vec::new(),
        receiver: None,
        written_receiver: None,
        params: Vec::new(),
        unit_needs: Vec::new(),
        record_needs: Vec::new(),
        record_gives: Vec::new(),
        contract_tys: Vec::new(),
        ret,
        ret_mode: Mode::Val,
        ret_places: Vec::new(),
        ret_span: None,
        logic: true,
        permission_step: false,
        owner: Some(id),
        self_ty: Some(imp.self_ty),
        trait_owner: None,
        bounds: imp.bounds.clone(),
        equalities: imp.equalities.clone(),
        filled: Vec::new(),
        restated_by: None,
        restates: None,
    };
    let mut fcx = Fcx::new(cx, &scope);
    for index in &a.indices {
        fcx.locals.insert(
            index.decl,
            Local {
                name: index.name.clone(),
                ty: index.ty,
                mutable: false,
                mode: Mode::Val,
                span: cx.reader.node(imp.file, index.decl).span(),
                deferred: false,
                origin: Origin::Param,
            },
        );
    }
    for p in found {
        fcx.proposition(p);
    }
    let mut result = fcx.finish();
    result.logical = result.body.take();
    result.locals.clear();
    result
}

/// The named fields of a struct declaration: each one's name and the
/// type written for it.
pub(crate) fn named_fields<'t>(decl: Node<'t>) -> Vec<(Node<'t>, Node<'t>)> {
    decl.children()
        .filter(|c| c.kind() == K::FieldList)
        .flat_map(|c| c.children())
        .filter(|f| f.kind() == K::Field)
        .filter_map(|f| {
            Some((
                f.child(K::Ident)?,
                f.children().find(|x| is_type_node(x.kind()))?,
            ))
        })
        .collect()
}

/// Type-check expressions outside a function under the same rules as a
/// parameterless body. The scope itself never enters the signature table.
fn item_scope(item: &proverb_resolve::Item, ret: Ty) -> FnSig {
    FnSig {
        name: item.name.clone(),
        file: item.file,
        node: item.node,
        name_span: item.name_span,
        vis: Vis::File,
        visibility_file: item.file,
        generics: Vec::new(),
        logical_results: Vec::new(),
        logical_tys: Vec::new(),
        receiver: None,
        written_receiver: None,
        params: Vec::new(),
        unit_needs: Vec::new(),
        record_needs: Vec::new(),
        record_gives: Vec::new(),
        contract_tys: Vec::new(),
        ret,
        ret_mode: Mode::Val,
        ret_places: Vec::new(),
        ret_span: None,
        logic: false,
        permission_step: false,
        owner: None,
        self_ty: None,
        trait_owner: None,
        bounds: Vec::new(),
        equalities: Vec::new(),
        filled: Vec::new(),
        restated_by: None,
        restates: None,
    }
}

pub(crate) fn check_initializer(cx: &Cx<'_>, id: ItemId, ty: Ty) -> Vec<(FileId, Diagnostic)> {
    let item = cx.reader.resolved().world.item(id);
    let decl = cx.reader.node(item.file, item.node);
    let scope = item_scope(item, ty);
    let mut fcx = Fcx::new(cx, &scope);
    if let Some(init) = decl
        .children()
        .skip_while(|c| c.kind() != K::Eq)
        .find(|c| !c.is_token())
    {
        fcx.check(init, Some(&Exp { ty, why: None }));
    }
    if item.kind == ItemKind::Static && crate::linear(cx.sigs, ty) == Some(true) {
        fcx.report(Diagnostic::new(
            codes::STATIC_LINEAR,
            "a static must implement Discard",
            item.name_span,
            "the value would never be consumed",
        ));
    }
    fcx.finish().diags
}

/// The logical code of a struct's field types, `small: @(n < 100)`:
/// checked in the struct's scope, each field a value of its type
/// (`types.struct.fields`).
pub(crate) fn check_struct(cx: &Cx<'_>, item: ItemId) -> FnResult {
    let adt = &cx.sigs.adts[&item];
    if adt.kind != AdtKind::Struct {
        return FnResult::default();
    }
    let node = cx.reader.resolved().world.item(item).node;
    let decl = cx.reader.node(adt.file, node);
    if decl.kind() != K::StructItem {
        return FnResult::default();
    }
    let names = |tok: u32| cx.reader.def(adt.file, tok);
    let fields = named_fields(decl);
    let mut found = Vec::new();
    for &(_, ty) in &fields {
        // A permission field can depend on siblings in a runtime
        // struct as well as in another permission record.
        if ty.kind() == K::ProofType || value_indexed(ty, &names) {
            found.push(ty);
        } else {
            propositions_in(ty, &names, &mut found);
        }
    }
    let Some(ret) = adt
        .fields
        .first()
        .map(|f| f.ty)
        .filter(|_| !found.is_empty())
    else {
        return FnResult::default();
    };
    // the struct's scope; it yields nothing, so its first field stands for
    // the result
    let scope = FnSig {
        name_span: adt.class_span,
        generics: adt.generics.clone(),
        bounds: adt.bounds.clone(),
        logic: true,
        ..item_scope(cx.reader.resolved().world.item(item), ret)
    };
    let mut fcx = Fcx::new(cx, &scope);
    if let (Some(params), Some(tys)) = (
        crate::items::prop_parameters(decl),
        cx.sigs.props.get(&item),
    ) {
        for ((name, _), &ty) in params.iter().zip(tys) {
            fcx.locals.insert(
                name.index(),
                Local {
                    name: name.text(fcx.text).to_owned(),
                    ty,
                    mutable: false,
                    mode: Mode::Val,
                    span: name.span(),
                    deferred: false,
                    origin: Origin::Param,
                },
            );
        }
    }
    for ((name, _), field) in fields.iter().zip(&adt.fields) {
        fcx.locals.insert(
            name.index(),
            Local {
                name: field.name.clone(),
                ty: field.ty,
                mutable: false,
                mode: Mode::Val,
                span: name.span(),
                deferred: false,
                origin: Origin::Param,
            },
        );
    }
    for p in found {
        fcx.proposition(p);
    }
    let mut result = fcx.finish();
    result.logical = result.body.take();
    result.locals.clear();
    result
}

/// What a token of the file names, as resolution found it.
pub(crate) type Names<'n> = &'n dyn Fn(u32) -> Option<Def>;

/// The propositions (`@( .. )`) written in a node, outermost ones only, in
/// order, and the associated types written with index terms
/// (`A::Bound<{P}>`).
fn propositions_in<'t>(n: Node<'t>, names: Names<'_>, out: &mut Vec<Node<'t>>) {
    for c in n.children().filter(|c| !c.is_token()) {
        if c.kind() == K::ProofType || index_terms(c, names).is_some() || value_indexed(c, names) {
            out.push(c);
        } else {
            propositions_in(c, names, out);
        }
    }
}

/// `P<..>(e, ..)`: a type of an item written with value indices. Those of
/// `Deed` are logical code (`perm.deed`); a type that checking finds is
/// not `Deed` keeps its indices unchecked here.
fn value_indexed(n: Node<'_>, names: Names<'_>) -> bool {
    n.kind() == K::PathType
        && n.child(K::ValueArgs).is_some()
        && n.children()
            .filter(|c| c.kind() == K::PathSeg)
            .last()
            .and_then(|s| s.child(K::Ident))
            .is_some_and(|name| matches!(names(name.index()), Some(Def::Item(_))))
}

/// `T::Name<{e}, p, ..>`: the terms that index an associated type with
/// logical parameters (`gen.assoc`), each a block or a bare name.
pub(crate) fn index_terms<'t>(n: Node<'t>, names: Names<'_>) -> Option<Vec<Node<'t>>> {
    if n.kind() != K::PathType || n.child(K::ValueArgs).is_some() {
        return None;
    }
    let segs: Vec<Node<'_>> = n.children().filter(|c| c.kind() == K::PathSeg).collect();
    let [first, last] = segs[..] else {
        return None;
    };
    if first.child(K::GenericArgs).is_some() || first.child(K::ValueArgs).is_some() {
        return None;
    }
    let name = last.child(K::Ident)?;
    match names(name.index()) {
        Some(Def::Member) => {}
        Some(Def::Local(l)) if l.kind == proverb_resolve::LocalKind::Associated => {}
        _ => return None,
    }
    let terms: Vec<Node<'_>> = last
        .child(K::GenericArgs)?
        .children()
        .filter(|c| !c.is_token())
        .collect();
    let bare = |c: &Node<'_>| {
        c.kind() == K::PathType
            && c.child(K::ValueArgs).is_none()
            && c.children().filter(|s| s.kind() == K::PathSeg).count() == 1
            && c.children()
                .filter(|s| s.kind() == K::PathSeg)
                .all(|s| s.child(K::GenericArgs).is_none())
    };
    (!terms.is_empty() && terms.iter().all(|c| c.kind() == K::Block || bare(c))).then_some(terms)
}

/// The propositions of a declaration outside its body, in order.
fn signature_propositions<'t>(decl: Node<'t>, names: Names<'_>) -> Vec<Node<'t>> {
    let mut out = Vec::new();
    for c in decl
        .children()
        .filter(|c| !c.is_token() && c.kind() != K::Block)
    {
        if c.kind() == K::ProofType {
            out.push(c);
        } else {
            propositions_in(c, names, &mut out);
        }
    }
    out
}

/// Whether a signature holds a proposition.
fn has_propositions(decl: Node<'_>, names: Names<'_>) -> bool {
    !signature_propositions(decl, names).is_empty()
}

impl<'c, 'r> Fcx<'c, 'r> {
    // ---- types ---------------------------------------------------------

    fn mk(&mut self, k: Kind) -> Ty {
        self.tys.mk(k)
    }

    fn unit(&mut self) -> Ty {
        self.common.unit
    }

    fn bool(&mut self) -> Ty {
        self.common.bool
    }

    fn unknown(&mut self) -> Ty {
        self.common.unknown
    }

    fn error_ty(&mut self) -> Ty {
        self.common.error
    }

    fn never(&mut self) -> Ty {
        self.common.never
    }

    fn fresh(&mut self, kind: VarKind) -> Ty {
        self.vars.push(Var {
            kind,
            bound: None,
            model: false,
            numeral: false,
        });
        self.mk(Kind::Var(self.vars.len() as u32 - 1))
    }

    fn shallow(&self, mut t: Ty) -> Ty {
        while let Kind::Var(i) = self.tys.kind(t) {
            match self.vars[i as usize].bound {
                Some(b) => t = b,
                None => break,
            }
        }
        t
    }

    fn kind(&self, t: Ty) -> Kind {
        let t = self.shallow(t);
        self.tys.kind(t)
    }

    /// The type with every bound variable replaced.
    fn zonk(&mut self, t: Ty) -> Ty {
        let t = self.shallow(t);
        let each = |s: &mut Self, l: List| {
            let parts: Vec<Ty> = s.tys.list(l).to_vec();
            let parts: Vec<Ty> = parts.into_iter().map(|t| s.zonk(t)).collect();
            s.tys.mk_list(&parts)
        };
        match self.tys.kind(t) {
            Kind::Tuple(l) => {
                let l = each(self, l);
                self.mk(Kind::Tuple(l))
            }
            Kind::Array(e, n) => {
                let e = self.zonk(e);
                let n = n.map(|n| self.zonk(n));
                self.mk(Kind::Array(e, n))
            }
            Kind::Slice(e) => {
                let e = self.zonk(e);
                self.mk(Kind::Slice(e))
            }
            Kind::Arrow(a, b) => {
                let a = self.zonk(a);
                let b = self.zonk(b);
                self.mk(Kind::Arrow(a, b))
            }
            Kind::FnPtr(l, r, ext) => {
                let l = each(self, l);
                let r = self.zonk(r);
                self.mk(Kind::FnPtr(l, r, ext))
            }
            Kind::Lent(t, m) => {
                let t = self.zonk(t);
                self.mk(Kind::Lent(t, m))
            }
            Kind::Adt(id, l) => {
                let l = each(self, l);
                self.mk(Kind::Adt(id, l))
            }
            Kind::Std(s, l) => {
                let l = each(self, l);
                self.mk(Kind::Std(s, l))
            }
            Kind::Associated(id, m, l) => {
                let l = each(self, l);
                self.mk(Kind::Associated(id, m, l))
            }
            // a trait value type met with a witness still to be inferred
            Kind::Any(l, b) => {
                let l = each(self, l);
                let b = self.zonk(b);
                self.mk(Kind::Any(l, b))
            }
            Kind::Hidden(l, flags) => {
                let l = each(self, l);
                self.mk(Kind::Hidden(l, flags))
            }
            Kind::Trait(id, l) => {
                let l = each(self, l);
                self.mk(Kind::Trait(id, l))
            }
            Kind::HiddenValue(v) => {
                let v = self.zonk(v);
                self.mk(Kind::HiddenValue(v))
            }
            Kind::Equal(a, b) => {
                let a = self.zonk(a);
                let b = self.zonk(b);
                self.mk(Kind::Equal(a, b))
            }
            _ => t,
        }
    }

    fn occurs(&self, v: u32, t: Ty) -> bool {
        let t = self.shallow(t);
        match self.tys.kind(t) {
            Kind::Var(w) => w == v,
            Kind::Tuple(l)
            | Kind::Adt(_, l)
            | Kind::Std(_, l)
            | Kind::Associated(_, _, l)
            | Kind::Hidden(l, _)
            | Kind::Trait(_, l) => self.tys.list(l).iter().any(|t| self.occurs(v, *t)),
            Kind::Array(e, n) => self.occurs(v, e) || n.is_some_and(|n| self.occurs(v, n)),
            Kind::Slice(e) | Kind::HiddenValue(e) | Kind::Lent(e, _) => self.occurs(v, e),
            Kind::Arrow(a, b) | Kind::Equal(a, b) => self.occurs(v, a) || self.occurs(v, b),
            Kind::Any(l, b) | Kind::FnPtr(l, b, _) => {
                self.tys.list(l).iter().any(|t| self.occurs(v, *t)) || self.occurs(v, b)
            }
            _ => false,
        }
    }

    /// A value where a logical type is expected stands for its model
    /// (`types.logical.model.structural`): an unsigned integer or a `char`
    /// is a `Nat`, any integer and a `Nat` an `Int`, and a `bool` a
    /// proposition.
    fn by_model(&self, found: Ty, expected: Ty) -> bool {
        matches!(
            (self.kind(found), self.kind(expected)),
            (Kind::Int(i), Kind::Nat) if !i.signed()
        ) || matches!(
            (self.kind(found), self.kind(expected)),
            (Kind::Char, Kind::Nat)
                | (Kind::Int(_) | Kind::Nat | Kind::Char, Kind::LogicInt)
                | (Kind::Bool, Kind::Prop)
        )
    }

    fn fits(&self, var: u32, t: Ty) -> bool {
        let v = self.vars[var as usize];
        match v.kind {
            VarKind::Any => true,
            // a number written where a logical number is expected is one
            VarKind::Int => match self.tys.kind(t) {
                Kind::Int(_) | Kind::Nat | Kind::LogicInt => true,
                // a numeral where a bounded integer is expected is one
                // (`types.logical.snapshot.int`)
                Kind::Std(Std::Snap, l) => {
                    v.numeral && matches!(self.tys.kind(self.tys.at(l, 0)), Kind::Int(_))
                }
                _ => false,
            },
            VarKind::Float => matches!(self.tys.kind(t), Kind::Float(_)),
        }
    }

    fn resolved_type(&mut self, t: Ty) -> Ty {
        let t = self.projections_resolved(t);
        match self.tys.kind(t) {
            Kind::Std(Std::Snap, l) => {
                let arg = self.tys.at(l, 0);
                let arg = self.resolved_type(arg);
                self.snap(arg)
            }
            _ => t,
        }
    }

    /// `Snap<t>`, reduced where it is not a type of its own
    /// (`types.logical.snapshot`).
    fn snap(&mut self, t: Ty) -> Ty {
        let mut t = self.shallow(t);
        // a pointer-sized integer's snapshot is the bounded integer of the
        // target's width
        if let Kind::Int(i @ (IntTy::Usize | IntTy::Isize)) = self.tys.kind(t) {
            let bits = i.bits(self.cx.sigs.target);
            let fixed = IntTy::ALL
                .into_iter()
                .find(|f| {
                    !matches!(f, IntTy::Usize | IntTy::Isize)
                        && f.signed() == i.signed()
                        && f.bits(self.cx.sigs.target) == bits
                })
                .unwrap_or(i);
            t = self.mk(Kind::Int(fixed));
        }
        let adts = &self.cx.sigs.adts;
        crate::snap_of(
            &mut self.tys,
            |id| adts.get(&id).is_some_and(|a| a.logical),
            self.cx.sigs.model_trait,
            &self.f.generics,
            t,
        )
    }

    fn projections_resolved(&mut self, t: Ty) -> Ty {
        let t = self.shallow(t);
        fn contains(cx: &Fcx<'_, '_>, t: Ty) -> bool {
            let store = &cx.tys;
            match cx.kind(t) {
                Kind::Associated(..) => true,
                Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => {
                    (0..store.len(l)).any(|i| contains(cx, store.at(l, i)))
                }
                Kind::Array(t, _) | Kind::Slice(t) | Kind::Lent(t, _) => contains(cx, t),
                Kind::Arrow(a, b) => contains(cx, a) || contains(cx, b),
                Kind::FnPtr(l, r, _) => {
                    (0..store.len(l)).any(|i| contains(cx, store.at(l, i))) || contains(cx, r)
                }
                _ => false,
            }
        }
        if !contains(self, t) {
            return t;
        }
        let t = self.zonk(t);
        if let Some(result) = self.normalizations.get(&t) {
            return *result;
        }
        let written = t;
        // what a bound in scope fixes, `T: Tr<N = U>`, first
        let t = self.equalities_applied(t);
        // A callee's associated equality can acquire a concrete
        // receiver only after substituting the call arguments. Apply
        // the same closed projection as for a written Partial<T>.
        // This does not supply evidence for the trait requirement.
        let t = crate::partial::projection(&self.cx.reader, &mut self.tys, t);
        match crate::queries::normalize(&self.cx.reader, self.cx.sigs, &mut self.tys, &self.f, t) {
            Ok(result) => {
                let result = self.equalities_applied(result);
                self.normalizations.insert(written, result);
                result
            }
            // the trait solver cannot represent every projection (a
            // logical associated type, a trait whose `Self` must have a
            // model); a projection whose implementation is known exactly,
            // as for `direct_evidence`, still has that implementation's value
            Err(_) => {
                let result =
                    crate::projection::direct(self.cx.sigs, &mut self.tys, self.f.owner, t);
                self.normalizations.insert(written, result);
                result
            }
        }
    }

    /// `t` with each projection a bound in scope fixes, `T: Tr<N = U>`,
    /// replaced by what it is fixed to.
    fn equalities_applied(&mut self, t: Ty) -> Ty {
        if self.f.equalities.is_empty() {
            return t;
        }
        let t = self.shallow(t);
        if let Some(e) = self.f.equalities.iter().find(|e| e.projection == t) {
            let value = e.value;
            return self.equalities_applied(value);
        }
        let each = |s: &mut Self, l: List| {
            let parts: Vec<Ty> = s.tys.list(l).to_vec();
            let parts: Vec<Ty> = parts.into_iter().map(|p| s.equalities_applied(p)).collect();
            s.tys.mk_list(&parts)
        };
        let k = match self.tys.kind(t) {
            Kind::Associated(i, m, l) => Kind::Associated(i, m, each(self, l)),
            Kind::Tuple(l) => Kind::Tuple(each(self, l)),
            Kind::Adt(i, l) => Kind::Adt(i, each(self, l)),
            Kind::Std(s, l) => Kind::Std(s, each(self, l)),
            Kind::Array(e, n) => Kind::Array(self.equalities_applied(e), n),
            Kind::Slice(e) => Kind::Slice(self.equalities_applied(e)),
            Kind::Arrow(a, b) => {
                let a = self.equalities_applied(a);
                Kind::Arrow(a, self.equalities_applied(b))
            }
            Kind::FnPtr(l, r, ext) => {
                let l = each(self, l);
                Kind::FnPtr(l, self.equalities_applied(r), ext)
            }
            Kind::Lent(e, m) => Kind::Lent(self.equalities_applied(e), m),
            _ => return t,
        };
        let out = self.mk(k);
        // a projection whose parts were fixed may be fixed itself
        if out != t && matches!(k, Kind::Associated(..)) {
            return self.equalities_applied(out);
        }
        out
    }

    fn final_type(&mut self, t: Ty) -> Ty {
        let t = self.zonk(t);
        self.resolved_type(t)
    }

    fn unify(&mut self, a: Ty, b: Ty) -> bool {
        let (a, b) = (self.resolved_type(a), self.resolved_type(b));
        if a == b {
            return true;
        }
        let (ka, kb) = (self.tys.kind(a), self.tys.kind(b));
        match (ka, kb) {
            // a variable that meets a type nothing is known of becomes it,
            // so that what follows is not checked against a guess
            (Kind::Unknown | Kind::Error, Kind::Var(i)) => {
                self.vars[i as usize].bound = Some(a);
                true
            }
            (Kind::Var(i), Kind::Unknown | Kind::Error) => {
                self.vars[i as usize].bound = Some(b);
                true
            }
            (Kind::Unknown | Kind::Error, _) | (_, Kind::Unknown | Kind::Error) => true,
            (Kind::Var(i), Kind::Var(j)) => {
                let (vi, vj) = (self.vars[i as usize].kind, self.vars[j as usize].kind);
                let kind = match (vi, vj) {
                    (VarKind::Any, k) | (k, VarKind::Any) => k,
                    (k, l) if k == l => k,
                    _ => return false,
                };
                let numeral = match (vi, vj) {
                    (VarKind::Any, _) => self.vars[j as usize].numeral,
                    (_, VarKind::Any) => self.vars[i as usize].numeral,
                    _ => self.vars[i as usize].numeral && self.vars[j as usize].numeral,
                };
                self.vars[j as usize].kind = kind;
                self.vars[j as usize].numeral = numeral;
                self.vars[i as usize].bound = Some(b);
                true
            }
            (Kind::Var(i), _) => {
                if self.fits(i, b) && !self.occurs(i, b) {
                    self.vars[i as usize].bound = Some(b);
                    true
                } else {
                    false
                }
            }
            (_, Kind::Var(j)) => {
                if self.fits(j, a) && !self.occurs(j, a) {
                    self.vars[j as usize].bound = Some(a);
                    true
                } else {
                    false
                }
            }
            (Kind::Tuple(x), Kind::Tuple(y)) => self.unify_lists(x, y),
            (Kind::Array(x, n), Kind::Array(y, m)) => {
                n.zip(m).is_none_or(|(n, m)| self.unify(n, m)) && self.unify(x, y)
            }
            (Kind::Slice(x), Kind::Slice(y)) => self.unify(x, y),
            // a proposition is outside a proof type's identity: the kernel
            // decides whether two are the same
            (Kind::Proof, Kind::Proof) => true,
            (Kind::Arrow(x, y), Kind::Arrow(z, w)) => self.unify(x, z) && self.unify(y, w),
            (Kind::Adt(i, x), Kind::Adt(j, y)) if i == j => self.unify_lists(x, y),
            (Kind::Std(s, x), Kind::Std(t, y)) if s == t => self.unify_lists(x, y),
            // trait value types: binders by position, bounds in their order
            (Kind::Any(x, a), Kind::Any(y, b)) => self.unify_lists(x, y) && self.unify(a, b),
            (Kind::Hidden(x, f), Kind::Hidden(y, g)) if f == g => self.unify_lists(x, y),
            (Kind::Trait(i, x), Kind::Trait(j, y)) if i == j => self.unify_lists(x, y),
            (Kind::HiddenValue(x), Kind::HiddenValue(y)) => self.unify(x, y),
            (Kind::Equal(x, y), Kind::Equal(z, w)) => self.unify(x, z) && self.unify(y, w),
            // `fn.pointer.extern`: nothing converts between the two
            (Kind::FnPtr(x, a, e), Kind::FnPtr(y, b, f)) if e == f => {
                self.unify_lists(x, y) && self.unify(a, b)
            }
            (Kind::Lent(x, m), Kind::Lent(y, n)) if m == n => self.unify(x, y),
            (Kind::Associated(i, m, _), Kind::Associated(j, n, _)) if i == j && m == n => {
                // Outputs are not injective: never infer a receiver or trait
                // argument by unifying two associated results backwards.
                self.zonk(a) == self.zonk(b)
            }
            _ => false,
        }
    }

    fn unify_lists(&mut self, x: List, y: List) -> bool {
        let n = self.tys.list(x).len();
        n == self.tys.list(y).len()
            && (0..n).all(|i| {
                let (a, b) = (self.tys.list(x)[i], self.tys.list(y)[i]);
                self.unify(a, b)
            })
    }

    /// A type that goes where nothing is known: what it holds is not
    /// checked against a guess later.
    fn absorb(&mut self, t: Ty) {
        let u = self.unknown();
        self.unify(t, u);
    }

    fn show(&mut self, t: Ty) -> String {
        let t = self.zonk(t);
        self.show_zonked(t)
    }

    fn show_zonked(&self, t: Ty) -> String {
        self.show_at(t, 0)
    }

    /// A type as written, inside `level` trait value types.
    fn show_at(&self, t: Ty, level: u32) -> String {
        let list = |s: &Self, l: List| -> Vec<String> {
            s.tys.list(l).iter().map(|t| s.show_at(*t, level)).collect()
        };
        match self.tys.kind(t) {
            Kind::Int(i) => i.name().to_string(),
            Kind::Float(w) => format!("f{w}"),
            Kind::Bool => "bool".to_string(),
            Kind::Char => "char".to_string(),
            Kind::Str => "str".to_string(),
            Kind::Tuple(l) => {
                let parts = list(self, l);
                if parts.len() == 1 {
                    format!("({},)", parts[0])
                } else {
                    format!("({})", parts.join(", "))
                }
            }
            Kind::ConstLen(n) => n.to_string(),
            Kind::Array(e, Some(n)) => {
                format!("[{}; {}]", self.show_at(e, level), self.show_at(n, level))
            }
            Kind::Array(e, None) => format!("[{}; _]", self.show_at(e, level)),
            Kind::Slice(e) => format!("[{}]", self.show_at(e, level)),
            Kind::Adt(id, l) => {
                let name = &self.cx.reader.item(id).name;
                let args = list(self, l);
                if args.is_empty() {
                    name.clone()
                } else {
                    format!("{name}<{}>", args.join(", "))
                }
            }
            Kind::Std(s, l) if list(self, l).is_empty() => s.name().to_string(),
            // a permission, as it is written: `Alive(k)`
            Kind::Std(Std::Alive, l) => format!("Alive({})", list(self, l).join(", ")),
            Kind::Std(s, l) => format!("{}<{}>", s.name(), list(self, l).join(", ")),
            Kind::Nat => "Nat".to_string(),
            Kind::LogicInt => "Int".to_string(),
            Kind::Prop => "Prop".to_string(),
            Kind::Proof => "@(..)".to_string(),
            Kind::Arrow(a, b) => {
                format!("{} -> {}", self.show_at(a, level), self.show_at(b, level))
            }
            Kind::FnPtr(l, r, ext) => {
                let ret = match self.kind(r) {
                    Kind::Tuple(u) if self.tys.list(u).is_empty() => String::new(),
                    _ => format!(" -> {}", self.show_at(r, level)),
                };
                let ext = if ext { "extern " } else { "" };
                format!("{ext}fn({}){ret}", list(self, l).join(", "))
            }
            Kind::Lent(t, m) => {
                let amp = if m { "&mut " } else { "&" };
                format!("{amp}{}", self.show_at(t, level))
            }
            Kind::Associated(id, member, l) => {
                let tr = self.cx.reader.item(id);
                let member = self
                    .cx
                    .reader
                    .node(tr.file, member)
                    .text(self.cx.reader.text(tr.file));
                let parts = list(self, l);
                let trait_name = if parts.len() == 1 {
                    tr.name.clone()
                } else {
                    format!("{}<{}>", tr.name, parts[1..].join(", "))
                };
                format!("<{} as {trait_name}>::{member}", parts[0])
            }
            Kind::Param(i) => self
                .f
                .generics
                .get(i as usize)
                .map_or_else(|| "_".to_string(), |g| g.name.clone()),
            Kind::ScopedIndex(..) => "the scope's lifetime".into(),
            Kind::LocalIndex(decl, _) => self
                .locals
                .get(&decl)
                .map_or_else(|| "a logical index".into(), |local| local.name.clone()),
            Kind::Never => "!".to_string(),
            Kind::Var(i) => match self.vars[i as usize].kind {
                VarKind::Int => "{integer}".to_string(),
                VarKind::Float => "{float}".to_string(),
                VarKind::Any => "_".to_string(),
            },
            Kind::Unknown | Kind::Error => "_".to_string(),
            Kind::Any(l, b) => {
                let binders: Vec<String> = self
                    .tys
                    .list(l)
                    .iter()
                    .enumerate()
                    .map(|(i, &h)| {
                        let name = binder_name(level, i as u32);
                        match self.tys.kind(h) {
                            Kind::HiddenValue(t) => {
                                format!("{name}: {}", self.show_at(t, level + 1))
                            }
                            _ => format!("{name}: {}", self.show_at(h, level + 1)),
                        }
                    })
                    .collect();
                format!(
                    "Any<|{}| -> {}>",
                    binders.join(", "),
                    self.show_at(b, level + 1)
                )
            }
            Kind::Hidden(l, flags) => {
                // each equality is written in its trait's arguments,
                // `Source<Item = u32>`
                let entries = self.tys.list(l).to_vec();
                let mut parts = Vec::new();
                for &e in &entries {
                    let Kind::Trait(id, args) = self.tys.kind(e) else {
                        continue;
                    };
                    let mut shown = list(self, args);
                    for &q in &entries {
                        if let Kind::Equal(projection, value) = self.tys.kind(q)
                            && let Kind::Associated(tr, member, _) = self.tys.kind(projection)
                            && tr == id
                        {
                            let file = self.cx.reader.item(tr).file;
                            let name = self
                                .cx
                                .reader
                                .node(file, member)
                                .text(self.cx.reader.text(file));
                            shown.push(format!("{name} = {}", self.show_at(value, level)));
                        }
                    }
                    let name = &self.cx.reader.item(id).name;
                    parts.push(if shown.is_empty() {
                        name.clone()
                    } else {
                        format!("{name}<{}>", shown.join(", "))
                    });
                }
                if flags & HIDDEN_COPY != 0 {
                    parts.push("Copy".into());
                }
                if flags & HIDDEN_LOGICAL != 0 {
                    parts.push("Logical".into());
                }
                if flags & HIDDEN_LINEAR != 0 {
                    parts.push("?Discard".into());
                }
                parts.join(" + ")
            }
            Kind::HiddenValue(t) => self.show_at(t, level),
            Kind::Trait(id, l) => {
                let name = &self.cx.reader.item(id).name;
                let args = list(self, l);
                if args.is_empty() {
                    name.clone()
                } else {
                    format!("{name}<{}>", args.join(", "))
                }
            }
            Kind::Equal(a, b) => format!("{} = {}", self.show_at(a, level), self.show_at(b, level)),
            Kind::BoundVar(depth, i) => binder_name(level.saturating_sub(depth + 1), i),
        }
    }

    // ---- reporting -----------------------------------------------------

    fn report(&mut self, d: Diagnostic) {
        self.diags.push((self.file, d));
    }

    fn source_of(&self, file: FileId) -> Source<'r> {
        let f = self.cx.reader.resolved().world.file(file);
        Source::new(&f.path, &f.text)
    }

    /// Point at a place that bears on an error, in this file or another.
    fn point(&self, d: Diagnostic, file: FileId, span: Span, label: String) -> Diagnostic {
        if file == self.file {
            d.also(span, label)
        } else {
            d.related(&self.source_of(file), span, label)
        }
    }

    /// A field whose type is an argument a written type took from a
    /// default.
    fn note_default_field(&mut self, n: Node<'r>, base: Ty, position: usize, ty: Ty) {
        let base = self.zonk(base);
        let Some((written, name)) = self.filled.iter().find_map(|f| {
            (f.full == base)
                .then(|| f.args.iter().find(|(i, _, _)| *i == position))
                .flatten()
                .map(|(_, name, _)| (self.written(f), name.clone()))
        }) else {
            return;
        };
        let note = format!(
            "`{}` is `{name}` of `{written}`, from the default",
            self.show_zonked(ty)
        );
        self.default_notes.insert(n.index(), note);
    }

    fn written(&self, f: &Filled) -> String {
        let text = self.cx.reader.text(f.file);
        text[f.at.start as usize..f.at.end as usize].to_string()
    }

    /// The notes of a diagnostic about an expression and the types it
    /// shows, for each argument taken from a default
    /// (`gen.param.default.call`).
    fn default_notes(&mut self, mut d: Diagnostic, n: Node<'r>, shown: &[Ty]) -> Diagnostic {
        if let Some(note) = self.default_notes.get(&n.index()) {
            d = d.note(note.clone());
        }
        let shown: Vec<Ty> = shown.iter().map(|&t| self.zonk(t)).collect();
        let mut seen = Vec::new();
        for k in 0..self.filled.len() {
            let full = self.filled[k].full;
            if seen.contains(&full) || !shown.iter().any(|&t| self.contains_ty(t, full)) {
                continue;
            }
            seen.push(full);
            let f = self.filled[k].clone();
            let taken: Vec<String> = f
                .args
                .iter()
                .map(|(_, name, t)| {
                    format!("`{}` from the default of `{name}`", self.show_zonked(*t))
                })
                .collect();
            d = d.note(format!(
                "`{}` is `{}`, with {}",
                self.written(&f),
                self.show_zonked(full),
                taken.join(" and ")
            ));
        }
        d
    }

    fn contains_ty(&self, t: Ty, part: Ty) -> bool {
        if t == part {
            return true;
        }
        match self.tys.kind(t) {
            Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => {
                self.tys.list(l).iter().any(|&t| self.contains_ty(t, part))
            }
            Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) => self.contains_ty(e, part),
            Kind::Arrow(a, b) => self.contains_ty(a, part) || self.contains_ty(b, part),
            Kind::FnPtr(l, r, _) => {
                self.tys.list(l).iter().any(|&t| self.contains_ty(t, part))
                    || self.contains_ty(r, part)
            }
            _ => false,
        }
    }

    fn mismatch(&mut self, n: Node<'r>, exp: &Exp<'r>, found: Ty) {
        let (want, got) = (self.show(exp.ty), self.show(found));
        let (kw, kg) = (self.kind(exp.ty), self.kind(found));
        let mismatched_items = match (&kw, &kg) {
            (Kind::Adt(want, _), Kind::Adt(got, _)) if want != got => {
                let world = &self.cx.reader.resolved().world;
                let (want, got) = (world.item(*want), world.item(*got));
                let differing_crates =
                    world.module(want.module).package != world.module(got.module).package;
                (world.has_manifests() && differing_crates && want.name == got.name)
                    .then_some((want, got))
            }
            _ => None,
        };
        let message = if let Some((_, got)) = mismatched_items {
            format!(
                "{} belongs to a different resolved package instance",
                got.name
            )
        } else {
            format!("expected `{want}`, found `{got}`")
        };
        let mut d = Diagnostic::new(
            codes::MISMATCH,
            message,
            n.span(),
            format!("this is `{got}`"),
        );
        if let Some(why) = &exp.why {
            let text = why.reason.text(&want);
            d = self.point(d, why.file, why.span, text);
        }
        if let Some((want, got)) = mismatched_items {
            d = self.point(
                d,
                want.file,
                want.name_span,
                "expected type declared here".into(),
            );
            d = self.point(
                d,
                got.file,
                got.name_span,
                "provided type declared here".into(),
            );
        }
        d = self.default_notes(d, n, &[exp.ty, found]);
        if let (Kind::Int(to), Kind::Int(from)) = (kw, kg) {
            d = self.int_help(d, n, from, to);
        }
        self.report(d);
    }

    /// How to make an integer of one type an integer of another.
    fn int_help(&self, mut d: Diagnostic, n: Node<'r>, from: IntTy, to: IntTy) -> Diagnostic {
        let name = to.name();
        // a literal with a suffix is written with the other one
        if n.kind() == K::Lit
            && let Some(tok) = n.child(K::Int)
            && let Some((value, Some(Suffix::Int(_)))) = int_value(tok.text(self.text))
            && value <= to.max(self.cx.sigs.target)
        {
            let text = tok.text(self.text);
            // the suffix starts at its letter; no digit of any radix is `i` or `u`
            let cut = text.rfind(['i', 'u']).unwrap_or(text.len());
            return d.fix(
                format!("write it as a `{name}`"),
                tok.span(),
                format!("{}{name}", &text[..cut]),
            );
        }
        let always = from.min(self.cx.sigs.target) >= to.min(self.cx.sigs.target)
            && from.max(self.cx.sigs.target) <= to.max(self.cx.sigs.target);
        let text = if always {
            format!(
                "convert it with `as {name}`; every `{}` is a `{name}`",
                from.name()
            )
        } else {
            format!(
                "convert it with `as {name}`, which aborts when the value does not fit; `{name}::truncate` and `{name}::try_from` do not abort"
            )
        };
        let span = n.span();
        // an operand of an operator is put in parentheses first
        let simple = matches!(
            n.kind(),
            K::PathExpr
                | K::FieldExpr
                | K::CallExpr
                | K::MethodCall
                | K::IndexExpr
                | K::ParenExpr
                | K::Lit
        );
        let edits = if simple {
            vec![Edit {
                span: Span::at(span.end),
                replacement: format!(" as {name}"),
            }]
        } else {
            vec![
                Edit {
                    span: Span::at(span.start),
                    replacement: "(".to_string(),
                },
                Edit {
                    span: Span::at(span.end),
                    replacement: format!(") as {name}"),
                },
            ]
        };
        d.help.push(Help { text, edits });
        d
    }

    fn expect(&mut self, n: Node<'r>, found: Ty, exp: Option<&Exp<'r>>) {
        // a projection known here is its value, as `<u32 as Model>::M` is
        // `Nat` (`types.logical.model.replace`)
        let ety = exp.map(|e| self.resolved_type(e.ty));
        let found = self.resolved_type(found);
        // in logical code a runtime value is its model: where an unknown
        // type is expected, as a generic parameter's, it is the model's
        // (`types.logical.model.structural`)
        let found = match ety {
            Some(ety) if self.logic && self.unknown_var(ety) && !self.logic_result(n) => {
                let any = matches!(self.tys.kind(self.shallow(ety)), Kind::Var(i) if self.vars[i as usize].model);
                self.scalar_model(found, any).unwrap_or(found)
            }
            _ => found,
        };
        if let Some(ety) = ety
            && self.logic
            && self.kind(found) == Kind::Bool
            && self.kind(ety) == Kind::Prop
        {
            self.props.push(n.index());
        }
        // an `Int` where a `Nat` is expected is converted, with a proof
        // that it is not negative (issues/narrowing-conversions.md)
        if let Some(ety) = ety
            && self.logic
            && self.int_at_nat(found, ety)
            && self.cx.reader.std().lang_item("int.to_nat").is_some()
        {
            self.to_nat.push(n.index());
            return;
        }
        if let (Some(exp), Some(ety)) = (exp, ety)
            && self.shallow(found) != self.common.never
            && !self.by_model(found, ety)
            && !(self.logic && self.numbers_known(found, ety))
            && !self.unify(found, ety)
            && !self.own_model(found, ety)
            && !(self.logic && self.stands_for(found, ety))
        {
            self.mismatch(
                n,
                &Exp {
                    ty: ety,
                    why: exp.why.clone(),
                },
                found,
            );
        }
    }

    fn why(&self, span: Span, reason: Reason<'r>) -> Option<Why<'r>> {
        Some(Why {
            file: self.file,
            span,
            reason,
        })
    }

    // ---- the signature ---------------------------------------------------

    fn params(&mut self, decl: Node<'r>) {
        let f = self.sig;
        if let Some((mode, tok)) = f.receiver {
            let self_ty = f
                .written_receiver
                .or(f.self_ty)
                .unwrap_or_else(|| self.unknown());
            let span = self.cx.reader.node(self.file, tok).span();
            self.locals.insert(
                tok,
                Local {
                    name: "self".to_string(),
                    ty: self_ty,
                    mutable: mode == Mode::Mut,
                    mode,
                    span,
                    deferred: false,
                    origin: Origin::Receiver,
                },
            );
        }
        for p in &f.params {
            let span = self.cx.reader.node(self.file, p.decl).span();
            self.locals.insert(
                p.decl,
                Local {
                    name: p.name.clone(),
                    ty: p.ty,
                    mutable: p.mutable || p.mode == Mode::Mut,
                    mode: p.mode,
                    span,
                    deferred: false,
                    origin: Origin::Param,
                },
            );
        }
        for entry in decl.child(K::Needs).into_iter().flat_map(|n| n.children()) {
            let Some(name) = entry.child(K::Ident) else {
                continue;
            };
            let (mode, ty) = if let Some(mode) = crate::items::unit_need(entry) {
                (mode, self.common.unit)
            } else if entry.child(K::ProofType).is_some() {
                (Mode::Val, self.mk(Kind::Proof))
            } else if let Some(need) = f
                .record_needs
                .iter()
                .find(|need| need.node == entry.index())
            {
                (need.mode, need.ty)
            } else {
                let Some(path) = entry
                    .child(K::PathType)
                    .or_else(|| entry.child(K::RefType)?.child(K::PathType))
                else {
                    continue;
                };
                let represented_permission = last_segment(path)
                    .and_then(|token| self.cx.reader.def(self.file, token.index()))
                    .is_some_and(|def| {
                        matches!(def, Def::Item(id)
                        if self.cx.reader.resolved().world.is_std_item(id, "lifetime", "Alive")
                            || self.cx.reader.resolved().world.is_lang(id, "deed")
                            || self.cx.sigs.has_permission_indices(id))
                    });
                if !represented_permission {
                    continue;
                }
                let mode = match entry.child(K::RefType) {
                    Some(reference) if reference.child(K::Mut).is_some() => Mode::Mut,
                    Some(_) => Mode::Shr,
                    None => Mode::Val,
                };
                (mode, self.lower(path))
            };
            self.locals.insert(
                name.index(),
                Local {
                    name: name.text(self.text).to_owned(),
                    ty,
                    mutable: mode == Mode::Mut,
                    mode,
                    span: name.span(),
                    deferred: false,
                    origin: Origin::Need,
                },
            );
        }
    }

    /// The logical code of the signature: each proposition, with the
    /// parameters, the `needs` entries and the named results in scope.
    fn signature(&mut self, decl: Node<'r>) {
        let (reader, file) = (&self.cx.reader, self.file);
        let propositions = signature_propositions(decl, &|tok| reader.def(file, tok));
        if propositions.is_empty() {
            return;
        }
        if let Some(named) = decl.child(K::Ret).and_then(|r| r.child(K::NamedRet)) {
            // each named result has its part of the signature's result type
            // a logical result (`key: Lifetime` of a trusted std fn) is a
            // binder of the signature, not a part of its result type
            let logical = &self.f.logical_results;
            let names: Vec<Node<'r>> = named
                .children()
                .filter(|c| c.kind() == K::Param)
                .filter_map(|p| p.child(K::Ident))
                .filter(|n| !logical.iter().any(|g| g.decl == n.index()))
                .collect();
            let ret = self.f.ret;
            let parts: Vec<Ty> = match self.tys.kind(ret) {
                Kind::Tuple(l) if names.len() != 1 => self.tys.list(l).to_vec(),
                _ => vec![ret],
            };
            // a result the signature leaves out of its type is not known here
            let whole = parts.len() == names.len();
            for (k, name) in names.into_iter().enumerate() {
                let ty = if whole { parts[k] } else { self.unknown() };
                self.locals.insert(
                    name.index(),
                    Local {
                        name: name.text(self.text).to_owned(),
                        ty,
                        mutable: false,
                        mode: Mode::Val,
                        span: name.span(),
                        deferred: false,
                        origin: Origin::Result,
                    },
                );
            }
        }
        for p in propositions {
            self.proposition(p);
        }
    }

    /// The measure of `#[decreases(e)]` (`logic.fn.total`): logical code
    /// over the parameters, a `Nat` or an `Int`; only a logic function
    /// recurses on a measure.
    fn measure(&mut self, decl: Node<'r>) {
        let Some(m) = decl.children().find_map(proverb_syntax::decreases_measure) else {
            return;
        };
        if !self.f.logic {
            self.report(
                Diagnostic::new(
                    codes::LOGICAL_IN_RUNTIME,
                    "`#[decreases]` measures a logic function's recursion",
                    m.span(),
                    "on a run-time function",
                )
                .note("a measure is logical code, and only a logic function's recursion is checked to end by one")
                .help("remove the attribute, or make the function a `logic fn`"),
            );
            return;
        }
        let t = self.logical(|s| s.check(m, None));
        if matches!(self.kind(t), Kind::Error | Kind::Unknown) {
            return;
        }
        if self.number(t).is_none() {
            let nat = self.mk(Kind::Nat);
            let exp = Exp {
                ty: nat,
                why: self.why(m.span(), Reason::Said("a measure is a `Nat` or an `Int`")),
            };
            self.expect(m, t, Some(&exp));
        }
    }

    /// `@( P )`: `P` is a proposition (`logic.prop`). A proposition named
    /// by a path, `@Name(..)`, is a declared `prop`, checked with proofs.
    /// An associated type written with index terms, `A::Bound<{e}>`: each
    /// term is logical code, of its parameter's type.
    fn proposition(&mut self, n: Node<'r>) {
        let (reader, file) = (&self.cx.reader, self.file);
        if let Some(terms) = index_terms(n, &|tok| reader.def(file, tok)) {
            self.index_terms(n, &terms);
            return;
        }
        if value_indexed(n, &|tok| reader.def(file, tok)) {
            self.deed_indices(n);
            return;
        }
        // `@Name(e, ..)`: a declared `prop` applied to its arguments
        if let Some(path) = n.child(K::PathType)
            && value_indexed(path, &|tok| reader.def(file, tok))
        {
            self.deed_indices(path);
            return;
        }
        // `@true` and `@false` are `@(true)` and `@(false)`
        // (`syntax.type.proof`)
        let prop = self.mk(Kind::Prop);
        let exp = Exp {
            ty: prop,
            why: self.why(n.span(), Reason::Said("a proposition is a `Prop`")),
        };
        // `@p`: a name of a value, a parameter or an index, that is the
        // proposition; a declared `prop` is checked with proofs
        if let Some(path) = n.child(K::PathType)
            && let [seg] = segments(path)[..]
            && let Some(Def::Local(l)) = self.cx.reader.def(self.file, seg.index())
            && (self.locals.contains_key(&l.decl)
                || self
                    .f
                    .generics
                    .iter()
                    .any(|g| g.decl == l.decl && g.kind == GenericKind::Logical))
        {
            self.logical(|s| {
                let found = s.path_value(path);
                s.expect(path, found, Some(&exp));
                if s.cx.locals {
                    s.exprs.push((path.index(), found));
                }
            });
            return;
        }
        let Some(p) = n.child(K::ParenExpr).or_else(|| n.child(K::Lit)) else {
            return;
        };
        self.logical(|s| {
            s.check(p, Some(&exp));
        });
    }

    /// `Deed<C>(asset, stake)`: `asset` is logical code of type
    /// `Asset<C>` and `stake` of type `C` (`perm.deed`).
    fn deed_indices(&mut self, path: Node<'r>) {
        // Proposition arguments and permission record indices are logical
        // terms, each checked at its declared type.
        if let Some(prop) = last_segment(path)
            .and_then(|name| self.cx.reader.def(self.file, name.index()))
            .and_then(|d| match d {
                Def::Item(id)
                    if self.cx.reader.item(id).kind == ItemKind::Prop
                        || self.cx.sigs.has_permission_indices(id) =>
                {
                    Some(id)
                }
                _ => None,
            })
        {
            self.prop_arguments(path, prop);
            return;
        }
        // the type's own errors are reported where it is lowered
        let mut scratch = Vec::new();
        let ty = {
            let mut lower = self.type_lowerer();
            lower.diags = &mut scratch;
            lower.ty(path)
        };
        let Kind::Std(Std::Deed, l) = self.kind(ty) else {
            return;
        };
        let charter = self.tys.list(l)[0];
        let world = &self.cx.reader.unrecorded().world;
        let asset = world
            .std_module("perm")
            .and_then(|m| world.module(m).names.get("Asset"))
            .and_then(|ids| ids.first().copied());
        let asset = match asset {
            Some(id) => {
                let args = self.tys.mk_list(&[charter]);
                self.mk(Kind::Adt(id, args))
            }
            None => self.unknown(),
        };
        let Some(args) = path.child(K::ValueArgs) else {
            return;
        };
        let terms: Vec<Node<'r>> = args.children().filter(|c| !c.is_token()).collect();
        for (term, ty) in terms.into_iter().zip([asset, charter]) {
            let exp = Exp {
                ty,
                why: self.why(
                    path.span(),
                    Reason::Said("the indices of a `Deed` are its asset and its stake"),
                ),
            };
            self.logical(|s| s.check(term, Some(&exp)));
        }
    }

    /// `@P(e, ..)` of a declared `prop P(p: A, ..)`: each `e` of its
    /// parameter's type.
    fn prop_arguments(&mut self, path: Node<'r>, prop: ItemId) {
        let item = self.cx.reader.item(prop);
        let file = item.file;
        let decl = self.cx.reader.tree(file).node(item.node);
        let type_args = if proverb_resolve::package::is_perm_record(decl)
            && decl.child(K::Generics).is_some()
        {
            let mut scratch = Vec::new();
            let mut lower = self.type_lowerer();
            lower.diags = &mut scratch;
            let ty = lower.ty(path);
            match lower.interner.kind(ty) {
                Kind::Adt(_, args) => lower.interner.list(args).to_vec(),
                _ => return,
            }
        } else {
            vec![]
        };
        let params: Vec<(Span, Ty)> = match (
            crate::items::prop_parameters(decl),
            self.cx.sigs.props.get(&prop),
        ) {
            (Some(names), Some(tys)) => names
                .iter()
                .zip(tys)
                .map(|(&(name, _), &ty)| {
                    (
                        name.span(),
                        if type_args.is_empty() {
                            ty
                        } else {
                            self.tys.subst(ty, &type_args)
                        },
                    )
                })
                .collect(),
            _ => Vec::new(),
        };
        let Some(args) = path.child(K::ValueArgs) else {
            return;
        };
        let terms: Vec<Node<'r>> = args.children().filter(|c| !c.is_token()).collect();
        let params = if crate::items::short_cell_indices(&item.name, params.len(), terms.len())
            && self.cx.reader.std().is_std_item(prop, "mem", &item.name)
        {
            &params[1..]
        } else {
            &params[..]
        };
        for (i, &term) in terms.iter().enumerate() {
            let exp = params
                .get(i)
                .filter(|_| params.len() == terms.len())
                .map(|&(span, ty)| Exp {
                    ty,
                    why: Some(Why {
                        file,
                        span,
                        reason: Reason::Param(
                            &self.cx.reader.text(file)[span.start as usize..span.end as usize],
                        ),
                    }),
                });
            self.logical(|s| s.check(term, exp.as_ref()));
        }
    }

    fn index_terms(&mut self, path: Node<'r>, terms: &[Node<'r>]) {
        // the type's own errors are reported where it is lowered
        let mut scratch = Vec::new();
        let params = {
            let mut lower = self.type_lowerer();
            lower.diags = &mut scratch;
            let ty = lower.ty(path);
            match lower.interner.kind(ty) {
                Kind::Associated(interface, member, _) => {
                    crate::items::index_parameters(&mut lower, interface, member)
                }
                _ => Vec::new(),
            }
        };
        for (i, &term) in terms.iter().enumerate() {
            let exp =
                params
                    .get(i)
                    .filter(|_| params.len() == terms.len())
                    .map(|&(file, span, ty)| Exp {
                        ty,
                        why: Some(Why {
                            file,
                            span,
                            reason: Reason::Param(
                                &self.cx.reader.text(file)[span.start as usize..span.end as usize],
                            ),
                        }),
                    });
            self.logical(|s| s.check(term, exp.as_ref()));
        }
    }

    /// The propositions written in a type in a body.
    fn propositions(&mut self, ty: Node<'r>) {
        let mut found = Vec::new();
        if ty.kind() == K::ProofType {
            found.push(ty);
        } else {
            let (reader, file) = (&self.cx.reader, self.file);
            propositions_in(ty, &|tok| reader.def(file, tok), &mut found);
        }
        for p in found {
            self.proposition(p);
        }
    }

    /// `unfold!(f(args))` (`logic.unfold.application`): the call is
    /// logical code, and `f` a logic function with a body; the term has
    /// the call's type. Where it is written decides nothing here: in a
    /// signature or a body alike it is a term.
    fn unfold(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let Some(c) = exprs(n).first().copied() else {
            return self.error_ty();
        };
        if !self.logic {
            self.report(
                Diagnostic::new(
                    codes::LOGICAL_IN_RUNTIME,
                    "`unfold!` is logical code, not run-time code",
                    n.span(),
                    "in run-time code",
                )
                .note("`unfold!` names a logical body; it is written in contracts and proofs")
                .help("state what you need in a proof, as `prove!(f(x) === unfold!(f(x)))`"),
            );
            self.logical(|s| s.check(c, None));
            return self.error_ty();
        }
        let t = self.logical(|s| s.check(c, exp));
        if !matches!(c.kind(), K::CallExpr | K::MethodCall) {
            self.report(
                Diagnostic::new(
                    codes::UNFOLD_NOT_OPENABLE,
                    "`unfold!` opens a call of a logic function",
                    c.span(),
                    "not a call",
                )
                .help("write the call whose body to open: `unfold!(f(x))`"),
            );
            return self.error_ty();
        }
        let callee = self
            .calls
            .iter()
            .rev()
            .find(|(i, ..)| *i == c.index())
            .map(|c| c.1);
        self.unfolds.push((c.index(), c.span()));
        if let Some(fid) = callee {
            let sig = &self.cx.sigs.fns[fid.0 as usize];
            // a trait member's body is its implementation's, chosen by the
            // access rules (`logic.unfold.lookup`)
            let has_body = sig.trait_owner.is_some()
                || sig.logic
                    && self
                        .cx
                        .reader
                        .node(sig.file, sig.node)
                        .child(K::Block)
                        .is_some();
            if !has_body {
                let name = sig.name.clone();
                let why = if sig.logic {
                    "a logic function with no body has nothing to open"
                } else {
                    "only a logic function's body can be opened; a run-time function's cannot"
                };
                self.report(Diagnostic::new(
                    codes::UNFOLD_NOT_OPENABLE,
                    format!("`{name}` has no logical body to open"),
                    c.span(),
                    why,
                ));
                return self.error_ty();
            }
        }
        t
    }

    /// Whether this declaration may open the body `unfold!` names at the
    /// call `node` (`logic.unfold.lookup`, `logic.unfold.helpers`,
    /// `logic.unfold.defaults`, `logic.unfold.generic`): a free logic
    /// function from its module or a descendant; an implementation's
    /// member only from a member of an implementation for the same type
    /// constructor, in the implementation's module or a descendant, and
    /// only where the implementation is known and supplies the member.
    fn unfold_access(&mut self, node: u32, span: Span) {
        let Some((fid, args)) = self
            .calls
            .iter()
            .rev()
            .find(|(i, ..)| *i == node)
            .map(|(_, f, a)| (*f, a.clone()))
        else {
            return;
        };
        let sigs = self.cx.sigs;
        // where the callee is declared is part of its identity, read
        // with it below, and the body's own module is its own file's
        let world = &self.cx.reader.unrecorded().world;
        let callee = &sigs.fns[fid.0 as usize];
        let module_of = |file: FileId| world.file(file).module;
        let here = module_of(self.file);
        let deny = |s: &mut Self, why: String, help: &str| {
            s.report(
                Diagnostic::new(
                    codes::UNFOLD_ACCESS,
                    format!(
                        "this declaration may not open the body of `{}`",
                        callee.name
                    ),
                    span,
                    "opened here",
                )
                .note(why)
                .help(help.to_string()),
            );
        };
        // the implementation whose member is opened, if any
        let imp_id = match (callee.owner, callee.trait_owner) {
            (None, None) => {
                if !world.is_descendant(module_of(callee.file), here) {
                    deny(
                        self,
                        format!(
                            "`{}` may be opened only in the module that declares it and the modules inside it",
                            callee.name
                        ),
                        "state the fact you need as a lemma beside the function, and use the lemma here",
                    );
                }
                return;
            }
            (Some(i), _) => i,
            (None, Some(tr)) => {
                // a trait member: the implementation the call selects
                let receiver = callee
                    .bounds
                    .first()
                    .map(|b| self.tys.subst(b.receiver, &args));
                let receiver = receiver.map(|r| self.final_type(r));
                let head = receiver.and_then(|r| self.head_of(r));
                let Some(head) = head else {
                    deny(
                        self,
                        "the call is resolved through a bound, so no implementation's body is known here".into(),
                        "open the body where the implementation is known, or use the trait's declared contract",
                    );
                    return;
                };
                // among the implementations of that trait alone
                let found = sigs
                    .impls_of_trait
                    .get(&tr)
                    .map_or(&[][..], Vec::as_slice)
                    .iter()
                    .filter_map(|&i| Some((i.0 as usize, sigs.impls.get(i.0 as usize)?)))
                    .find(|(_, imp)| {
                        matches!(&imp.interface, Some((Def::Item(t), _)) if *t == tr)
                            && self.head_of(imp.self_ty) == Some(head)
                    });
                let Some((i, imp)) = found else {
                    return;
                };
                let supplied = imp
                    .methods
                    .iter()
                    .any(|m| sigs.fns[m.0 as usize].name == callee.name);
                if !supplied {
                    deny(
                        self,
                        format!(
                            "the implementation takes the trait's default for `{}`, which has no implementation's context",
                            callee.name
                        ),
                        "supply the member in the implementation to open it",
                    );
                    return;
                }
                ImplId(i as u32)
            }
        };
        let imp = &sigs.impls[imp_id.0 as usize];
        let imp_head = self.head_of(imp.self_ty);
        let mine = self.f.owner.map(|o| &sigs.impls[o.0 as usize]);
        let same_type =
            mine.is_some_and(|m| self.head_of(m.self_ty) == imp_head && imp_head.is_some());
        if !same_type {
            let why = if self.f.owner.is_none() && self.f.trait_owner.is_some() {
                "a trait's default has no implementation's context".to_string()
            } else {
                "an implementation's member may be opened only by a member of an implementation for the same type".to_string()
            };
            deny(
                self,
                why,
                "state the fact you need as a lemma in the implementation, and use the lemma here",
            );
            return;
        }
        if !world.is_descendant(module_of(imp.file), here) {
            deny(
                self,
                "an implementation's member may be opened only in the implementation's module and the modules inside it".into(),
                "state the fact you need as a lemma in the implementation, and use the lemma here",
            );
        }
    }

    /// A type's outermost constructor, as `logic.unfold.context` compares
    /// them: a struct, enum or union, or a built-in type; none for a
    /// parameter or a projection.
    fn head_of(&mut self, t: Ty) -> Option<(u8, u64)> {
        let t = self.shallow(t);
        Some(match self.tys.kind(t) {
            Kind::Adt(id, _) => (0, id.0 as u64),
            Kind::Int(i) => (1, i as u64),
            Kind::Float(w) => (2, w as u64),
            Kind::Bool => (3, 0),
            Kind::Char => (4, 0),
            Kind::Str => (5, 0),
            Kind::Tuple(l) => (6, self.tys.len(l) as u64),
            Kind::Array(..) => (7, 0),
            Kind::Slice(_) => (8, 0),
            Kind::Std(s, _) => (9, s as u64),
            Kind::Nat => (10, 0),
            Kind::LogicInt => (11, 0),
            Kind::Prop => (12, 0),
            Kind::FnPtr(_, _, ext) => (13, ext as u64),
            _ => return None,
        })
    }

    /// Check logical code.
    fn logical<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let was = std::mem::replace(&mut self.logic, true);
        let t = f(self);
        self.logic = was;
        t
    }

    /// What a type is as a number of the logic: `Nat` for an unsigned
    /// integer, `Int` for a signed one (its model), the type itself for a
    /// logical number or an integer literal not yet fixed.
    fn number(&mut self, t: Ty) -> Option<Ty> {
        let t = self.shallow(t);
        match self.tys.kind(t) {
            Kind::Int(i) if i.signed() => Some(self.mk(Kind::LogicInt)),
            // a `char`'s model is a `Nat` (`text.char`)
            Kind::Int(_) | Kind::Char => Some(self.mk(Kind::Nat)),
            Kind::Nat | Kind::LogicInt => Some(t),
            Kind::Var(i) if self.vars[i as usize].kind == VarKind::Int => Some(t),
            _ => None,
        }
    }

    /// Whether `a` is an `Int` of logical code, or a signed integer whose
    /// model is one, and `b` a `Nat`, both known.
    fn int_at_nat(&mut self, a: Ty, b: Ty) -> bool {
        match (self.number(a), self.number(b)) {
            (Some(a), Some(b)) => {
                self.tys.kind(a) == Kind::LogicInt && self.tys.kind(b) == Kind::Nat
            }
            _ => false,
        }
    }

    /// Whether a number of logical code of type `a` stands where one of
    /// type `b` is expected, both known: a `Nat` widens to an `Int`, an
    /// `Int` is not a `Nat` (`types.logical`).
    fn numbers_known(&mut self, a: Ty, b: Ty) -> bool {
        match (self.number(a), self.number(b)) {
            (Some(a), Some(b)) => !matches!(
                (self.tys.kind(a), self.tys.kind(b)),
                (Kind::Var(_), _) | (_, Kind::Var(_)) | (Kind::LogicInt, Kind::Nat)
            ),
            _ => false,
        }
    }

    /// In logical code, whether a value of type `found` may stand where a
    /// value of `expected` is: a runtime value stands for its model
    /// (`types.logical.model.structural`), part by part in a tuple. The
    /// model of a runtime struct, enum, array, slice or parameter is not
    /// computed here yet, so such a value stands for any.
    fn stands_for(&mut self, found: Ty, expected: Ty) -> bool {
        let (found, expected) = (self.shallow(found), self.shallow(expected));
        match (self.tys.kind(found), self.tys.kind(expected)) {
            (Kind::Tuple(a), Kind::Tuple(b)) => {
                let (a, b) = (self.tys.list(a).to_vec(), self.tys.list(b).to_vec());
                a.len() == b.len()
                    && a.into_iter().zip(b).all(|(x, y)| {
                        self.by_model(x, y)
                            || self.numbers_known(x, y)
                            || self.unify(x, y)
                            || self.stands_for(x, y)
                    })
            }
            (Kind::Adt(id, _), _) => self.cx.sigs.adts.get(&id).is_some_and(|a| !a.logical),
            (Kind::Array(..) | Kind::Slice(_) | Kind::Param(_) | Kind::Associated(..), _) => true,
            _ => false,
        }
    }

    /// A value where its own model is expected, `x: T` at `<T as Model>::M`,
    /// stands for it (`types.logical.model`).
    fn own_model(&mut self, found: Ty, expected: Ty) -> bool {
        let expected = self.shallow(expected);
        match self.tys.kind(expected) {
            Kind::Associated(id, _, l)
                if Some(id) == self.cx.sigs.model_trait && self.tys.len(l) == 1 =>
            {
                let receiver = self.tys.at(l, 0);
                self.unify(found, receiver)
            }
            _ => false,
        }
    }

    /// Whether `t` is a type still to be found, of any kind.
    fn unknown_var(&mut self, t: Ty) -> bool {
        let t = self.shallow(t);
        matches!(self.tys.kind(t), Kind::Var(i) if self.vars[i as usize].kind == VarKind::Any)
    }

    /// Whether `n` is a call of a logic function, or an operator that is
    /// one: its value is logical already, not a runtime value to model.
    fn logic_result(&self, n: Node<'r>) -> bool {
        let index = n.index();
        self.calls
            .iter()
            .rev()
            .any(|(at, fid, _)| *at == index && self.cx.sigs.fns[fid.0 as usize].logic)
    }

    /// The model of a runtime scalar: `Int` for a signed integer, `Nat`
    /// for an unsigned one and a `char`; with `abstract_too`, that of a
    /// parameter or a projection too; `None` for any other type. A
    /// constructor's type arguments stay runtime types, as its value's
    /// model is the constructor over their models.
    fn scalar_model(&mut self, t: Ty, abstract_too: bool) -> Option<Ty> {
        let t = self.shallow(t);
        match self.tys.kind(t) {
            Kind::Int(_) | Kind::Char => self.number(t),
            _ if !abstract_too => None,
            // a parameter's or a projection's value is its model,
            // `<T as Model>::M` (`types.logical.model`); a projection of
            // `Model` itself is a model already
            // a logic function's own parameters are logical types
            // already: their values are themselves
            Kind::Param(_) if self.f.logic => None,
            Kind::Param(_) => self.model_projection(t),
            Kind::Associated(id, ..) if Some(id) != self.cx.sigs.model_trait => {
                self.model_projection(t)
            }
            _ => None,
        }
    }

    /// `<S<A..> as Model>::M` for a runtime struct or enum `S` whose model
    /// is structural: the logical type of `S`'s parts at their models,
    /// indexed by `S`'s own parameters (`types.logical.model.structural`,
    /// RFC 0044 T6). Its declaration and arguments.
    ///
    /// Likewise `Snap<S<A..>>`, the type of `S`'s parts at their snapshots
    /// (`types.logical.snapshot`), with [`View::Snap`].
    fn model_view(&mut self, t: Ty) -> Option<(ItemId, List, View)> {
        let t = self.resolved_type(t);
        let t = self.shallow(t);
        if let Kind::Std(Std::Snap, l) = self.tys.kind(t) {
            let of = self.shallow(self.tys.at(l, 0));
            return match self.tys.kind(of) {
                Kind::Adt(id, args) if self.cx.sigs.adts.get(&id).is_some_and(|a| !a.logical) => {
                    Some((id, args, View::Snap))
                }
                _ => None,
            };
        }
        let Kind::Associated(tr, _, l) = self.tys.kind(t) else {
            return None;
        };
        if Some(tr) != self.cx.sigs.model_trait || self.tys.len(l) != 1 {
            return None;
        }
        let receiver = self.shallow(self.tys.at(l, 0));
        match self.tys.kind(receiver) {
            Kind::Adt(id, args) if self.cx.sigs.adts.get(&id).is_some_and(|a| !a.logical) => {
                Some((id, args, View::Model))
            }
            _ => None,
        }
    }

    /// The arguments of a struct or enum `id` built or matched where `ty`
    /// is expected: those of its structural model or snapshot if `ty` is
    /// one, with the view; fresh ones otherwise.
    fn adt_arguments(&mut self, id: ItemId, ty: Option<Ty>) -> (Vec<Ty>, Option<View>) {
        if let Some(ty) = ty
            && let Some((of, l, view)) = self.model_view(ty)
            && of == id
        {
            return (self.tys.list(l).to_vec(), Some(view));
        }
        let n = self.cx.sigs.adts[&id].generics.len();
        (self.fresh_args(n), None)
    }

    /// A part of a struct or enum as read in its structural model or its
    /// snapshot: the part's model or snapshot.
    fn part_model(&mut self, view: View, t: Ty) -> Ty {
        match view {
            View::Model => self.model_projection(t).unwrap_or(t),
            View::Snap => self.snap(t),
        }
    }

    /// `<t as Model>::M`, as far as it is known here.
    fn model_projection(&mut self, t: Ty) -> Option<Ty> {
        let model = self.cx.sigs.model_trait?;
        let member = self
            .cx
            .sigs
            .traits
            .get(&model)?
            .associated
            .iter()
            .find(|a| a.name == "M")?
            .token;
        let l = self.tys.mk_list(&[t]);
        let p = self.mk(Kind::Associated(model, member, l));
        Some(self.resolved_type(p))
    }

    /// A runtime value whose model is not computed here yet: a struct,
    /// enum, array, slice or parameter (as `stands_for` takes them).
    fn model_pending(&mut self, t: Ty) -> bool {
        let t = self.shallow(t);
        match self.tys.kind(t) {
            Kind::Adt(id, _) => self.cx.sigs.adts.get(&id).is_some_and(|a| !a.logical),
            Kind::Array(..) | Kind::Slice(_) | Kind::Param(_) | Kind::Associated(..) => true,
            _ => false,
        }
    }

    /// Two numbers of logical code: the type they meet at, `Int` if either
    /// is one, else `Nat`. A literal not yet fixed takes the other's type.
    fn numbers(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        let (a, b) = (self.number(a)?, self.number(b)?);
        let var = |s: &Self, t: Ty| matches!(s.tys.kind(t), Kind::Var(_));
        match (var(self, a), var(self, b)) {
            (true, true) => {
                self.unify(a, b);
                Some(a)
            }
            (true, false) => {
                self.unify(a, b);
                Some(b)
            }
            (false, true) => {
                self.unify(b, a);
                Some(a)
            }
            (false, false) => Some(
                if self.tys.kind(a) == Kind::LogicInt || self.tys.kind(b) == Kind::LogicInt {
                    self.mk(Kind::LogicInt)
                } else {
                    a
                },
            ),
        }
    }

    /// An operator of logical code (`logic.prop.forms`, `logic.ops.total`).
    fn logic_binary(&mut self, n: Node<'r>, l: Node<'r>, r: Node<'r>, op: &str, span: Span) -> Ty {
        let prop = self.mk(Kind::Prop);
        match op {
            "&&" | "||" | "==>" | "<==>" => {
                let exp = Exp {
                    ty: prop,
                    why: self.why(
                        span,
                        Reason::Said("the operands of a connective are propositions"),
                    ),
                };
                self.check(l, Some(&exp));
                self.check(r, Some(&exp));
                prop
            }
            "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>" => {
                let (lt, rt) = (self.check(l, None), self.check(r, None));
                let known = |s: &Self, t: Ty| !matches!(s.kind(t), Kind::Unknown | Kind::Error);
                if !known(self, lt) || !known(self, rt) {
                    return if self.kind(lt) == Kind::Error || self.kind(rt) == Kind::Error {
                        self.error_ty()
                    } else {
                        self.unknown()
                    };
                }
                // on any other logical type, the operator is its trait's
                // member (`ops.trait.logic`)
                if self.numbers(lt, rt).is_none()
                    && let Some(t) = self.logic_operator(n, op, lt, rt)
                {
                    return t;
                }
                if self.model_pending(lt) || self.model_pending(rt) {
                    return self.unknown();
                }
                let Some(t) = self.numbers(lt, rt) else {
                    let bad = if self.number(lt).is_none() { lt } else { rt };
                    self.no_operator(
                        op,
                        span,
                        bad,
                        "in logical code, the arithmetic operators are defined on numbers",
                    );
                    return self.error_ty();
                };
                // a result of arithmetic is not a numeral
                // (`types.logical.snapshot.int`)
                if let Kind::Var(i) = self.tys.kind(self.shallow(t)) {
                    self.vars[i as usize].numeral = false;
                }
                // the difference of two naturals can be negative
                if op == "-" && matches!(self.kind(t), Kind::Nat | Kind::Var(_)) {
                    self.mk(Kind::LogicInt)
                } else {
                    t
                }
            }
            "==" | "!=" | "<" | "<=" | ">" | ">=" | "===" | "!==" => {
                let lt = self.check(l, None);
                self.logic_compare(l.span(), lt, r);
                prop
            }
            _ => self.runtime_binary(n, l, r, op, span),
        }
    }

    /// `a + b` in logical code on operands other than numbers: a call of
    /// the member of the operator's trait, `Sum::sum(a, b)`
    /// (`ops.trait.logic`). `None` when the standard library does not
    /// declare the trait.
    fn logic_operator(&mut self, n: Node<'r>, op: &str, lt: Ty, rt: Ty) -> Option<Ty> {
        let item = match op {
            "+" => "logic.sum",
            "-" => "logic.difference",
            "*" => "logic.product",
            "/" => "logic.quotient",
            "%" => "logic.remainder",
            "&" => "logic.intersection",
            "|" => "logic.union",
            "^" => "logic.symmetric_difference",
            "<<" => "logic.shift_left",
            ">>" => "logic.shift_right",
            _ => return None,
        };
        self.logic_member(n, item, &[lt, rt])
    }

    /// A call of the one member of the operator trait that is the language
    /// item `item`, on operands of these types, each its model; `None`
    /// when the standard library does not declare the trait.
    fn logic_member(&mut self, n: Node<'r>, item: &str, operands: &[Ty]) -> Option<Ty> {
        let sigs = self.cx.sigs;
        let interface = self.cx.reader.resolved().world.lang_item(item)?;
        let &[fid] = sigs.traits.get(&interface)?.methods.as_slice() else {
            return None;
        };
        let f = &sigs.fns[fid.0 as usize];
        if f.params.len() != operands.len() {
            return None;
        }
        let targs = self.instantiate(f);
        for (i, (&t, p)) in operands.iter().zip(&f.params).enumerate() {
            // a runtime operand is its model (`types.logical.model.structural`)
            let t = self.scalar_model(t, true).unwrap_or(t);
            // `Self`, then the trait's parameters, `Rhs`
            if let Some(&v) = targs.get(i) {
                self.unify(v, t);
            }
            let formal = self.tys.subst(p.ty, &targs);
            self.unify(formal, t);
        }
        self.calls.push((n.index(), fid, targs.clone()));
        Some(self.tys.subst(f.ret, &targs))
    }

    /// The right operand of a comparison in logical code, against the left
    /// one's type: numbers meet at `Nat` or `Int`, anything else compares
    /// with its own type. The right operand's type.
    fn logic_compare(&mut self, left: Span, lt: Ty, r: Node<'r>) -> Ty {
        if self.number(lt).is_some() {
            let rt = self.check(r, None);
            if self.numbers(lt, rt).is_none() {
                let exp = Exp {
                    ty: lt,
                    why: self.why(left, Reason::Said("the other operand")),
                };
                self.expect(r, rt, Some(&exp));
            }
            rt
        } else {
            let exp = Exp {
                ty: lt,
                why: self.why(left, Reason::Said("the other operand")),
            };
            self.check(r, Some(&exp))
        }
    }

    /// A function's body against its result.
    fn body(&mut self, block: Node<'r>, ret: Ty, why: Option<Why<'r>>) {
        let exp = Exp { ty: ret, why };
        self.result = true;
        self.block(block, Some(&exp), true);
    }

    /// The integer type whose range a literal of type `t` must fit, and how
    /// to name it: an integer type, or a bounded integer, the snapshot of
    /// one (`types.logical.snapshot.int`).
    fn literal_int(&self, t: Ty) -> Option<(IntTy, String)> {
        match self.kind(t) {
            Kind::Int(i) => Some((i, i.name().to_string())),
            Kind::Std(Std::Snap, l) => match self.kind(self.tys.at(l, 0)) {
                Kind::Int(i) => Some((i, format!("Snap<{}>", i.name()))),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether a literal's type is the one taken for a number nothing fixed.
    fn was_defaulted(&self, mut t: Ty, defaulted: &[bool]) -> bool {
        while let Kind::Var(i) = self.tys.kind(t) {
            if defaulted[i as usize] {
                return true;
            }
            match self.vars[i as usize].bound {
                Some(b) => t = b,
                None => return false,
            }
        }
        false
    }

    /// The explicit parameters of calls that the body's inference left
    /// unfixed take their defaults (`gen.param.default.call`); those it
    /// unified take one default, which must be the same for each.
    fn take_call_defaults(&mut self) {
        let pending = std::mem::take(&mut self.call_defaults);
        let mut groups: Vec<(Ty, Vec<usize>)> = Vec::new();
        for (k, c) in pending.iter().enumerate() {
            let t = self.shallow(c.var);
            if !matches!(self.kind(t), Kind::Var(v) if self.vars[v as usize].kind == VarKind::Any) {
                continue;
            }
            match groups.iter_mut().find(|(root, _)| *root == t) {
                Some((_, members)) => members.push(k),
                None => groups.push((t, vec![k])),
            }
        }
        for (root, members) in groups {
            let mut taken: Option<(usize, Ty)> = None;
            let mut clash = None;
            for &k in &members {
                let Some(default) = pending[k].default else {
                    continue;
                };
                let default = self.zonk(default);
                match taken {
                    None => taken = Some((k, default)),
                    Some((_, first)) if first != default => {
                        clash = Some((k, default));
                        break;
                    }
                    Some(_) => {}
                }
            }
            let Some((first, default)) = taken else {
                continue;
            };
            if let Some((other, second)) = clash {
                let (a, b) = (&pending[first], &pending[other]);
                let d = Diagnostic::new(
                    codes::MISMATCH,
                    format!(
                        "`{}` of `{}` and `{}` of `{}` are one type, and their defaults differ: `{}` and `{}`",
                        a.param,
                        a.function,
                        b.param,
                        b.function,
                        self.show_zonked(default),
                        self.show_zonked(second),
                    ),
                    b.at,
                    format!("this call would take `{}`", self.show_zonked(second)),
                )
                .also(a.at, format!("this call would take `{}`", self.show_zonked(default)))
                .help("write the type as a generic argument of one of the calls");
                self.report(d);
                let error = self.error_ty();
                self.unify(root, error);
                continue;
            }
            self.unify(root, default);
        }
    }

    fn finish(mut self) -> FnResult {
        self.take_call_defaults();
        // a number of logical code that nothing fixed is a `Nat`, or an
        // `Int` if it is negative
        for (t, negative) in std::mem::take(&mut self.logic_literals) {
            let t = self.shallow(t);
            if let Kind::Var(i) = self.tys.kind(t)
                && self.vars[i as usize].kind == VarKind::Int
            {
                let default = if negative { Kind::LogicInt } else { Kind::Nat };
                self.vars[i as usize].bound = Some(self.mk(default));
            }
        }
        // a number whose type nothing fixed is an `i32` or an `f64`
        // (`types.primitive`)
        let mut defaulted = vec![false; self.vars.len()];
        for (i, done) in defaulted.iter_mut().enumerate() {
            let v = self.vars[i];
            let default = match (v.bound, v.kind) {
                (None, VarKind::Int) => Kind::Int(IntTy::I32),
                (None, VarKind::Float) => Kind::Float(64),
                _ => continue,
            };
            self.vars[i].bound = Some(self.mk(default));
            *done = true;
        }
        // a literal must fit in its type
        for (span, ty, value, negative) in std::mem::take(&mut self.literals) {
            // a negative unsigned number is reported as a negation
            if let Some((t, shown)) = self.literal_int(ty)
                && !value.is_some_and(|n| t.fits_literal(n, negative, self.cx.sigs.target))
                && (!negative || t.signed())
            {
                let text = &self.text[span.start as usize..span.end as usize];
                let mut d = Diagnostic::new(
                    codes::LITERAL_RANGE,
                    format!("`{text}` is not a value of `{shown}`"),
                    span,
                    format!("out of the range of `{shown}`"),
                )
                .note(format!(
                    "the values of `{shown}` are {} to {}",
                    t.min(self.cx.sigs.target),
                    t.max(self.cx.sigs.target)
                ));
                // its type was taken because nothing fixed one
                if self.was_defaulted(ty, &defaulted) {
                    d = d.note(
                        "nothing in the function says which integer type it is, so it is an `i32`",
                    );
                    if let Some(wider) =
                        [IntTy::U32, IntTy::I64, IntTy::U64, IntTy::I128, IntTy::U128]
                            .into_iter()
                            .find(|w| {
                                value.is_some_and(|n| {
                                    w.fits_literal(n, negative, self.cx.sigs.target)
                                })
                            })
                    {
                        d = d.fix(
                            format!("give it a type that holds it, such as `{}`", wider.name()),
                            span,
                            format!("{text}{}", wider.name()),
                        );
                    }
                }
                self.report(d);
            }
        }
        let mut implementations = Vec::new();
        let mut comparison_calls = Vec::new();
        let mut comparison_receivers = std::collections::HashSet::new();
        let mut failed_chains = std::collections::HashSet::new();
        for (node, group, span, ty) in std::mem::take(&mut self.comparisons) {
            let op = &self.text[span.start as usize..span.end as usize];
            let ordered = !matches!(op, "==" | "!=");
            // the member an operator calls on a type with its own
            // implementation (`ops.trait.compare`)
            let (interface, name) = comparison_member(op);
            if self.cx.locals
                && let Some(member) = self.bounded_comparison_member(ty, interface, name)
            {
                comparison_calls.push((node, member, vec![self.final_type(ty)]));
                continue;
            }
            let mut selected = Vec::new();
            let (comparable, implementation) = self.comparable(ty, ordered, &mut selected);
            if comparable {
                retain_implementations(&mut implementations, selected);
                if self.cx.locals
                    && let Some(member) = implementation
                        .and_then(|id| self.nominal_comparison_member(id, interface, name))
                {
                    let receiver = self.final_type(ty);
                    if comparison_receivers.insert(receiver) {
                        self.retain_comparison_dependencies(member, receiver, &mut implementations);
                    }
                    comparison_calls.push((node, member, vec![receiver]));
                }
            } else {
                let what = if matches!(self.kind(self.shallow(ty)), Kind::FnPtr(..)) {
                    "function pointers are not compared"
                } else if ordered {
                    "ordering is defined on numbers and characters, and on types that implement `PartialOrd`"
                } else {
                    "equality is defined on primitive types, and on types that implement `PartialEq`"
                };
                // a chain whose operands do not compare is one error
                if failed_chains.insert(group) {
                    self.no_operator(op, span, ty, what);
                }
            }
        }
        for (span, ty) in std::mem::take(&mut self.negations) {
            if let Some((t, shown)) = self.literal_int(ty)
                && !t.signed()
            {
                let d = Diagnostic::new(
                    codes::NO_OPERATOR,
                    format!("`-` is not defined for the unsigned type `{shown}`"),
                    span,
                    "negation of an unsigned value",
                )
                .help("use a signed type, or subtract from a larger value");
                self.report(d);
            }
        }
        for (node, span) in std::mem::take(&mut self.unfolds) {
            self.unfold_access(node, span);
        }
        self.any_witnesses();
        let mut calls = std::mem::take(&mut self.calls);
        let mut call_impls: Vec<Option<Vec<CallImpl>>> = Vec::with_capacity(calls.len());
        let mut call_contracts: Vec<Vec<(u32, Ty)>> = Vec::with_capacity(calls.len());
        for (node, fid, arguments) in &mut calls {
            for t in arguments.iter_mut() {
                *t = self.final_type(*t);
            }
            let callee = &self.cx.sigs.fns[fid.0 as usize];
            let mut contract = Vec::new();
            if self.cx.locals {
                for e in &callee.contract_tys {
                    let t = self.tys.subst(e.ty, arguments);
                    contract.push((e.node, self.resolved_type(t)));
                }
            }
            call_contracts.push(contract);
            let span = self.cx.reader.node(self.file, *node).span();
            if callee.bounds.is_empty() {
                call_impls.push(Some(Vec::new()));
            } else {
                call_impls.push(None);
            }
            if callee.generics.is_empty()
                || self.diags.iter().any(|(file, d)| {
                    *file == self.file
                        && !d.is_warning()
                        && d.primary.span.start >= span.start
                        && d.primary.span.start < span.end
                })
            {
                continue;
            }
            self.closed_arguments(span, callee, arguments);
            let required: Vec<_> = callee
                .bounds
                .iter()
                .map(|b| TraitApplication {
                    interface: b.interface,
                    receiver: self.tys.subst(b.receiver, arguments),
                    arguments: b
                        .arguments
                        .iter()
                        .map(|t| self.tys.subst(*t, arguments))
                        .collect(),
                })
                .collect();
            match crate::queries::call_requirements(
                &self.cx.reader,
                self.cx.sigs,
                &self.tys,
                &self.f,
                callee,
                arguments,
                &required,
            ) {
                Ok(crate::queries::CallEvidence::Missing(missing)) => {
                    self.missing_requirement(span, callee, arguments, &required, missing)
                }
                Ok(crate::queries::CallEvidence::Satisfied(selected, picked))
                    if self.cx.locals || self.cx.impl_equalities =>
                {
                    // whether any implementation has equality bounds
                    crate::record::record(crate::record::Dep::Derived(4));
                    let found = self.call_impls(&required, &picked, 0);
                    if let Some(found) = &found
                        && self.cx.impl_equalities
                    {
                        self.impl_equalities(span, found);
                    }
                    if self.cx.locals {
                        retain_implementations(&mut implementations, selected);
                        *call_impls.last_mut().unwrap() = found;
                    }
                }
                // what the solver cannot represent may still be met
                // directly: by the caller's own requirements, or by the
                // implementation whose head is the requirement itself
                Err(_e) if self.cx.locals => {
                    if let Some(picked) = self.direct_evidence(&required, 0) {
                        let found = self.call_impls(&required, &picked, 0);
                        if let Some(found) = &found {
                            let mut ids = Vec::new();
                            for c in found {
                                c.collect_impls(&mut ids);
                            }
                            retain_implementations(&mut implementations, ids);
                        }
                        *call_impls.last_mut().unwrap() = found;
                    }
                }
                _ => {}
            }
            // what the callee's bounds fix, `T: Tr<N = U>`, holds here
            for e in &callee.equalities {
                let written_projection = self.tys.subst(e.projection, arguments);
                let projection = self.resolved_type(written_projection);
                let value = self.tys.subst(e.value, arguments);
                let value = self.resolved_type(value);
                if self.unify(projection, value) {
                    continue;
                }
                let binding = self.cx.reader.node(e.file, e.node);
                let written = binding.text(self.cx.reader.text(e.file)).to_string();
                let (named, is, wanted) = (
                    self.show(written_projection),
                    self.show(projection),
                    self.show(value),
                );
                let abstract_projection = matches!(self.kind(projection), Kind::Associated(..));
                let (message, label, help) = if abstract_projection {
                    (
                        format!(
                            "`{}` requires `{named}` to be `{wanted}`, which is not known here",
                            callee.name
                        ),
                        format!("`{named}` is not known to be `{wanted}`"),
                        format!("fix it in the caller's bound too: `{written}`"),
                    )
                } else {
                    (
                        format!(
                            "`{named}` is `{is}`, and `{}` requires `{wanted}`",
                            callee.name
                        ),
                        format!("this is `{is}`"),
                        "use a type whose associated type is the one required".to_string(),
                    )
                };
                let d = Diagnostic::new(codes::GENERIC_REQUIREMENT, message, span, label);
                let d = self
                    .point(
                        d,
                        e.file,
                        binding.span(),
                        format!("the signature requires `{written}`"),
                    )
                    .help(help);
                self.report(d);
            }
        }
        // Operator applications were checked above, using the component
        // comparison rules. Retain them in the same table as explicit calls.
        for (_, member, arguments) in &comparison_calls {
            let impls = self.member_impls(*member, arguments);
            call_impls.push(impls);
            call_contracts.push(Vec::new());
        }
        calls.extend(comparison_calls);
        let callees = calls.iter().map(|(node, f, _)| (*node, *f)).collect();
        let mut locals: Vec<(Span, String, String)> = Vec::new();
        let all: Vec<(Span, String, Ty, Mode)> = self
            .locals
            .values()
            .filter(|_| self.cx.locals)
            .map(|l| (l.span, l.name.clone(), l.ty, l.mode))
            .collect();
        for (span, name, ty, mode) in all {
            let mut shown = self.show(ty);
            if mode != Mode::Val {
                shown.push_str(&format!(", held {}", mode.written()));
            }
            locals.push((span, name, shown));
        }
        locals.sort_by_key(|(s, _, _)| s.start);
        // gen.any.layout: trait value types first written in this body
        let held = crate::finite::trait_values(
            &self.cx.reader,
            &self.tys,
            &self.cx.sigs.held_inline,
            self.tys.written_here(),
        );
        self.diags.extend(held);
        self.diags.sort_by_key(|(_, d)| d.primary.span.start);
        let body = self.cx.locals.then(|| {
            let exprs: Vec<(u32, Ty)> = std::mem::take(&mut self.exprs);
            let exprs = exprs
                .into_iter()
                .map(|(n, t)| (n, self.final_type(t)))
                .collect();
            let pats: Vec<(u32, Ty)> = std::mem::take(&mut self.pats);
            let pats = pats
                .into_iter()
                .map(|(n, t)| (n, self.final_type(t)))
                .collect();
            let all: Vec<(u32, Local)> = self.locals.iter().map(|(d, l)| (*d, l.clone())).collect();
            let locals = all
                .into_iter()
                .map(|(d, l)| {
                    let ty = self.final_type(l.ty);
                    (
                        d,
                        BodyLocal {
                            ty,
                            mode: l.mode,
                            mutable: l.mutable,
                        },
                    )
                })
                .collect();
            let calls = calls
                .into_iter()
                .zip(call_impls)
                .zip(call_contracts)
                .map(|(((node, function, arguments), impls), contract)| {
                    (
                        node,
                        BodyCall {
                            function,
                            arguments,
                            contract,
                            impls,
                        },
                    )
                })
                .collect();
            (exprs, pats, locals, calls)
        });
        let mut opened: Vec<BodyOpened> = std::mem::take(&mut self.opened)
            .into_iter()
            .map(|o| BodyOpened {
                pattern: o.pattern,
                index: o.index,
                name: self.f.generics[o.index as usize].name.clone(),
                any: self.final_type(o.any),
                binder: o.binder,
            })
            .collect();
        opened.sort_by_key(|o| o.index);
        FnResult {
            diags: self.diags,
            locals,
            callees,
            body: body.map(|(exprs, pats, locals, calls)| Body {
                local: self.tys.into_local(),
                exprs,
                pats,
                locals,
                calls,
                partial_conversions: self.partial_conversions,
                implementations,
                call_input_indices: self.call_input_indices,
                lends: self.lends,
                props: {
                    let mut props = self.props;
                    props.sort_unstable();
                    props.dedup();
                    props
                },
                to_nat: {
                    let mut to_nat = self.to_nat;
                    to_nat.sort_unstable();
                    to_nat.dedup();
                    to_nat
                },
                unwritten: {
                    let mut unwritten = self.unwritten;
                    unwritten.sort_unstable();
                    unwritten
                },
                opened,
            }),
            logical: None,
        }
    }

    /// What meets each requirement, given what the solver picked: a
    /// bound as it is, an implementation at the arguments that match it,
    /// with what meets its own bounds in turn. `None` when an
    /// implementation's arguments are not found by matching.
    fn call_impls(
        &mut self,
        required: &[TraitApplication],
        picked: &[crate::queries::Picked],
        depth: usize,
    ) -> Option<Vec<CallImpl>> {
        // The solver has already shown every chain finite; this only
        // guards the walk that retraces it.
        if depth > 64 || required.len() != picked.len() {
            return None;
        }
        let sigs = self.cx.sigs;
        let mut out = Vec::with_capacity(required.len());
        for (goal, pick) in required.iter().zip(picked) {
            let id = match pick {
                crate::queries::Picked::Bound => {
                    out.push(CallImpl::Bound(TraitApplication {
                        interface: goal.interface,
                        receiver: self.final_type(goal.receiver),
                        arguments: goal.arguments.iter().map(|t| self.final_type(*t)).collect(),
                    }));
                    continue;
                }
                crate::queries::Picked::Impl(id) => *id,
            };
            let imp = &sigs.impls[id.0 as usize];
            let fresh = self.fresh_args(imp.generics.len());
            let head = imp.application()?;
            let receiver = self.tys.subst(head.receiver, &fresh);
            // a bound written with logical arguments (`T: Tagged<a>`) holds
            // them in place; an implementation's head keeps them apart,
            // outside selection, and they fix its index parameters
            let (types, indices) = split_logical(sigs, goal);
            if !self.unify(receiver, goal.receiver) || head.arguments.len() != types.len() {
                return None;
            }
            for (a, b) in head.arguments.iter().zip(&types) {
                let a = self.tys.subst(*a, &fresh);
                if !self.unify(a, *b) {
                    return None;
                }
            }
            if indices.len() == imp.interface_indices.len() {
                for (a, b) in imp.interface_indices.iter().zip(&indices) {
                    let a = self.tys.subst(*a, &fresh);
                    self.unify(a, *b);
                }
            }
            let args: Vec<Ty> = fresh.iter().map(|t| self.final_type(*t)).collect();
            let own: Vec<TraitApplication> = imp
                .bounds
                .iter()
                .map(|b| TraitApplication {
                    interface: b.interface,
                    receiver: self.tys.subst(b.receiver, &args),
                    arguments: b
                        .arguments
                        .iter()
                        .map(|t| self.tys.subst(*t, &args))
                        .collect(),
                })
                .collect();
            let nested = if own.is_empty() {
                Vec::new()
            } else {
                match crate::queries::parameter_requirements(
                    &self.cx.reader,
                    sigs,
                    &self.tys,
                    &self.f,
                    (imp.file, &imp.generics),
                    &args,
                    &own,
                ) {
                    Ok(crate::queries::CallEvidence::Satisfied(_, picked)) => {
                        self.call_impls(&own, &picked, depth + 1)?
                    }
                    Err(_) => {
                        let picked = self.direct_evidence(&own, depth + 1)?;
                        self.call_impls(&own, &picked, depth + 1)?
                    }
                    _ => return None,
                }
            };
            out.push(CallImpl::Impl { id, args, nested });
        }
        Some(out)
    }

    /// Evidence for `required` that needs no search: each requirement is
    /// one the caller assumes (a bound of it, or a supertrait of one), or
    /// the head of an implementation, at no parameters of its own or, for
    /// a member of that implementation, at its own parameters. Coherence
    /// keeps implementation heads apart, so such an implementation is the
    /// only one; `None` where a requirement is neither.
    fn direct_evidence(
        &mut self,
        required: &[TraitApplication],
        depth: usize,
    ) -> Option<Vec<crate::queries::Picked>> {
        if depth > 64 {
            return None;
        }
        let assumed = self.assumed_requirements();
        let sigs = self.cx.sigs;
        let mut picked = Vec::with_capacity(required.len());
        for goal in required {
            let goal = TraitApplication {
                interface: goal.interface,
                receiver: self.final_type(goal.receiver),
                arguments: goal.arguments.iter().map(|t| self.final_type(*t)).collect(),
            };
            if assumed.contains(&goal) {
                picked.push(crate::queries::Picked::Bound);
                continue;
            }
            // the implementations of the goal's trait alone (RFC 0056):
            // a body reads that trait's set, not every implementation
            let candidates = sigs
                .impls_of_trait
                .get(&goal.interface)
                .map_or(&[][..], Vec::as_slice);
            let mut heads = candidates.iter().copied().filter(|&i| {
                sigs.impls.get(i.0 as usize).is_some_and(|imp| {
                    (imp.generics.is_empty() || self.f.owner == Some(i))
                        && imp.application().as_ref() == Some(&goal)
                })
            });
            let (Some(i), None) = (heads.next(), heads.next()) else {
                return None;
            };
            picked.push(crate::queries::Picked::Impl(i));
        }
        Some(picked)
    }

    /// The requirements the caller assumes: its bounds, and what each
    /// requires (supertraits and `where` clauses), transitively.
    fn assumed_requirements(&mut self) -> Vec<TraitApplication> {
        let mut out: Vec<TraitApplication> = Vec::new();
        let mut todo: Vec<TraitApplication> = self.f.bounds.clone();
        while let Some(b) = todo.pop() {
            if out.contains(&b) || out.len() > 256 {
                continue;
            }
            if let Some(t) = self.cx.sigs.traits.get(&b.interface) {
                let args: Vec<Ty> = std::iter::once(b.receiver)
                    .chain(b.arguments.iter().copied())
                    .collect();
                // its supertraits and its `where` clauses, whatever their
                // receiver (`gen.trait.assoc-bound`)
                for sup in &t.bounds {
                    todo.push(TraitApplication {
                        interface: sup.interface,
                        receiver: self.tys.subst(sup.receiver, &args),
                        arguments: sup
                            .arguments
                            .iter()
                            .map(|t| self.tys.subst(*t, &args))
                            .collect(),
                    });
                }
            }
            out.push(b);
        }
        // a bound on a type parameter is met by its model too: a trait's
        // logic members are read over each type's model (`logic.model`),
        // so a logic function called with `<T as Model>::M` uses `T`'s
        if let Some(model) = self.cx.sigs.model_trait {
            let params: Vec<TraitApplication> = out
                .iter()
                .filter(|b| {
                    b.interface != model && matches!(self.tys.kind(b.receiver), Kind::Param(_))
                })
                .cloned()
                .collect();
            let mut images = Vec::with_capacity(params.len());
            for b in params {
                if let Some(receiver) = self.model_projection(b.receiver) {
                    images.push(TraitApplication { receiver, ..b });
                }
            }
            for b in images {
                if !out.contains(&b) {
                    out.push(b);
                }
            }
        }
        out
    }

    /// What meets the bounds of a trait member applied by an operator.
    fn member_impls(&mut self, member: FnId, arguments: &[Ty]) -> Option<Vec<CallImpl>> {
        let f = &self.cx.sigs.fns[member.0 as usize];
        let required: Vec<TraitApplication> = f
            .bounds
            .iter()
            .map(|b| TraitApplication {
                interface: b.interface,
                receiver: self.tys.subst(b.receiver, arguments),
                arguments: b
                    .arguments
                    .iter()
                    .map(|t| self.tys.subst(*t, arguments))
                    .collect(),
            })
            .collect();
        match crate::queries::call_requirements(
            &self.cx.reader,
            self.cx.sigs,
            &self.tys,
            &self.f,
            f,
            arguments,
            &required,
        ) {
            Ok(crate::queries::CallEvidence::Satisfied(_, picked)) => {
                self.call_impls(&required, &picked, 0)
            }
            // as for a call: what the solver cannot represent may still be
            // met directly
            Err(_) => {
                let picked = self.direct_evidence(&required, 0)?;
                self.call_impls(&required, &picked, 0)
            }
            _ => None,
        }
    }

    /// What the bounds of each implementation a call uses fix,
    /// `impl<I: Tr<N = U>> ..`, holds at the arguments it is used at.
    fn impl_equalities(&mut self, span: Span, found: &[CallImpl]) {
        for c in found {
            let CallImpl::Impl { id, args, nested } = c else {
                continue;
            };
            self.impl_equalities(span, nested);
            let imp = &self.cx.sigs.impls[id.0 as usize];
            for e in &imp.equalities {
                let written_projection = self.tys.subst(e.projection, args);
                let projection = self.resolved_type(written_projection);
                let value = self.tys.subst(e.value, args);
                let value = self.resolved_type(value);
                if self.unify(projection, value) {
                    continue;
                }
                let binding = self.cx.reader.node(e.file, e.node);
                let written = binding.text(self.cx.reader.text(e.file)).to_string();
                let (named, is, wanted) = (
                    self.show(written_projection),
                    self.show(projection),
                    self.show(value),
                );
                let implemented = self.tys.subst(imp.self_ty, args);
                let implemented = self.show(implemented);
                let d = Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    format!(
                        "`{named}` is `{is}`, and the implementation used for `{implemented}` requires `{wanted}`"
                    ),
                    span,
                    format!("uses the implementation for `{implemented}`"),
                );
                let d = self
                    .point(
                        d,
                        e.file,
                        binding.span(),
                        format!("the implementation requires `{written}`"),
                    )
                    .help("use a type whose associated type is the one required");
                self.report(d);
            }
        }
    }

    fn missing_requirement(
        &mut self,
        span: Span,
        callee: &FnSig,
        arguments: &[Ty],
        required: &[TraitApplication],
        failure: crate::queries::RequirementFailure,
    ) {
        use crate::queries::RequirementFailure as F;
        let (message, label, note, help, declaration) = match failure {
            F::Copy(i) | F::Discard(i) => {
                let class = if matches!(failure, F::Copy(_)) {
                    "Copy"
                } else {
                    "Discard"
                };
                let ty = self.show(arguments[i]);
                let p = &callee.generics[i];
                let why = if class == "Discard" && p.bound_nodes.is_empty() {
                    format!("`{}` requires `Discard` by default", p.name)
                } else {
                    format!("`{}` requires `{class}`", p.name)
                };
                (
                    format!(
                        "`{ty}` does not satisfy `{class}` required by `{}`",
                        callee.name
                    ),
                    format!("`{ty}` is not known to satisfy `{class}`"),
                    why,
                    format!(
                        "use a type with `{class}` evidence, or change the function's declared requirements and check its body again"
                    ),
                    if p.decl == u32::MAX {
                        callee.name_span
                    } else {
                        self.cx.reader.node(callee.file, p.decl).span()
                    },
                )
            }
            F::Bound(i) => {
                let b = &required[i];
                let ty = self.show(b.receiver);
                let name = self
                    .cx
                    .reader
                    .resolved()
                    .world
                    .item(b.interface)
                    .name
                    .clone();
                let args = b
                    .arguments
                    .iter()
                    .map(|t| self.show(*t))
                    .collect::<Vec<_>>();
                let bound = if args.is_empty() {
                    name
                } else {
                    format!("{name}<{}>", args.join(", "))
                };
                (format!("`{ty}` does not satisfy `{bound}` required by `{}`",callee.name),
                    format!("missing `{ty}: {bound}`"), format!("the signature requires `{ty}: {bound}`"),
                    "provide an applicable implementation, or declare the required bound on the caller's type parameter".into(),
                    callee.name_span)
            }
            F::TypeArgument(i) => {
                let ty = self.show(arguments[i]);
                (
                    format!("`{ty}` is not a valid type argument for `{}`", callee.name),
                    "this type's own requirements are not satisfied".into(),
                    format!("supplied for `{}`", callee.generics[i].name),
                    "satisfy the bounds of the type and its associated projections".into(),
                    if callee.generics[i].decl == u32::MAX {
                        callee.name_span
                    } else {
                        self.cx
                            .reader
                            .node(callee.file, callee.generics[i].decl)
                            .span()
                    },
                )
            }
        };
        let d = Diagnostic::new(codes::GENERIC_REQUIREMENT, message, span, label);
        let d = self.point(d, callee.file, declaration, note).help(help);
        self.report(d);
    }

    // ---- statements ------------------------------------------------------

    /// A block, against what it is expected to be. `body`: it is a
    /// function's body, so a missing value is reported as such.
    fn block(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>, body: bool) -> Ty {
        let parent = self.lexical_block.replace(n.span());
        let mut t = self.block_inner(n, exp, body);
        self.lexical_block = parent;
        let end = n.children().last().map_or(n.span(), |c| c.span());
        self.end_opened(n.span(), t, end);
        if self.reject_escaping_index(t, n.span().start, body, n.span()) {
            t = self.error_ty();
        }

        if self.cx.locals {
            self.exprs.push((n.index(), t));
        }
        t
    }

    fn reject_escaping_index(
        &mut self,
        ty: Ty,
        destination: u32,
        returning: bool,
        at: Span,
    ) -> bool {
        fn escapes(f: &Fcx<'_, '_>, ty: Ty, destination: u32, returning: bool) -> bool {
            match f.kind(ty) {
                Kind::ScopedIndex(key, _) => f.lending_blocks.get(&key).is_some_and(|span| {
                    returning || destination <= span.start || destination >= span.end
                }),
                Kind::Adt(_, args)
                | Kind::Tuple(args)
                | Kind::Std(_, args)
                | Kind::Associated(_, _, args) => f
                    .tys
                    .list(args)
                    .iter()
                    .any(|&t| escapes(f, t, destination, returning)),
                Kind::Array(t, _) | Kind::Slice(t) | Kind::Lent(t, _) => {
                    escapes(f, t, destination, returning)
                }
                Kind::Arrow(a, b) => {
                    escapes(f, a, destination, returning) || escapes(f, b, destination, returning)
                }
                Kind::FnPtr(l, r, _) => {
                    f.tys
                        .list(l)
                        .iter()
                        .any(|&t| escapes(f, t, destination, returning))
                        || escapes(f, r, destination, returning)
                }
                _ => false,
            }
        }
        if self.lending_blocks.is_empty() || !escapes(self, ty, destination, returning) {
            return false;
        }
        self.report(Diagnostic::new(
            codes::USING_KEY_ESCAPE,
            "this value carries a scope's lifetime outside that scope",
            at,
            "the lifetime ends before this value can be used here",
        ).help("read through the reference inside the `using` scope and carry out the value you read"));
        true
    }

    fn block_inner(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>, body: bool) -> Ty {
        let result = std::mem::take(&mut self.result);
        let stmts: Vec<Node<'r>> = n.children().filter(|c| !c.is_token()).collect();
        // the value of a block is its last statement if that is an
        // expression with no `;`
        let tail = stmts
            .last()
            .copied()
            .filter(|s| s.kind() == K::ExprStmt && s.child(K::Semi).is_none());
        let mut diverges = false;
        let last_index = stmts.len().saturating_sub(1);
        for (i, s) in stmts.iter().enumerate() {
            if tail.is_some_and(|t| t.index() == s.index()) {
                break;
            }
            let t = self.statement(*s, i == last_index);
            if matches!(self.kind(t), Kind::Never) {
                diverges = true;
            }
        }
        match tail.and_then(|s| s.children().find(|c| is_expr(c.kind()))) {
            Some(e) => {
                self.result = result;
                self.check(e, exp)
            }
            None => {
                if diverges {
                    return self.never();
                }
                let unit = self.unit();
                if let Some(exp) = exp
                    && !self.unify(unit, exp.ty)
                {
                    let want = self.show(exp.ty);
                    let close = n.children().last().map_or(n.span(), |c| c.span());
                    let mut d = Diagnostic::new(
                        codes::MISMATCH,
                        if body {
                            format!(
                                "the function returns `{want}`, and its body ends without a value"
                            )
                        } else {
                            format!("expected `{want}`, and the block ends without a value")
                        },
                        close,
                        "the block ends here",
                    );
                    if let Some(why) = &exp.why {
                        let text = why.reason.text(&want);
                        d = self.point(d, why.file, why.span, text);
                    }
                    // a last expression with a `;` that would be the value
                    if let Some(last) = stmts.last()
                        && last.kind() == K::ExprStmt
                        && let Some(semi) = last.child(K::Semi)
                    {
                        d = d.fix(
                            "remove the `;` to make the last expression the value",
                            semi.span(),
                            "",
                        );
                    }
                    self.report(d);
                }
                unit
            }
        }
    }

    /// A statement's normal completion type, or `!` if evaluation cannot finish.
    fn statement(&mut self, s: Node<'r>, last: bool) -> Ty {
        match s.kind() {
            K::LetStmt => self.let_stmt(s),
            K::ExprStmt => {
                let Some(e) = s.children().find(|c| is_expr(c.kind())) else {
                    return self.unit();
                };
                // a block-like expression with no `;` before the end is a
                // statement, and has no value
                if block_like(e.kind()) && s.child(K::Semi).is_none() && !last {
                    let unit = self.unit();
                    let exp = Exp {
                        ty: unit,
                        why: None,
                    };
                    let found = self.check(e, None);
                    self.expect(e, found, Some(&exp));
                    return found;
                }
                self.check(e, None)
            }
            K::RewriteStmt => self.rewrite_stmt(s),
            // a declaration inside a block: not this stage's
            _ => self.unit(),
        }
    }

    /// `rewrite t => u using p;` (`logic.rewrite`): `t` and `u` are terms
    /// of one type, or two propositions, and `p` is a proof.
    fn rewrite_stmt(&mut self, s: Node<'r>) -> Ty {
        let parts = exprs(s);
        self.logical(|s| {
            if let Some(&from) = parts.first() {
                let t = s.check(from, None);
                if let Some(&to) = parts.get(1) {
                    let exp = Exp {
                        ty: t,
                        why: s.why(
                            from.span(),
                            Reason::Said("the two sides of a rewrite have one type"),
                        ),
                    };
                    s.check(to, Some(&exp));
                }
            }
            if let Some(&proof) = parts.get(2) {
                let ty = s.mk(Kind::Proof);
                let exp = Exp {
                    ty,
                    why: s.why(proof.span(), Reason::Said("`using` gives a proof")),
                };
                s.check(proof, Some(&exp));
            }
        });
        self.unit()
    }

    /// `|x, h| ..` where a proof is expected: a proof of a `forall` or an
    /// implication (`logic.prop.forall`). Which proposition it proves is
    /// the logical checker's to find, from where the proof stands; a
    /// parameter not written with its type takes the one its uses give.
    fn proof_closure(&mut self, n: Node<'r>) -> Ty {
        for p in n
            .child(K::Params)
            .into_iter()
            .flat_map(|ps| ps.children())
            .filter(|c| c.kind() == K::ClosureParam)
        {
            let ty = match p.children().find(|c| crate::items::is_type_node(c.kind())) {
                Some(t) => self.lower(t),
                None => self.fresh(VarKind::Any),
            };
            if let Some(pat) = p.children().find(|c| is_pattern(c.kind())) {
                self.pattern(pat, ty, Mode::Val);
            }
        }
        let proof = self.mk(Kind::Proof);
        if let Some(body) = first_expr(n) {
            let exp = Exp {
                ty: proof,
                why: self.why(
                    body.span(),
                    Reason::Said("the closure proves a proposition"),
                ),
            };
            self.check(body, Some(&exp));
        }
        proof
    }

    /// `|x: A, ..| e` in logic: a function of the logic, typed
    /// `A -> .. -> B`. What is expected gives the types not written.
    fn logic_closure(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let mut expected = exp.map(|e| e.ty);
        let mut params = Vec::new();
        for p in n
            .child(K::Params)
            .into_iter()
            .flat_map(|ps| ps.children())
            .filter(|c| c.kind() == K::ClosureParam)
        {
            let given = match expected.map(|e| self.kind(e)) {
                Some(Kind::Arrow(a, b)) => {
                    expected = Some(b);
                    Some(a)
                }
                _ => {
                    expected = None;
                    None
                }
            };
            let ty = match p.children().find(|c| crate::items::is_type_node(c.kind())) {
                Some(t) => {
                    let written = self.lower(t);
                    match given {
                        // a mismatch is reported here once: the closure
                        // is then of the type expected
                        Some(a) => {
                            let exp = Exp {
                                ty: a,
                                why: self.why(
                                    t.span(),
                                    Reason::Said("the parameter type expected here"),
                                ),
                            };
                            self.expect(t, written, Some(&exp));
                            a
                        }
                        None => written,
                    }
                }
                None => given.unwrap_or_else(|| self.fresh(VarKind::Any)),
            };
            if let Some(pat) = p.children().find(|c| is_pattern(c.kind())) {
                self.pattern(pat, ty, Mode::Val);
            }
            params.push(ty);
        }
        let ret = match first_expr(n) {
            Some(body) => match expected {
                Some(r) => {
                    let exp = Exp {
                        ty: r,
                        why: self.why(body.span(), Reason::Said("the function's result type")),
                    };
                    self.check(body, Some(&exp));
                    r
                }
                None => self.check(body, None),
            },
            None => self.unknown(),
        };
        let ty = params
            .into_iter()
            .rev()
            .fold(ret, |b, a| self.mk(Kind::Arrow(a, b)));
        self.expect(n, ty, exp);
        ty
    }

    fn lending(&mut self, statement: Node<'r>) -> Option<()> {
        let call = first_expr(statement).filter(|e| e.kind() == K::MethodCall)?;
        let method = call
            .children()
            .skip_while(|n| n.kind() != K::Dot)
            .find(|n| n.kind() == K::Ident)?;
        let method = method.text(self.text);
        let (mode, binding) = match method {
            "lend" => (Mode::Shr, self.cx.shared_reference),
            "lend_mut" => (Mode::Mut, self.cx.mutable_reference),
            _ => return None,
        };
        if !Self::args_of(call).is_empty() || call.child(K::GenericArgs).is_some() {
            return None;
        }
        // `using<k> p.lend() as r`: the key's name, if written, and the value's
        let value_pattern = statement.children().find(|c| is_pattern(c.kind()))?;
        let key_pattern = match statement.child(K::UsingKey) {
            Some(key) => Some(key.children().find(|c| c.kind() == K::IdentPat)?),
            None => None,
        };
        if value_pattern.kind() != K::IdentPat {
            return None;
        }
        let (reference, lifetime) = binding?;
        let place = first_expr(call)?;
        let pointee = self.check(place, None);
        let has_lend = match self.kind(pointee) {
            Kind::Adt(id, _) => self.find_method_quiet(id, method) ||
                self.cx.sigs.impls_of.get(&id).into_iter().flatten().any(|implementation| {
                    let owner = &self.cx.sigs.impls[implementation.0 as usize];
                    owner.interface.as_ref().is_some_and(|(def, _)| {
                        matches!(def, Def::Item(trait_id) if self.cx.sigs.interface_fns
                            .get(trait_id).is_some_and(|methods| methods.iter().any(|name| name == method)))
                    })
                }),
            Kind::Param(_) | Kind::Associated(..) => !self.bound_methods(pointee, method).is_empty(),
            Kind::Unknown | Kind::Error | Kind::Var(_) => true,
            _ => false,
        };
        if has_lend {
            return None;
        }
        if !self.is_place(place) {
            self.report(Diagnostic::new(
                codes::NOT_A_PLACE,
                "a lending scope requires a place",
                place.span(),
                "this expression does not name a place",
            ));
        } else if mode == Mode::Mut {
            self.require_mutable(place, "lent by `lend_mut`");
        }
        let key = self.mk(Kind::ScopedIndex(statement.index(), lifetime));
        let args = self.tys.mk_list(&[key, pointee]);
        self.lends.insert(
            statement.index(),
            Lending {
                place: place.index(),
                mode,
            },
        );
        if let Some(block) = statement
            .child(K::Block)
            .map(|b| b.span())
            .or(self.lexical_block)
        {
            self.lending_blocks.insert(statement.index(), block);
        }
        if let Some(key_pattern) = key_pattern {
            let token = key_pattern.child(K::Ident)?;
            self.named_scope_keys
                .insert(token.index(), (statement.index(), lifetime));
            self.pattern(key_pattern, key, Mode::Val);
        }
        let reference = self.mk(Kind::Adt(reference, args));
        self.pattern(value_pattern, reference, Mode::Val);
        Some(())
    }

    fn let_stmt(&mut self, s: Node<'r>) -> Ty {
        let pat = s.children().find(|c| is_pattern(c.kind()));
        let annot = s.children().find(|c| crate::items::is_type_node(c.kind()));
        let init = s
            .children()
            .skip_while(|c| c.kind() != K::Eq)
            .find(|c| is_expr(c.kind()));
        let annotated = annot.map(|t| (self.lower(t), t.span()));
        if let Some(t) = annot {
            self.propositions(t);
        }
        // `let x = &p;` names a place
        let (ty, mode, diverges) = if let Some(init) = init
            && init.kind() == K::RefExpr
        {
            let mutable = init.child(K::Mut).is_some();
            let place = first_expr(init);
            let ty = match place {
                Some(p) => {
                    if !self.is_place(p) {
                        self.report(
                            Diagnostic::new(
                                codes::NOT_A_PLACE,
                                "only a place can be named by `let x = &..`",
                                p.span(),
                                "a value, not a place",
                            )
                            .note("`let x = &p;` makes `x` another name for the place `p`; a value is bound with `let x = ..`")
                            .fix("bind the value", Span::new(init.span().start, p.span().start), ""),
                        );
                    }
                    let t = self.check(p, None);
                    if mutable {
                        self.require_mutable(p, "borrowed by `&mut`");
                    }
                    t
                }
                None => self.unknown(),
            };
            if let Some((a, span)) = annotated {
                let exp = Exp {
                    ty: a,
                    why: self.why(span, Reason::Plain),
                };
                if let Some(p) = place {
                    self.expect(p, ty, Some(&exp));
                }
            }
            (ty, if mutable { Mode::Mut } else { Mode::Shr }, false)
        } else {
            let exp = annotated.map(|(ty, span)| Exp {
                ty,
                why: self.why(span, Reason::Annotated),
            });
            let ty = match init {
                Some(e) => self.check(e, exp.as_ref()),
                None => exp
                    .as_ref()
                    .map(|e| e.ty)
                    .unwrap_or_else(|| self.fresh(VarKind::Any)),
            };
            // An annotation fixes the local's type, but cannot make a diverging
            // initializer finish. Preserve that control fact before coercion.
            let diverges = init.is_some() && matches!(self.kind(ty), Kind::Never);
            let ty = exp.as_ref().map_or(ty, |e| e.ty);
            (ty, Mode::Val, diverges)
        };
        // `let p = e else { b };` (`ops.match.let-else`): `b` must not finish
        let otherwise = s
            .children()
            .skip_while(|c| c.kind() != K::Else)
            .find(|c| is_expr(c.kind()));
        if let Some(b) = otherwise {
            let t = self.check(b, None);
            if !matches!(self.kind(t), Kind::Never | Kind::Error) {
                let shown = self.show(t);
                let end = b.children().last().map_or(b.span(), |c| c.span());
                self.report(
                    Diagnostic::new(
                        codes::MISMATCH,
                        "the `else` block of `let .. else` must not finish",
                        end,
                        format!("the block can finish here, with a `{shown}`"),
                    )
                    .note("it runs when the pattern does not match, so there is nothing to bind after it")
                    .help("end it with `return`, `break`, `continue` or a call that does not return"),
                );
            }
        }
        if let Some(p) = pat {
            self.pattern(p, ty, mode);
            if mode != Mode::Val
                && let Some(name) = p.child(K::Ident)
                && let Some(local) = self.locals.get_mut(&name.index())
            {
                local.origin = Origin::Alias;
            }
            self.require_consumed_kept(init, mode, p, ty);
            if otherwise.is_some() {
                self.require_refutable(p, ty, "the `else` of this `let`");
            } else {
                self.require_irrefutable(p, ty, "`let`");
            }
            if init.is_none()
                && p.kind() == K::IdentPat
                && let Some(name) = p.child(K::Ident)
                && let Some(local) = self.locals.get_mut(&name.index())
            {
                local.deferred = true;
            }
        }
        if let Some(list) = s.child(K::PermBinds)
            && let Some(init) = init
            && matches!(init.kind(), K::LoopExpr | K::WhileExpr | K::ForExpr)
        {
            // `let r # (e) = loop gives(..) { .. };`: the loop's proofs
            // (`ops.loop.gives`)
            if let Some(named) = list.child(K::NamedPerms)
                && let Some(gives) = init.child(K::Gives)
            {
                self.loop_labels(named, gives);
            }
            self.bind_proof_names(Some(list));
        } else if let Some(list) = s.child(K::PermBinds)
            && let Some(init) = init
        {
            self.bind_given_records(list, init);
        }
        // `h: let p = e else { .. };` (`ops.match.named.let`)
        if let Some(h) = s.child(K::Ident) {
            let proof = self.mk(Kind::Proof);
            self.bind(h, proof, false, Mode::Val);
            if let Some(e) = init {
                self.named_let_value(h, e);
            }
        }
        if diverges { self.never() } else { self.unit() }
    }

    fn bind_given_records(&mut self, list: Node<'r>, init: Node<'r>) {
        let call = if init.kind() == K::WithPerms {
            first_expr(init).unwrap_or(init)
        } else {
            init
        };
        let Some((_, target, types)) = self
            .calls
            .iter()
            .rev()
            .find(|call_info| call_info.0 == call.index())
        else {
            return;
        };
        let function = &self.cx.sigs.fns[target.0 as usize];
        if function.record_gives.is_empty() {
            return;
        }
        let declaration = self.cx.reader.node(function.file, function.node);
        let text = self.cx.reader.text(function.file);
        let Some(bindings) = crate::items::output_bindings(list, self.text, declaration, text)
        else {
            return;
        };
        let locals = function
            .record_gives
            .iter()
            .filter_map(|entry| {
                Some((
                    bindings.get(entry.position).copied().flatten()?,
                    self.tys.subst(entry.ty, types),
                ))
            })
            .collect::<Vec<_>>();
        for (name, ty) in locals {
            self.bind(name, ty, false, Mode::Val);
        }
    }

    fn lower(&mut self, t: Node<'r>) -> Ty {
        self.type_lowerer().ty(t)
    }

    fn type_lowerer(&mut self) -> Lower<'_, 'r, Types<'r>> {
        let self_ty = self.f.self_ty;
        Lower {
            heads: &self.cx.sigs.short_heads,
            reader: &self.cx.reader,
            interner: &mut self.tys,
            file: self.file,
            generics: &self.f.generics,
            scoped_indices: Some(&self.named_scope_keys),
            self_ty,
            trait_context: self
                .f
                .trait_owner
                .and_then(|id| self.f.bounds.iter().find(|b| b.interface == id).cloned())
                .or_else(|| {
                    self.f
                        .owner
                        .and_then(|id| self.cx.sigs.impls[id.0 as usize].application())
                }),
            // an alias is expanded here, and its errors are in its own file
            diags: &mut self.diags,
            aliases: &self.cx.sigs.aliases,
            expanding: Vec::new(),
            binders: Vec::new(),
            extra_bounds: &self.f.bounds[self.sig.bounds.len() + self.implied_bounds..],
            short_queries: vec![],
            filled: Some(&mut self.filled),
            equalities: Vec::new(),
        }
    }

    // ---- places ----------------------------------------------------------

    /// The local a place expression is rooted in.
    fn root(&self, e: Node<'r>) -> Option<(u32, &Local)> {
        let base = Self::place_base(e);
        if base.kind() != K::PathExpr {
            return None;
        }
        let names = segments(base);
        let [name] = names.as_slice() else {
            return None;
        };
        let Def::Local(local) = self.cx.reader.def(self.file, name.index())? else {
            return None;
        };
        self.locals.get(&local.decl).map(|l| (local.decl, l))
    }

    /// The fields a place selects from its root, outermost last; an index
    /// selects an unknown part, so the path stops before it.
    fn field_path(&self, mut e: Node<'r>) -> Vec<String> {
        let mut path = Vec::new();
        loop {
            match e.kind() {
                K::FieldExpr => {
                    if let Some(tok) = e
                        .children()
                        .skip_while(|c| c.kind() != K::Dot)
                        .find(|c| matches!(c.kind(), K::Ident | K::Int))
                    {
                        path.push(tok.text(self.text).to_string());
                    }
                }
                K::IndexExpr => path.clear(),
                K::ParenExpr | K::WithPerms | K::ByExpr => {}
                _ => break,
            }
            match first_expr(e) {
                Some(inner) => e = inner,
                None => break,
            }
        }
        path.reverse();
        path
    }

    fn place_base(mut base: Node<'r>) -> Node<'r> {
        while matches!(
            base.kind(),
            K::FieldExpr | K::IndexExpr | K::ParenExpr | K::WithPerms | K::ByExpr
        ) && let Some(inner) = first_expr(base)
        {
            base = inner;
        }
        base
    }

    fn selected_mode(&self, base: Node<'r>) -> Option<Mode> {
        if !matches!(base.kind(), K::CallExpr | K::MethodCall) {
            return None;
        }
        let (_, selected, _) = self
            .calls
            .iter()
            .rev()
            .find(|(node, _, _)| *node == base.index())?;
        Some(self.cx.sigs.fns[selected.0 as usize].ret_mode)
    }

    /// Whether an expression is a place (`values.place`). A call is one if
    /// what it calls may be an accessor: one that returns by `&` or `&mut`,
    /// or one this stage knows nothing of.
    fn is_place(&self, e: Node<'r>) -> bool {
        match e.kind() {
            K::Lit => e.child(K::Str).is_some_and(|token| {
                let text = token.text(self.text);
                text.starts_with('"') || text.starts_with("r\"")
            }),
            K::PathExpr | K::FieldExpr | K::IndexExpr => true,
            // `e # (p)` is `e`, given what it needs
            K::ParenExpr | K::WithPerms => first_expr(e).is_some_and(|i| self.is_place(i)),
            // `(xs[i] by h)` is the place `xs[i]` (`ops.by.place`); after
            // another place, `by` is reported as owing nothing
            K::ByExpr => first_expr(e).is_some_and(|i| self.is_place(i)),
            K::PrefixExpr => e.child(K::Star).is_some(),
            K::CallExpr => self.called(e).is_none_or(|f| f.ret_mode != Mode::Val),
            K::MethodCall => true,
            _ => false,
        }
    }

    /// The function of the program a call names by its path, if it names one.
    fn called(&self, call: Node<'r>) -> Option<&'r FnSig> {
        let callee = call.children().find(|c| is_expr(c.kind()))?;
        if callee.kind() != K::PathExpr {
            return None;
        }
        let last = last_segment(callee)?;
        match self.cx.reader.def(self.file, last.index())? {
            Def::Local(l) => self
                .cx
                .sigs
                .local_fns
                .get(&(self.file, l.decl))
                .map(|f| &self.cx.sigs.fns[f.0 as usize]),
            Def::Item(id) => {
                let sigs = self.cx.sigs;
                sigs.fn_of_item.get(&id).map(|f| &sigs.fns[f.0 as usize])
            }
            _ => None,
        }
    }

    /// `values.local`: a place that is assigned or borrowed by `&mut` is
    /// rooted in a local declared `mut`, or in a parameter or alias held
    /// by `&mut`.
    fn require_mutable(&mut self, e: Node<'r>, doing: &str) {
        let mut place = e;
        while matches!(place.kind(), K::ParenExpr | K::WithPerms | K::ByExpr)
            && let Some(inner) = first_expr(place)
        {
            place = inner;
        }
        if place.kind() == K::Lit && place.child(K::Str).is_some() && self.is_place(place) {
            self.report(Diagnostic::new(
                codes::NOT_MUTABLE,
                "cannot mutably borrow an immutable text literal",
                place.span(),
                "this literal can only be borrowed by &",
            ));
            return;
        }
        let base = Self::place_base(place);
        if self.selected_mode(base) == Some(Mode::Shr) {
            self.report(Diagnostic::new(
                codes::NOT_MUTABLE,
                format!(
                    "a shared accessor yields a read-only place, so this place cannot be {doing}"
                ),
                e.span(),
                "the accessor returns by `&`",
            ));
            return;
        }
        let Some((decl, local)) = self.root(e) else {
            return;
        };
        let path = self.field_path(e);
        if self
            .guarded
            .iter()
            .any(|(d, held)| *d == decl && (held.starts_with(&path) || path.starts_with(held)))
        {
            let name = local.name.clone();
            self.report(
                Diagnostic::new(
                    codes::GUARD_CHANGES,
                    format!("a guard cannot change `{name}`"),
                    e.span(),
                    format!("{doing} in a guard"),
                )
                .note("a guard only tests: the arms after it match the scrutinee as it was, and the arm's bindings are borrowed from it")
                .help("change it in the arm's body, or before the `match`"),
            );
            return;
        }
        // a local declared without a value is given one by assignment;
        // whether it is given one twice is for the stage that follows moves
        let whole = e.kind() == K::PathExpr;
        if local.mutable || (local.deferred && whole && doing == "assigned") {
            return;
        }
        let (name, span, mode, origin) = (local.name.clone(), local.span, local.mode, local.origin);
        let _ = decl;
        let shown = &self.text[e.span().start as usize..e.span().end as usize];
        let mut d = Diagnostic::new(
            codes::NOT_MUTABLE,
            match mode {
                Mode::Shr => format!("`{name}` is held by `&`, so `{shown}` cannot be {doing}"),
                _ => format!("`{name}` is not declared `mut`, so `{shown}` cannot be {doing}"),
            },
            e.span(),
            format!("{doing} here"),
        );
        d = match (mode, origin) {
            (Mode::Shr, Origin::Param | Origin::Need) => d
                .also(span, "taken by `&`")
                .help(format!("take `{name}` by `&mut` to change it")),
            (Mode::Shr, Origin::Receiver) => d
                .also(span, "taken by `&`")
                .help("take `&mut self` to change it"),
            (Mode::Shr, Origin::Alias) => d.also(span, "named by `&`").help(format!(
                "name the place with `let {name} = &mut ..` to change it"
            )),
            (Mode::Shr, _) => d
                .also(span, "bound by a `match` on a borrow by `&`")
                .help("match on `&mut ..` to change it"),
            (_, Origin::Receiver) => d
                .also(span, "taken by value")
                .help("take `&mut self` to change it"),
            _ => d.also(span, "declared here").fix(
                format!("declare `{name}` with `mut`"),
                Span::at(span.start),
                "mut ",
            ),
        };
        self.report(d);
    }

    // ---- expressions -----------------------------------------------------

    /// An expression against what it is expected to be.
    fn check(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let result = self.result;
        let t = self.check_inner(n, exp);
        let mut t = self.resolved_type(t);
        // in logical code, `unreachable(p)` is a value of the type expected
        // where it stands (`logic.unreachable.logic`)
        if self.logic
            && let Some(exp) = exp
            && matches!(self.kind(t), Kind::Never)
            && self.calls_unreachable(n)
        {
            t = exp.ty;
        }
        if result
            && self.f.ret_mode != Mode::Val
            && matches!(
                n.kind(),
                K::PathExpr
                    | K::CallExpr
                    | K::MethodCall
                    | K::FieldExpr
                    | K::IndexExpr
                    | K::WithPerms
                    | K::Lit
                    | K::StructExpr
                    | K::ArrayExpr
                    | K::RepeatExpr
                    | K::BinExpr
                    | K::ChainExpr
                    | K::PrefixExpr
                    | K::CastExpr
            )
            && !matches!(self.kind(t), Kind::Error | Kind::Never)
        {
            self.check_yielded_place(n, self.f.ret_mode == Mode::Mut);
        }
        if self.cx.locals {
            self.exprs.push((n.index(), t));
        }
        if self.by_operands {
            self.by_types.push((n.index(), t));
        }
        t
    }

    /// Whether `n` is a call of std's `unreachable`.
    fn calls_unreachable(&self, n: Node<'r>) -> bool {
        n.kind() == K::CallExpr
            && self.cx.sigs.unreachable.is_some_and(|id| {
                let fid = self.cx.sigs.fn_of_item.get(&id);
                self.calls
                    .iter()
                    .rev()
                    .find(|(at, ..)| *at == n.index())
                    .is_some_and(|(_, f, _)| Some(f) == fid)
            })
    }

    fn check_inner(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let result = std::mem::take(&mut self.result);
        if n.kind() == K::CallExpr {
            self.any_expected = exp
                .map(|e| self.shallow(e.ty))
                .filter(|t| matches!(self.kind(*t), Kind::Any(..)));
        }
        if matches!(n.kind(), K::CallExpr | K::StructExpr | K::PathExpr) {
            self.model_expected = match exp {
                Some(e) if self.logic && self.model_view(e.ty).is_some() => Some(e.ty),
                _ => None,
            };
        }
        match n.kind() {
            K::Block => {
                self.result = result;
                self.block(n, exp, false)
            }
            K::ParenExpr if exprs(n).len() == 1 => {
                self.result = result;
                self.check(exprs(n)[0], exp)
            }
            K::ByExpr => {
                self.result = result;
                self.by_expr(n, exp)
            }
            K::UsingExpr => {
                let mut values = n.children().filter(|child| is_expr(child.kind()));
                let (Some(head), Some(body)) = (values.next(), values.next()) else {
                    return self.error_ty();
                };
                if self.lending(n).is_none() {
                    let ty = self.check(head, None);
                    self.absorb(ty);
                    if let Some(pattern) = n.children().find(|c| is_pattern(c.kind())) {
                        let entered = self.unknown();
                        self.pattern(pattern, entered, Mode::Val);
                    }
                }
                self.result = result;
                self.block(body, exp, false)
            }
            K::IfExpr => self.if_expr(n, exp, result),
            K::LetExpr => self.let_link(n, exp),
            K::MatchExpr => self.match_expr(n, exp, result),
            K::MatchesExpr => {
                let t = self.matches_form(n);
                self.expect(n, t, exp);
                t
            }
            // what each `break` gives is checked against what is expected
            K::LoopExpr => self.loop_body(n, LoopKind::Loop, exp),
            K::WhileExpr => self.while_expr(n, exp),
            K::ForExpr => self.for_expr(n, exp),
            K::RefExpr if result && self.f.ret_mode != Mode::Val => {
                self.returned_borrow(n, exp, self.f.ret_mode)
            }
            // an accessor's result that is a tuple of places: each component
            // is a place yielded in its own mode (`fn.accessor.one`)
            K::TupleExpr
                if result
                    && !self.f.ret_places.is_empty()
                    && exprs(n).len() == self.f.ret_places.len() =>
            {
                let parts = exprs(n);
                let expected: Vec<Option<Exp<'r>>> = match exp
                    .map(|e| (self.kind(self.shallow(e.ty)), e.why.clone()))
                {
                    Some((Kind::Tuple(l), why)) if self.tys.list(l).len() == parts.len() => self
                        .tys
                        .list(l)
                        .iter()
                        .map(|t| {
                            Some(Exp {
                                ty: *t,
                                why: why.clone(),
                            })
                        })
                        .collect(),
                    _ => parts.iter().map(|_| None).collect(),
                };
                let modes = self.f.ret_places.clone();
                let mut tys = Vec::new();
                for ((part, e), mode) in parts.into_iter().zip(&expected).zip(modes) {
                    tys.push(self.yielded_component(part, e.as_ref(), mode));
                }
                let l = self.tys.mk_list(&tys);
                let t = self.mk(Kind::Tuple(l));
                self.expect(n, t, exp);
                t
            }
            // A permission step can return a permission and a proof
            // together. Supply the expected proof type to an explicit
            // hole just as for a single proof result. The proposition
            // comes from the corresponding dependent result in Core.
            K::TupleExpr
                if result
                    && self.f.logic
                    && n.child(K::Hole).is_some()
                    && let Some(e) = exp
                    && let Kind::Tuple(l) = self.kind(self.shallow(e.ty))
                    && self.tys.list(l).len() == exprs(n).len() =>
            {
                let parts = self.tys.list(l).to_vec();
                let mut tys = Vec::with_capacity(parts.len());
                for (part, ty) in exprs(n).into_iter().zip(parts) {
                    let expected =
                        (part.kind() == K::Hole && self.kind(ty) == Kind::Proof).then(|| Exp {
                            ty,
                            why: e.why.clone(),
                        });
                    tys.push(self.check(part, expected.as_ref()));
                }
                let parts = self.tys.mk_list(&tys);
                let t = self.mk(Kind::Tuple(parts));
                self.expect(n, t, exp);
                t
            }
            // `[a, b]` where an array is expected: each element where its
            // element type is expected
            K::ArrayExpr
                if let Some(e) = exp
                    && let Kind::Array(elem, _) = self.kind(self.shallow(e.ty)) =>
            {
                let t = self.array_literal(n, Some((elem, e)));
                self.expect(n, t, Some(e));
                t
            }
            K::PathExpr if self.names_function_pointer(n, exp) => {
                self.function_pointer(n, exp.expect("expected"))
            }
            K::Lit => {
                // mem.frac spells the whole share as 1. Only select the
                // constructor at a known logical Frac, never by inference
                // from an integer or from a user-defined namesake.
                if self.logic
                    && let Some(e) = exp
                    && let Kind::Adt(id, _) = self.kind(e.ty)
                    && self.cx.reader.std().is_std_item(id, "mem", "Frac")
                    && self.cx.reader.std().lang_item("mem.frac.one").is_some()
                    && let Some(tok) = n.children().next()
                    && tok.kind() == K::Int
                    && matches!(int_value(tok.text(self.text)), Some((1, None)))
                {
                    e.ty
                } else {
                    let t = self.lit(n);
                    self.expect(n, t, exp);
                    t
                }
            }
            // a closure where a proof is expected proves a `forall` or an
            // implication, one parameter per binder (`logic.prop.forall`)
            K::ClosureExpr if exp.is_some_and(|e| self.kind(e.ty) == Kind::Proof) => {
                self.logical(|s| s.proof_closure(n))
            }
            K::ClosureExpr if self.logic => self.logical(|s| s.logic_closure(n, exp)),
            K::QuantExpr => {
                let prop = self.mk(Kind::Prop);
                self.logical(|s| {
                    for p in n
                        .child(K::Params)
                        .into_iter()
                        .flat_map(|ps| ps.children())
                        .filter(|c| c.kind() == K::ClosureParam)
                    {
                        let ty = match p.children().find(|c| crate::items::is_type_node(c.kind())) {
                            Some(t) => {
                                if t.kind() == K::ProofType {
                                    s.proposition(t);
                                }
                                s.lower(t)
                            }
                            None => s.fresh(VarKind::Any),
                        };
                        if let Some(pat) = p.children().find(|c| is_pattern(c.kind())) {
                            s.pattern(pat, ty, Mode::Val);
                        }
                    }
                    if let Some(body) = first_expr(n) {
                        let exp = Exp {
                            ty: prop,
                            why: s.why(
                                n.span(),
                                Reason::Said("a quantifier's body is a proposition"),
                            ),
                        };
                        s.check(body, Some(&exp));
                    }
                });
                self.expect(n, prop, exp);
                prop
            }
            // a hole where a proof is expected: the proof is found later
            K::Hole if exp.is_some_and(|e| self.kind(e.ty) == Kind::Proof) => {
                exp.map_or_else(|| self.unknown(), |e| e.ty)
            }
            // `unfold!(f(args))`: a logical term of `f`'s result type, one
            // layer of `f`'s body at `args` (`logic.unfold.application`)
            K::UnfoldExpr => self.unfold(n, exp),
            K::ProveExpr | K::AssumeExpr => {
                let prop = self.mk(Kind::Prop);
                let proof = self.mk(Kind::Proof);
                let parts = exprs(n);
                self.logical(|s| match n.kind() {
                    K::ProveExpr => {
                        if let Some(p) = parts.first() {
                            let exp = Exp {
                                ty: prop,
                                why: s.why(p.span(), Reason::Said("`prove!` proves a proposition")),
                            };
                            s.check(*p, Some(&exp));
                        }
                        if let Some(by) = parts.get(1).filter(|b| b.kind() != K::ComputeProof) {
                            let exp = Exp {
                                ty: proof,
                                why: s.why(by.span(), Reason::Said("`by` gives a proof")),
                            };
                            s.check(*by, Some(&exp));
                        }
                    }
                    K::AssumeExpr => {
                        if let Some(p) = parts.first() {
                            let exp = Exp {
                                ty: prop,
                                why: s.why(p.span(), Reason::Said("`assume!` takes a proposition")),
                            };
                            s.check(*p, Some(&exp));
                        }
                    }
                    _ => {}
                });
                // The logical checker verifies which proposition the proof
                // inhabits. Concrete runtime contexts can already reject it.
                if let Some(exp) = exp
                    && !matches!(
                        self.kind(exp.ty),
                        Kind::Unknown
                            | Kind::Error
                            | Kind::Var(_)
                            | Kind::Param(_)
                            | Kind::Associated(..)
                            | Kind::ScopedIndex(..)
                            | Kind::Proof
                    )
                {
                    let expected = self.show(exp.ty);
                    self.report(Diagnostic::new(
                        codes::MISMATCH,
                        format!("expected `{expected}`, found a proof"),
                        n.span(),
                        "this expression yields a proof",
                    ));
                    return self.error_ty();
                }
                let t = self.mk(Kind::Proof);
                if let Some(exp) = exp {
                    self.unify(exp.ty, t);
                }
                t
            }
            _ => {
                let t = self.infer(n);
                self.expect(n, t, exp);
                t
            }
        }
    }

    fn check_yielded_place(&mut self, place: Node<'r>, mutable: bool) {
        // A projection of an owned call result still points into the temporary.
        // Resolve the call before consulting the selected declaration's mode.
        let base = Self::place_base(place);
        if !self.is_place(base) || self.selected_mode(base) == Some(Mode::Val) {
            self.report(
                Diagnostic::new(
                    codes::NOT_A_PLACE,
                    "only a place can be borrowed",
                    place.span(),
                    "a value, not a place",
                )
                .note("an accessor yields a place: a parameter it borrows, a part of one, or what another accessor yields"),
            );
            return;
        }
        if mutable {
            self.require_mutable(place, "borrowed by `&mut`");
        }
    }

    /// One component of a tuple of places an accessor yields, in the mode
    /// its signature gives it (`fn.accessor.one`): a place, or a borrow of
    /// one in that mode.
    fn yielded_component(&mut self, part: Node<'r>, exp: Option<&Exp<'r>>, mode: Mode) -> Ty {
        if part.kind() == K::RefExpr {
            let t = self.returned_borrow(part, exp, mode);
            if self.cx.locals {
                self.exprs.push((part.index(), t));
            }
            return t;
        }
        let t = self.check(part, exp);
        if !matches!(self.kind(t), Kind::Error | Kind::Never) {
            self.check_yielded_place(part, mode == Mode::Mut);
        }
        t
    }

    /// `&p` or `&mut p` as an accessor's result, or a component of one: the
    /// place it yields in `mode`.
    fn returned_borrow(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>, mode: Mode) -> Ty {
        let written = if n.child(K::Mut).is_some() {
            Mode::Mut
        } else {
            Mode::Shr
        };
        let Some(place) = first_expr(n) else {
            return self.unknown();
        };
        let t = self.check(place, exp);
        self.check_yielded_place(place, written == Mode::Mut && written == mode);
        if written != mode {
            let start = n.span().start;
            let d = Diagnostic::new(
                codes::WRONG_MODE,
                format!(
                    "`{}` returns its result {}, and it is borrowed {}",
                    self.f.name,
                    mode.written(),
                    written.written()
                ),
                n.span(),
                format!("borrowed {}", written.written()),
            );
            let d = match self.f.ret_span {
                Some(span) => d.also(span, format!("returned {}", mode.written())),
                None => d,
            };
            let d = d.fix(
                "borrow it as the function returns it",
                Span::new(start, place.span().start),
                if mode == Mode::Mut { "&mut " } else { "&" },
            );
            self.report(d);
        }
        t
    }

    fn infer(&mut self, n: Node<'r>) -> Ty {
        match n.kind() {
            K::Lit => self.lit(n),
            // a bare name written as an index term, `A::Bound<p>`
            K::PathExpr | K::PathType => self.path_value(n),
            // `final!(x)`: what `x` holds when its exclusive borrow ends,
            // of the type it holds (`logic.forms`)
            K::FinalExpr => match first_expr(n) {
                Some(e) => self.check(e, None),
                None => self.unknown(),
            },
            // `(h: c)`: of the type of `c`; `h` proves it, or its negation
            // under `||`, in the later operands of its chain
            // (`logic.facts.flow.named`), where resolution scopes it
            K::NamedCond => {
                let t = match first_expr(n) {
                    Some(e) => self.check(e, None),
                    None => self.unknown(),
                };
                if let Some(h) = n.child(K::Ident) {
                    let proof = self.mk(Kind::Proof);
                    self.bind(h, proof, false, Mode::Val);
                }
                t
            }
            // An explicit model capture is a logical value, even when
            // its binding appears in the body of a runtime function.
            K::ModelExpr => match first_expr(n) {
                Some(e) => {
                    let ty = self.logical(|cx| cx.check(e, None));
                    if matches!(self.kind(ty), Kind::Unknown | Kind::Error) {
                        // A projection on an unresolved receiver cannot
                        // support associated member lookup.
                        ty
                    } else if let Kind::Array(t, _) | Kind::Slice(t) = self.kind(ty)
                        && let Some(list) = self.cx.reader.std().lang_item("list")
                    {
                        let elem = self.model_projection(t).unwrap_or(t);
                        let args = self.tys.mk_list(&[elem]);
                        self.mk(Kind::Adt(list, args))
                    } else {
                        self.scalar_model(ty, true)
                            .or_else(|| self.model_projection(ty))
                            .unwrap_or(ty)
                    }
                }
                None => self.unknown(),
            },
            // `snap!(x)`: the snapshot of the place's value, a `Snap<T>`
            // (`logic.capture`)
            K::SnapExpr => match first_expr(n) {
                Some(e) => {
                    let t = self.check(e, None);
                    self.snap(t)
                }
                None => self.unknown(),
            },
            K::ParenExpr | K::TupleExpr => {
                let parts: Vec<Ty> = exprs(n).into_iter().map(|e| self.check(e, None)).collect();
                if n.kind() == K::ParenExpr && parts.len() == 1 {
                    return parts[0];
                }
                let l = self.tys.mk_list(&parts);
                self.mk(Kind::Tuple(l))
            }
            K::ArrayExpr => self.array_literal(n, None),
            K::RepeatExpr => {
                let parts = exprs(n);
                let elem = match parts.first() {
                    Some(e) => self.check(*e, None),
                    None => self.unknown(),
                };
                let len = parts.get(1).and_then(|l| self.type_lowerer().length(*l));
                if let Some(l) = parts.get(1) {
                    let usize_ty = self.mk(Kind::Int(IntTy::Usize));
                    let exp = Exp {
                        ty: usize_ty,
                        why: None,
                    };
                    self.check(*l, Some(&exp));
                }
                self.mk(Kind::Array(elem, len))
            }
            K::CallExpr => self.call(n),
            K::MethodCall => self.method_call(n),
            K::FieldExpr => self.field(n),
            K::IndexExpr => self.index(n),
            K::BinExpr => self.binary(n),
            K::ChainExpr => self.chain(n),
            K::PrefixExpr => self.prefix(n),
            K::CastExpr => self.cast(n),
            K::AssignExpr => self.assign(n),
            K::StructExpr => self.struct_expr(n),
            K::BreakExpr => {
                // `break v # (p)`: the value, and the loop's `gives`
                // entries (`ops.loop.gives`)
                let (value, entries) = match first_expr(n) {
                    Some(w) if w.kind() == K::WithPerms => (
                        w.children().find(|c| {
                            !c.is_token() && !matches!(c.kind(), K::Args | K::NamedPerms)
                        }),
                        Some(w),
                    ),
                    v => (v, None),
                };
                if let Some(w) = entries {
                    let gives = self.loops.last().and_then(|l| l.gives);
                    self.exit_entries(w, gives, "`break`");
                }
                match self.loops.last().map(|l| l.kind) {
                    None => {
                        self.report(Diagnostic::new(
                            codes::OUTSIDE_LOOP,
                            "`break` outside a loop",
                            n.span(),
                            "not inside `loop`, `while` or `for`",
                        ));
                    }
                    Some(_) => {
                        let prev = self.loops.last().and_then(|l| l.value.clone());
                        let ty = match (value, &prev) {
                            (Some(v), _) => self.check(v, prev.as_ref()),
                            (None, Some(exp)) => {
                                let unit = self.unit();
                                self.expect(n, unit, Some(exp));
                                unit
                            }
                            (None, None) => self.unit(),
                        };
                        let why = self.why(n.span(), Reason::FirstBreak);
                        if let Some(l) = self.loops.last_mut() {
                            l.breaks = true;
                            if l.value.is_none() {
                                l.value = Some(Exp { ty, why });
                            }
                        }
                    }
                }
                self.never()
            }
            K::ContinueExpr => {
                if self.loops.is_empty() {
                    self.report(Diagnostic::new(
                        codes::OUTSIDE_LOOP,
                        "`continue` outside a loop",
                        n.span(),
                        "not inside `loop`, `while` or `for`",
                    ));
                }
                self.never()
            }
            K::AbortExpr => self.never(),
            K::ReturnExpr => {
                let f = self.sig;
                let exp = Exp {
                    ty: f.ret,
                    why: f.ret_span.map(|span| Why {
                        file: self.file,
                        span,
                        reason: Reason::Returns,
                    }),
                };
                match first_expr(n) {
                    Some(v) => {
                        self.result = true;
                        if is_entries_after_value(v) {
                            self.return_tails.push(v.index());
                        }
                        self.check(v, Some(&exp));
                    }
                    None => {
                        let unit = self.unit();
                        if !self.unify(unit, f.ret) {
                            self.mismatch(n, &exp, unit);
                        }
                    }
                }
                self.never()
            }
            K::RefExpr => {
                for e in exprs(n) {
                    self.check(e, None);
                }
                self.report(
                    Diagnostic::new(
                        codes::BORROW_AS_VALUE,
                        "a borrow is not a value",
                        n.span(),
                        "a borrow where a value is needed",
                    )
                    .note("`&x` and `&mut x` are written as arguments, as the scrutinee of a `match`, and in `let y = &x;`, which names the place; no expression has a borrow as its value")
                    .help("pass the value itself, or name the place with `let`"),
                );
                self.error_ty()
            }
            K::WithPerms
                if let Some(at) = self.return_tails.iter().position(|&t| t == n.index()) =>
            {
                // `v # (p)` returning `v`: the entries of the function's
                // `gives` (`fn.contract.return`)
                self.return_tails.swap_remove(at);
                let t = match first_expr(n) {
                    Some(e) => self.check(e, None),
                    None => self.unknown(),
                };
                self.return_entries(n);
                t
            }
            K::WithPerms
                if let Some(at) = self.exit_tails.iter().position(|t| t.0 == n.index()) =>
            {
                // `v # (p)` ending a loop's `else` block (`ops.loop.gives`)
                let (_, gives) = self.exit_tails.swap_remove(at);
                let t = match first_expr(n) {
                    Some(e) => self.check(e, None),
                    None => self.unknown(),
                };
                self.exit_entries(n, gives, "`else` block");
                t
            }
            K::WithPerms | K::WitnessExpr | K::TryExpr => {
                // the runtime part is the first expression; the rest is logic
                if let Some(e) = first_expr(n) {
                    let was = std::mem::replace(&mut self.contract_call, n.kind() == K::WithPerms);
                    let t = self.check(e, None);
                    self.contract_call = was;
                    if n.kind() == K::WithPerms
                        && let Some((_, target, types)) =
                            self.calls.last().filter(|c| c.0 == e.index())
                    {
                        let signature = &self.cx.sigs.fns[target.0 as usize];
                        let declaration = self.cx.reader.node(signature.file, signature.node);
                        if crate::items::contract_entries(declaration, K::Needs)
                            .next()
                            .is_some()
                        {
                            let types = types.clone();
                            self.check_contract_arguments(n, *target, &types);
                        }
                    }
                    if n.kind() != K::TryExpr {
                        return t;
                    }
                    self.absorb(t);
                }
                self.unknown()
            }
            K::RangeExpr => self.range_value(n),
            // logical code and closures: not this stage's
            K::ClosureExpr | K::QuantExpr | K::TakeExpr | K::Hole => self.unknown(),
            _ => self.unknown(),
        }
    }

    /// `a..b` as a value: std's `Range { start: a, end: b }`, its ends of
    /// one type (`ops.range`). Other forms are not values yet.
    fn range_value(&mut self, n: Node<'r>) -> Ty {
        let ends = exprs(n);
        let range = self.cx.reader.std().lang_item("range");
        let (Some(range), [start, end], None) = (range, ends.as_slice(), n.child(K::DotDotEq))
        else {
            for e in ends {
                let t = self.check(e, None);
                self.absorb(t);
            }
            return self.unknown();
        };
        // the end has the start's type, which a number nothing has fixed
        // keeps open, for a `for` loop's body to fix (`ops.for.iter`)
        let item = self.check(*start, None);
        let exp = Exp {
            ty: item,
            why: self.why(n.span(), Reason::Said("the ends of a range have one type")),
        };
        self.check(*end, Some(&exp));
        let args = self.tys.mk_list(&[item]);
        self.mk(Kind::Adt(range, args))
    }

    /// `while` (`ops.loop`, `ops.loop.named`).
    fn while_expr(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let parts = exprs(n);
        if let Some(c) = parts.first() {
            let b = self.bool();
            let kw = n.child(K::While).map_or(n.span(), |k| k.span());
            let exp = Exp {
                ty: b,
                why: self.why(kw, Reason::Said("the condition of `while` is a `bool`")),
            };
            self.check(*c, Some(&exp));
            self.condition_links(n, *c, "the end of this `while let`");
        }
        self.loop_body(n, LoopKind::While, exp)
    }

    /// `for` (`ops.for`).
    fn for_expr(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let elem = first_expr(n).and_then(|head| self.for_head(n, head));
        for p in n.children().filter(|c| is_pattern(c.kind())) {
            let ty = elem.unwrap_or_else(|| self.unknown());
            self.pattern(p, ty, Mode::Val);
            self.require_kept(p, ty, true);
            self.require_irrefutable(p, ty, "`for`");
        }
        // `for x # (st) in ..`: the step's proof (`ops.for.place`)
        self.bind_proof_names(n.child(K::PermBinds));
        self.loop_body(n, LoopKind::For, exp)
    }

    /// The body of a loop, and the `else` block of `while` or `for`;
    /// `exp`: what the loop is expected to give. A loop's value is what
    /// its `break`s give, and for `while` and `for` what the `else` block
    /// gives, `()` with none (`ops.loop.gives`).
    fn loop_body(&mut self, n: Node<'r>, kind: LoopKind, exp: Option<&Exp<'r>>) -> Ty {
        let (gives, body, els) = loop_parts(n);
        // the entries name only what is in scope before the loop
        if let Some(g) = gives {
            self.loop_gives(g);
        }
        let expected = exp.is_some();
        self.loops.push(LoopCx {
            kind,
            value: exp.cloned(),
            breaks: false,
            gives,
        });
        if let Some(b) = body {
            let unit = self.unit();
            let exp = Exp {
                ty: unit,
                why: None,
            };
            self.block(b, Some(&exp), false);
        }
        let l = self.loops.pop().expect("pushed above");
        let broke = l.breaks;
        // the `else` block's tail `v # (p)` passes the loop's entries
        if let Some(t) = els.and_then(exit_tail) {
            self.exit_tails.push((t.index(), gives));
        }
        match (kind, l.value) {
            (LoopKind::Loop, Some(v)) if broke => v.ty,
            // a `loop` no `break` leaves does not end
            (LoopKind::Loop, _) if !broke => self.never(),
            (LoopKind::Loop, _) => self.unit(),
            // the exit where the condition is false gives what the `else`
            // block gives, or `()`
            (_, value) => match (els, value) {
                (Some(e), Some(v)) => {
                    let t = self.check(e, Some(&v));
                    self.join(v.ty, t)
                }
                (Some(e), None) => self.check(e, None),
                (None, Some(v)) => {
                    let unit = self.unit();
                    self.expect(n, unit, Some(&v));
                    // what was expected is reported here, once; a value
                    // only a `break` gave is not the loop's
                    if expected { v.ty } else { unit }
                }
                (None, None) => self.unit(),
            },
        }
    }

    /// A loop's `gives` block: each proof's proposition, over what is in
    /// scope before the loop (`ops.loop.gives`).
    fn loop_gives(&mut self, g: Node<'r>) {
        for entry in g.children().filter(|c| c.kind() == K::ContractItem) {
            if let Some(ty) = entry
                .children()
                .find(|c| crate::items::is_type_node(c.kind()))
            {
                self.propositions(ty);
            }
        }
    }

    /// `v # (p, ..)` or `v # {g: p}` returning `v`: one entry for each of
    /// the function's `gives`, in order or by name (`fn.contract.return`).
    /// A proof entry takes a proof, whose proposition is the kernel's to
    /// check; a permission entry takes the value passed.
    fn return_entries(&mut self, w: Node<'r>) {
        let f = self.sig;
        let declaration = self.cx.reader.node(f.file, f.node);
        let declaration_text = self.cx.reader.text(f.file);
        let entries: Vec<Node<'r>> =
            crate::items::contract_entries(declaration, K::Gives).collect();
        let arguments: Vec<Option<Node<'r>>> = if let Some(list) = w.child(K::Args) {
            let arguments = exprs(list);
            if arguments.len() != entries.len() {
                let count = |n: usize| format!("{n} {}", if n == 1 { "entry" } else { "entries" });
                self.report(
                    Diagnostic::new(
                        codes::WRONG_COUNT,
                        format!(
                            "`{}` gives {}, and this result passes {}",
                            f.name,
                            count(entries.len()),
                            arguments.len()
                        ),
                        list.span(),
                        format!("expected {}", count(entries.len())),
                    )
                    .help("pass every entry of `gives` in declaration order"),
                );
            }
            arguments.into_iter().map(Some).collect()
        } else if let Some(list) = w.child(K::NamedPerms) {
            let labels: Vec<Option<&str>> = entries
                .iter()
                .map(|e| e.child(K::Ident).map(|l| l.text(declaration_text)))
                .collect();
            match self.entry_labels(list, &labels, "function") {
                Some(slots) => slots.into_iter().map(|s| s.and_then(first_expr)).collect(),
                None => return,
            }
        } else {
            Vec::new()
        };
        for (i, arg) in arguments.into_iter().enumerate() {
            let Some(arg) = arg else { continue };
            let proof = entries
                .get(i)
                .is_some_and(|e| e.child(K::ProofType).is_some());
            if !proof {
                let t = self.check(arg, None);
                self.absorb(t);
                continue;
            }
            let ty = self.mk(Kind::Proof);
            let exp = Exp {
                ty,
                why: self.why(
                    entries[i].span(),
                    Reason::Said("the function gives a proof"),
                ),
            };
            self.logical(|s| s.check(arg, Some(&exp)));
        }
    }

    /// `break # (p, ..)` or `break # {h: p}`, and the tail `v # (p)` of a
    /// loop's `else` block: the entries of the loop's `gives`, each a proof
    /// (`ops.loop.gives`). `exit` names what passes them.
    fn exit_entries(&mut self, w: Node<'r>, gives: Option<Node<'r>>, exit: &str) {
        let Some(gives) = gives else {
            self.report(
                Diagnostic::new(
                    codes::WRONG_COUNT,
                    format!("this loop has no `gives`, so this {exit} passes it nothing"),
                    w.span(),
                    "entries passed here",
                )
                .help("state what the loop gives: `while c gives(h: @P) { .. }`"),
            );
            return;
        };
        let expected = gives
            .children()
            .filter(|c| c.kind() == K::ContractItem)
            .count();
        let arguments = match w.child(K::Args) {
            Some(list) => {
                let arguments = exprs(list);
                if arguments.len() != expected {
                    let entries =
                        |n: usize| format!("{n} {}", if n == 1 { "entry" } else { "entries" });
                    self.report(Diagnostic::new(
                        codes::WRONG_COUNT,
                        format!(
                            "this loop gives {}, and this {exit} passes {}",
                            entries(expected),
                            arguments.len()
                        ),
                        list.span(),
                        format!("expected {}", entries(expected)),
                    ));
                }
                arguments
            }
            None => match w.child(K::NamedPerms) {
                Some(list) => self
                    .loop_labels(list, gives)
                    .into_iter()
                    .flatten()
                    .flatten()
                    .filter_map(first_expr)
                    .collect(),
                None => vec![],
            },
        };
        // which proposition each proves is the kernel's to check
        for a in arguments {
            let proof = self.mk(Kind::Proof);
            let exp = Exp {
                ty: proof,
                why: self.why(gives.span(), Reason::Said("the loop gives proofs")),
            };
            self.logical(|s| s.check(a, Some(&exp)));
        }
    }

    /// The entries of `# {h: p, ..}` given or bound by the names of a
    /// loop's `gives`, in the order of the `gives`; `None` when a name is
    /// wrong, which is reported.
    fn loop_labels(&mut self, list: Node<'r>, gives: Node<'r>) -> Option<Vec<Option<Node<'r>>>> {
        let labels: Vec<Option<&str>> = gives
            .children()
            .filter(|c| c.kind() == K::ContractItem)
            .map(|e| e.child(K::Ident).map(|l| l.text(self.text)))
            .collect();
        self.entry_labels(list, &labels, "loop")
    }

    /// The entries of `# {h: p, ..}` in the order of `labels`, the names of
    /// the `gives` of `owner` (a loop or a function); `None` when a name is
    /// wrong, which is reported.
    fn entry_labels(
        &mut self,
        list: Node<'r>,
        labels: &[Option<&str>],
        owner: &str,
    ) -> Option<Vec<Option<Node<'r>>>> {
        use crate::items::ContractLabelError as E;
        match crate::items::contract_labels(list, self.text, labels) {
            Ok(slots) => Some(slots),
            Err(err) => {
                let d = match err {
                    E::Missing(entry) => Diagnostic::new(
                        codes::WRONG_COUNT,
                        "an entry passed by name needs its name",
                        entry.span(),
                        "no name here",
                    )
                    .help(format!(
                        "write the name the {owner}'s `gives` gives it: `h: p`"
                    )),
                    E::Unknown(label) => {
                        let names: Vec<String> =
                            labels.iter().flatten().map(|l| format!("`{l}`")).collect();
                        Diagnostic::new(
                            codes::WRONG_COUNT,
                            format!(
                                "this {owner} gives no entry named `{}`",
                                label.text(self.text)
                            ),
                            label.span(),
                            format!("not a name in the {owner}'s `gives`"),
                        )
                        .help(if names.is_empty() {
                            "name the entry in the `gives` block: `gives(h: @P)`".to_owned()
                        } else {
                            format!("the {owner}'s `gives` names {}", names.join(", "))
                        })
                    }
                    E::Repeated(label) => Diagnostic::new(
                        codes::WRONG_COUNT,
                        format!("the entry `{}` is named twice", label.text(self.text)),
                        label.span(),
                        "named again here",
                    ),
                };
                self.report(d);
                None
            }
        }
    }

    /// The names `# (..)` binds after a `for` pattern or in a `let` link:
    /// each a proof.
    fn bind_proof_names(&mut self, binds: Option<Node<'r>>) {
        let Some(b) = binds else { return };
        let named: Vec<Node<'r>> = b
            .child(K::NamedPerms)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|e| e.kind() == K::PermEntry)
            .filter_map(|e| e.children().filter(|t| t.kind() == K::Ident).nth(1))
            .collect();
        for name in b.children().filter(|t| t.kind() == K::Ident).chain(named) {
            let proof = self.mk(Kind::Proof);
            self.bind(name, proof, false, Mode::Val);
        }
    }

    /// A literal expression.
    fn lit(&mut self, n: Node<'r>) -> Ty {
        match n.children().next() {
            Some(tok) => self.lit_token(tok),
            None => self.unknown(),
        }
    }

    /// The token of a literal, in an expression or a pattern.
    fn lit_token(&mut self, tok: Node<'r>) -> Ty {
        match tok.kind() {
            K::True | K::False => self.bool(),
            K::Char if tok.text(self.text).starts_with('b') => self.mk(Kind::Int(IntTy::U8)),
            K::Char => self.mk(Kind::Char),
            K::Str => {
                let text = tok.text(self.text);
                if text.starts_with("b\"") {
                    let u8_ty = self.mk(Kind::Int(IntTy::U8));
                    self.mk(Kind::Slice(u8_ty))
                } else if text.starts_with('"') || text.starts_with("r\"") {
                    self.mk(Kind::Str)
                } else {
                    // a C string, `c".."`: the library's type
                    self.unknown()
                }
            }
            K::Int => self.int_lit(tok, None),
            K::Float => match int_value_float_suffix(tok.text(self.text)) {
                Some(w) => self.mk(Kind::Float(w)),
                None => self.fresh(VarKind::Float),
            },
            _ => self.unknown(),
        }
    }

    /// An integer literal, with the operator and whole-literal spans when negated.
    fn int_lit(&mut self, tok: Node<'r>, negated: Option<(Span, Span)>) -> Ty {
        let text = tok.text(self.text);
        // a character byte, `b'x'`, is a `u8`
        if text.starts_with("b'") {
            return self.mk(Kind::Int(IntTy::U8));
        }
        let parsed = integer_literal(text);
        let ty = match parsed.and_then(|(_, s)| s) {
            Some(Suffix::Int(t)) => self.mk(Kind::Int(t)),
            Some(Suffix::Float(w)) => self.mk(Kind::Float(w)),
            None => {
                let var = self.fresh(VarKind::Int);
                if self.logic {
                    self.logic_literals.push((var, negated.is_some()));
                    if let Kind::Var(i) = self.tys.kind(var) {
                        self.vars[i as usize].numeral = true;
                    }
                }
                var
            }
        };
        if let Some((minus, _)) = negated {
            self.negations.push((minus, ty));
        }
        self.literals.push((
            negated.map_or(tok.span(), |(_, literal)| literal),
            ty,
            parsed.and_then(|(value, _)| value),
            negated.is_some(),
        ));
        ty
    }

    /// The type of what a path names, used as a value.
    fn path_value(&mut self, n: Node<'r>) -> Ty {
        let expected = self.model_expected.take();
        let Some(last) = last_segment(n) else {
            return self.unknown();
        };
        let name = last.text(self.text);
        match self.cx.reader.def(self.file, last.index()) {
            Some(Def::Local(l)) => match self.locals.get(&l.decl) {
                Some(loc) => loc.ty,
                None => {
                    // a type parameter is not a value; a constant one is a
                    // value this stage does not follow
                    let generic = self.f.generics.iter().find(|g| g.decl == l.decl);
                    if generic.is_some_and(|g| g.kind == GenericKind::Type) {
                        self.not_a_value(
                            last,
                            format!("`{name}` is a type parameter, where a value is needed"),
                        );
                        return self.error_ty();
                    }
                    if generic.is_some_and(|g| g.kind == GenericKind::Length) {
                        return self.mk(Kind::Int(IntTy::Usize));
                    }
                    // a logical parameter is a value of the type it is
                    // declared with, `p: Prop`
                    if let Some(g) = generic.filter(|g| g.kind == GenericKind::Logical)
                        && let Some(bound) = g.bound_nodes.first()
                        && let Some(path) =
                            self.cx.reader.node(self.file, *bound).child(K::PathType)
                    {
                        return self.lower(path);
                    }
                    self.unknown()
                }
            },
            Some(Def::Item(id)) => {
                let item = self.cx.reader.resolved().world.item(id);
                match item.kind {
                    ItemKind::Const | ItemKind::Static => self
                        .cx
                        .sigs
                        .values
                        .get(&id)
                        .copied()
                        .unwrap_or_else(|| self.unknown()),
                    // a function's address (`gen.any.fn-address`): its
                    // type arguments mention no type a destructure introduced
                    ItemKind::Fn => {
                        self.function_address(n);
                        self.unknown()
                    }
                    // a logical item
                    ItemKind::Perm | ItemKind::Prop => self.unknown(),
                    // a tuple struct's constructor as a function
                    // (`types.struct.tuple.constructor`)
                    ItemKind::Struct if self.cx.sigs.adts.get(&id).is_some_and(|a| a.tuple) => {
                        self.tuple_struct_constructor(last, id)
                    }
                    _ => {
                        let noun = item.kind.noun();
                        self.not_a_value(
                            last,
                            format!("`{name}` is a {noun}, where a value is needed"),
                        );
                        self.error_ty()
                    }
                }
            }
            Some(Def::Variant(id, i)) => match self.cx.sigs.adts.get(&id) {
                Some(adt) => {
                    let v = &adt.variants[i as usize];
                    if !v.payload.is_empty() {
                        let msg = format!(
                            "the variant `{}` holds a payload, and is written with it: `{}::{}(..)`",
                            v.name, adt.name, v.name
                        );
                        self.not_a_value(last, msg);
                        return self.error_ty();
                    }
                    if let Some(t) = expected
                        && self.adt_arguments(id, Some(t)).1.is_some()
                    {
                        return t;
                    }
                    let args = self.fresh_args(adt.generics.len());
                    let l = self.tys.mk_list(&args);
                    self.mk(Kind::Adt(id, l))
                }
                None => self.unknown(),
            },
            // the propositions `False` and `True`
            Some(Def::Planned(i))
                if matches!(
                    proverb_resolve::names::PLANNED[i as usize].0,
                    "False" | "True"
                ) =>
            {
                self.mk(Kind::Prop)
            }
            // the layout of an open struct whose module has no
            // implementation is not known (`mod.spec.complete`)
            Some(Def::Builtin(_))
                if matches!(
                    std_name(self.cx.reader.def(self.file, last.index())),
                    Some(("size_of" | "align_of", Standing::Function, _))
                ) =>
            {
                let args: Vec<Node<'r>> = n
                    .children()
                    .filter(|c| c.kind() == K::PathSeg)
                    .last()
                    .and_then(|seg| seg.child(K::GenericArgs))
                    .into_iter()
                    .flat_map(|g| g.children())
                    .filter(|c| is_type_node(c.kind()))
                    .collect();
                for arg in args {
                    let ty = self.lower(arg);
                    let world = &self.cx.reader.unrecorded().world;
                    if let Some(id) =
                        crate::specs::hidden_inline(world, &self.cx.sigs.adts, &mut self.tys, ty)
                    {
                        let d = crate::specs::incomplete_use(
                            world,
                            id,
                            &format!("the layout of `{}`", arg.text(self.text)),
                            arg.span(),
                        );
                        self.report(d);
                    }
                }
                self.unknown()
            }
            Some(Def::Builtin(_)) | Some(Def::Planned(_))
                if !matches!(
                    std_name(self.cx.reader.def(self.file, last.index())),
                    Some((_, Standing::Type, _))
                ) =>
            {
                self.unknown()
            }
            Some(Def::Builtin(_)) | Some(Def::Planned(_)) | Some(Def::SelfType) => {
                self.not_a_value(last, format!("`{name}` is a type, where a value is needed"));
                self.error_ty()
            }
            Some(Def::Member) => {
                // `Type::name`: an associated function or constant
                self.unknown()
            }
            Some(Def::Unresolved) | Some(Def::Module(_)) => self.error_ty(),
            None => self.unknown(),
        }
    }

    fn not_a_value(&mut self, at: Node<'r>, message: String) {
        self.report(Diagnostic::new(
            codes::NOT_A_VALUE,
            message,
            at.span(),
            "not a value",
        ));
    }

    fn fresh_args(&mut self, n: usize) -> Vec<Ty> {
        (0..n).map(|_| self.fresh(VarKind::Any)).collect()
    }

    /// The runtime shape can determine an opaque index in the same
    /// unification pass that determines its ordinary type arguments.
    fn instantiate(&mut self, f: &FnSig) -> Vec<Ty> {
        f.generics
            .iter()
            .map(|g| {
                if matches!(g.kind, GenericKind::Type | GenericKind::Length)
                    || g.opaque_index.is_some()
                {
                    let v = self.fresh(VarKind::Any);
                    self.vars.last_mut().unwrap().model = f.logic;
                    v
                } else {
                    self.unknown()
                }
            })
            .collect()
    }

    fn call_types(&mut self, n: Node<'r>, f: &FnSig) -> Vec<Ty> {
        let written = call_generics(n);
        self.generic_arguments(n, f, written)
    }

    /// The generic arguments of a use of `f` at `n`: those `written`, and
    /// fresh ones, or defaults, for the rest.
    fn generic_arguments(&mut self, n: Node<'r>, f: &FnSig, written: Option<Node<'r>>) -> Vec<Ty> {
        let mut arguments = self.instantiate(f);
        let Some(written) = written else {
            self.call_defaults(n, f, &mut arguments, 0);
            return arguments;
        };
        let declaration = self.cx.reader.node(f.file, f.node);
        let own = own_generics(declaration);
        let offset = f.generics.len() - own;
        let given: Vec<_> = written.children().filter(|g| !g.is_token()).collect();
        // the parameters a call leaves out take their defaults
        // (`gen.param.default.call`)
        let missing_default = f.generics[offset + given.len().min(own)..]
            .iter()
            .any(|p| p.default.is_none());
        let written_count = given.len().min(own);
        if given.len() > own || (given.len() < own && missing_default) {
            let d=Diagnostic::new(codes::WRONG_COUNT,
                format!("`{}` takes {own} generic argument{}, and {} {} given",f.name,if own==1{""}else{"s"},given.len(),if given.len()==1{"is"}else{"are"}),
                written.span(),format!("{} given",given.len()))
                .help("give one generic argument for each parameter declared by this function, or omit the list to infer them");
            let d = self.point(d, f.file, f.name_span, "declared here".into());
            self.report(d);
        }
        for (i, given) in given.into_iter().take(own).enumerate() {
            if let Some(expected) = f.generics[offset + i].opaque_index {
                if !f.record_needs.is_empty()
                    && self.cx.reader.std().is_std_item(expected, "mem", "Frac")
                    && matches!(given.kind(), K::Lit | K::Block)
                {
                    let empty = self.tys.mk_list(&[]);
                    let ty = self.mk(Kind::Adt(expected, empty));
                    self.logical(|s| s.check(given, Some(&Exp { ty, why: None })));
                    // Keep this occurrence distinct during inference. Core
                    // receives the checked term, never the syntax identity.
                    arguments[offset + i] = self.mk(Kind::LocalIndex(given.index(), expected));
                    continue;
                }
                let binding = index_binding(&self.cx.reader, self.file, given);
                // Preserve the local value's declaration for type inference.
                // Elaboration must supply the checked value at the call.
                arguments[offset + i] = if let Some(decl) = binding
                    && self.locals.get(&decl).is_some_and(|local| {
                        !local.mutable
                            && !local.deferred
                            && matches!(self.kind(local.ty), Kind::Adt(item, _) if item == expected)
                    }) {
                    self.mk(Kind::LocalIndex(decl, expected))
                } else {
                    self.type_lowerer()
                        .index_argument_with_binding(given, expected, binding)
                };
            } else if f.generics[offset + i].kind == GenericKind::Logical
                && !f.record_needs.is_empty()
                && let Some(&Some(ty)) = f.logical_tys.get(offset + i)
            {
                // A written share belongs to the call, before any implicit
                // search for the permission (`fn.contract.determined`).
                let exp = Exp {
                    ty: self.tys.subst(ty, &arguments),
                    why: None,
                };
                self.logical(|s| s.check(given, Some(&exp)));
            } else if f.generics[offset + i].kind == GenericKind::Length {
                arguments[offset + i] = self.type_lowerer().length_argument(given);
            } else if f.generics[offset + i].kind == GenericKind::Type {
                arguments[offset + i] = if is_type_node(given.kind()) {
                    self.lower(given)
                } else {
                    self.report(
                        Diagnostic::new(
                            codes::NOT_A_VALUE,
                            format!(
                                "`{}` is a type parameter, but this argument is a value",
                                f.generics[offset + i].name
                            ),
                            given.span(),
                            "expected a type",
                        )
                        .help("write a type, such as `u32`, in this position"),
                    );
                    self.error_ty()
                };
            }
        }
        self.call_defaults(n, f, &mut arguments, written_count);
        arguments
    }

    /// The explicit parameters of a call that no written argument fixes
    /// (`fn.contract.determined`, `gen.param.default.call`). One that a
    /// `needs` or `gives` entry mentions takes its default now; the others
    /// take theirs if the body's inference leaves them unfixed.
    fn call_defaults(&mut self, n: Node<'r>, f: &FnSig, arguments: &mut [Ty], written: usize) {
        let declaration = self.cx.reader.node(f.file, f.node);
        let own = own_generics(declaration);
        for i in f.generics.len() - own + written..f.generics.len() {
            let p = &f.generics[i];
            if p.kind != GenericKind::Type || p.opaque_index.is_some() || self.determined(f, i) {
                continue;
            }
            let default = (self.cx.sigs.defaults.get(&(f.file, p.decl)))
                .map(|&ty| self.tys.subst(ty, arguments));
            if p.in_contract
                && let Some(default) = default
            {
                arguments[i] = default;
                let note = format!(
                    "`{}` is `{}` of `{}`, from the default",
                    self.show_zonked(default),
                    p.name,
                    f.name
                );
                self.default_notes.insert(n.index(), note);
                continue;
            }
            self.call_defaults.push(CallDefault {
                var: arguments[i],
                default,
                param: p.name.clone(),
                function: f.name.clone(),
                at: n.span(),
            });
        }
    }

    /// Whether a parameter occurs in an ordinary parameter's type, outside
    /// any associated type (`fn.contract.determined`).
    fn determined(&self, f: &FnSig, i: usize) -> bool {
        fn occurs(tys: &Types<'_>, t: Ty, i: u32) -> bool {
            match tys.kind(t) {
                Kind::Param(j) => j == i,
                Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => {
                    tys.list(l).iter().any(|&t| occurs(tys, t, i))
                }
                Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) => occurs(tys, e, i),
                Kind::Arrow(a, b) => occurs(tys, a, i) || occurs(tys, b, i),
                Kind::FnPtr(l, r, _) => {
                    tys.list(l).iter().any(|&t| occurs(tys, t, i)) || occurs(tys, r, i)
                }
                _ => false,
            }
        }
        f.params.iter().any(|p| occurs(&self.tys, p.ty, i as u32))
            || f.written_receiver
                .is_some_and(|t| occurs(&self.tys, t, i as u32))
    }

    // ---- calls -----------------------------------------------------------

    fn args_of(n: Node<'r>) -> Vec<Node<'r>> {
        n.child(K::Args).map(exprs).unwrap_or_default()
    }

    /// T::uninit() and T::full(p) use the same representation.
    /// A known one-slot equality exposes the ordinary union.
    fn companion_type(&mut self, receiver: Ty) -> Option<Ty> {
        let owner = self.cx.reader.std().lang_item("partible")?;
        let abstract_ty = matches!(self.kind(receiver), Kind::Param(_));
        if abstract_ty
            && !self
                .available_method_bounds(receiver)
                .iter()
                .any(|b| b.interface == owner && b.arguments.is_empty())
        {
            return None;
        }
        let [assoc] = self.cx.sigs.traits.get(&owner)?.associated.as_slice() else {
            return None;
        };
        if assoc.name != "Partial" {
            return None;
        }
        let member = assoc.token;
        let args = self.tys.mk_list(&[receiver]);
        let projection = self.mk(Kind::Associated(owner, member, args));
        let ty = self.projections_resolved(projection);
        match self.kind(ty) {
            Kind::Adt(slot, params)
                if self.cx.reader.std().is_lang(slot, "slot")
                    && self.tys.list(params) == [receiver] =>
            {
                Some(ty)
            }
            _ if abstract_ty && ty == projection => Some(ty),
            _ => None,
        }
    }

    fn call(&mut self, n: Node<'r>) -> Ty {
        let expected = self.model_expected.take();
        let any_expected = self.any_expected.take();
        let Some(callee) = n.children().find(|c| is_expr(c.kind())) else {
            return self.unknown();
        };
        let args = Self::args_of(n);
        if callee.kind() == K::QualifiedExpr {
            return self.qualified_call(n, callee, &args);
        }
        if callee.kind() != K::PathExpr {
            return self.call_value(callee, callee, &args);
        }
        let names = segments(callee);
        let Some(last) = names.last().copied() else {
            return self.unchecked_args(&args);
        };
        let def = self.cx.reader.def(self.file, last.index());
        if let Some(any) = self.constructed(callee, def, any_expected) {
            return self.construct_any(n, callee, any, &args);
        }
        let name = last.text(self.text).to_string();
        match def {
            Some(Def::Local(l)) if self.cx.sigs.local_fns.contains_key(&(self.file, l.decl)) => {
                let fid = self.cx.sigs.local_fns[&(self.file, l.decl)];
                self.call_fn(n, fid, last, &args, None)
            }
            Some(Def::Item(id)) => {
                let item = self.cx.reader.item(id);
                match (item.kind, self.cx.sigs.fn_of_item.get(&id)) {
                    (ItemKind::Fn, Some(&fid)) => {
                        if let Some(written) = last_args(callee)
                            && let Some(result) =
                                self.partial_call(n, id, fid, last, &args, written)
                        {
                            return result;
                        }
                        self.call_fn(n, fid, last, &args, None)
                    }
                    (ItemKind::Fn, None) => self.unchecked_args(&args),
                    (ItemKind::Struct, _)
                        if self.cx.sigs.adts.get(&id).is_some_and(|a| a.tuple) =>
                    {
                        self.tuple_struct_literal(n, id, &args, expected)
                    }
                    (ItemKind::Struct | ItemKind::Enum | ItemKind::Union, _) => {
                        let noun = item.kind.noun();
                        self.not_a_value(
                            last,
                            format!("`{name}` is a {noun}, and is not called: a struct is built with `{name} {{ .. }}`"),
                        );
                        self.unchecked_args(&args);
                        self.error_ty()
                    }
                    _ => self.call_value(callee, last, &args),
                }
            }
            Some(Def::Variant(id, i)) => {
                let Some(adt) = self.cx.sigs.adts.get(&id) else {
                    return self.unchecked_args(&args);
                };
                let (targs, model) = self.adt_arguments(id, expected);
                let mut payload: Vec<Ty> = adt.variants[i as usize]
                    .payload
                    .iter()
                    .map(|t| self.tys.subst(*t, &targs))
                    .collect();
                if let Some(view) = model {
                    payload = payload
                        .into_iter()
                        .map(|t| self.part_model(view, t))
                        .collect();
                }
                let what = format!(
                    "the variant `{}::{}`",
                    adt.name, adt.variants[i as usize].name
                );
                let decl = Some((adt.file, adt.variants[i as usize].span));
                self.payload_args(n, &args, &payload, &what, decl);
                if model.is_some()
                    && let Some(t) = expected
                {
                    return t;
                }
                let l = self.tys.mk_list(&targs);
                self.mk(Kind::Adt(id, l))
            }
            Some(Def::Member) => {
                if let [.., qualifier, _] = names.as_slice()
                    && let Some(Def::Item(interface)) =
                        self.cx.reader.def(self.file, qualifier.index())
                    && self.cx.sigs.traits.contains_key(&interface)
                    && let Some(segment) = callee
                        .children()
                        .filter(|n| n.kind() == K::PathSeg)
                        .nth(names.len() - 2)
                {
                    return self.short_trait_call(n, segment, last, interface, &args);
                }

                // `Type::f(..)`: an associated function of a type of the program
                let base = names
                    .iter()
                    .rev()
                    .skip(1)
                    .find_map(|t| match self.cx.reader.def(self.file, t.index()) {
                        Some(Def::Member) => None,
                        d => Some(d),
                    })
                    .flatten();
                // This constructor takes no method arguments. Only a named
                // concrete data type can have receiver arguments.
                let uninit = name == "uninit"
                    && args.is_empty()
                    && callee
                        .children()
                        .filter(|s| s.kind() == K::PathSeg)
                        .enumerate()
                        .all(|(i, s)| {
                            s.child(K::ValueArgs).is_none()
                                && (s.child(K::GenericArgs).is_none()
                                    || (i + 2 == names.len() && matches!(base, Some(Def::Item(_)))))
                        });
                let abstract_receiver = if names.len() == 2 {
                    match base {
                        Some(Def::Local(local)) => self
                            .f
                            .generics
                            .iter()
                            .position(|g| g.decl == local.decl)
                            .map(|i| self.mk(Kind::Param(i as u32))),
                        Some(Def::SelfType) => self.f.self_ty.filter(|t| {
                            matches!(self.kind(*t), Kind::Param(_) | Kind::Associated(..))
                        }),
                        _ => None,
                    }
                } else {
                    None
                };
                if let Some(receiver) = abstract_receiver {
                    let shown = self.show(receiver);
                    if let Some(segment) = callee.children().find(|n| n.kind() == K::PathSeg)
                        && (segment.child(K::GenericArgs).is_some()
                            || segment.child(K::ValueArgs).is_some())
                    {
                        self.report(Diagnostic::new(codes::WRONG_COUNT,
                            format!("`{}` is an existing type and takes no arguments here", shown),
                            segment.span(), "arguments on an abstract receiver")
                            .help("remove the receiver arguments; member type arguments follow the member name"));
                        self.unchecked_args(&args);
                        return self.error_ty();
                    }
                    let candidates = self.bound_methods(receiver, &name);
                    if candidates.is_empty()
                        && self.logic
                        && name == "full"
                        && last_args(callee).is_none()
                        && let [arg] = args.as_slice()
                        && let Some(ty) = self.companion_type(receiver)
                    {
                        // This evidence is about the exact companion. A
                        // logical coercion to a common model cannot move
                        // fullness between different parameters.
                        let actual = self.check(*arg, None);
                        if self.zonk(actual) != self.zonk(ty)
                            && !matches!(self.kind(actual), Kind::Error)
                        {
                            self.mismatch(*arg, &Exp { ty, why: None }, actual);
                            return self.error_ty();
                        }
                        self.partial_conversions.insert(n.index(), PartialOp::Full);
                        return self.mk(Kind::Prop);
                    }
                    if candidates.is_empty()
                        && uninit
                        && let Some(partial) = self.companion_type(receiver)
                    {
                        self.partial_conversions.insert(n.index(), PartialOp::Empty);
                        return partial;
                    }
                    if let [(fid, bound)] = candidates.as_slice() {
                        let f = &self.cx.sigs.fns[fid.0 as usize];
                        if !self.visible(f.vis, f.visibility_file) {
                            self.report(
                                Diagnostic::new(
                                    codes::MEMBER_NOT_VISIBLE,
                                    format!("the trait declaring `{name}` is not visible here"),
                                    last.span(),
                                    "used outside its visibility",
                                )
                                .help("make the trait visible to this caller"),
                            );
                        }
                        let application = std::iter::once(bound.receiver)
                            .chain(bound.arguments.iter().copied())
                            .collect::<Vec<_>>();
                        return self.call_signature(n, *fid, last, &args, None, Some(&application));
                    }
                    let missing = candidates.is_empty();
                    self.report(
                        Diagnostic::new(
                            if missing {
                                codes::NO_MEMBER
                            } else {
                                codes::METHOD_CLASH
                            },
                            if missing {
                                format!(
                                    "no declared bound of `{}` supplies the member `{name}`",
                                    shown
                                )
                            } else {
                                format!("more than one declared bound supplies the member `{name}`")
                            },
                            last.span(),
                            if missing {
                                "member is unavailable"
                            } else {
                                "ambiguous member"
                            },
                        )
                        .note("generic bodies use only their declared trait evidence")
                        .help(if missing {
                            "add the trait bound that declares this member"
                        } else {
                            "write a fully qualified call naming the intended trait application"
                        }),
                    );
                    self.unchecked_args(&args);
                    return self.error_ty();
                }
                if names.len() == 2
                    && base == Some(Def::SelfType)
                    && let Some(receiver) = self.f.self_ty
                {
                    if let Some(segment) = callee.children().find(|n| n.kind() == K::PathSeg)
                        && (segment.child(K::GenericArgs).is_some()
                            || segment.child(K::ValueArgs).is_some())
                    {
                        self.report(Diagnostic::new(codes::WRONG_COUNT,
                            "`Self` is an existing type and takes no arguments here", segment.span(),
                            "arguments on a receiver type")
                            .help("remove the receiver arguments; member type arguments follow the member name"));
                        self.unchecked_args(&args);
                        return self.error_ty();
                    }
                    let selected = match self.kind(receiver) {
                        Kind::Adt(id, _) => self.find_method(id, &name, last, true, Some(receiver)),
                        kind @ (Kind::Int(_)
                        | Kind::Bool
                        | Kind::Char
                        | Kind::Float(_)
                        | Kind::Tuple(_)) => {
                            let shown = self.show(receiver);
                            self.find_primitive_method(kind, &shown, &name, last)
                        }
                        _ => Method::Unknown,
                    };
                    return match selected {
                        Method::Fn(fid, owner) => {
                            self.call_selected_on(n, fid, owner, last, &args, None, Some(receiver))
                        }
                        Method::Member(fid) => {
                            self.call_member_of(n, last, fid, &args, receiver, None)
                        }
                        Method::Unknown => self.unchecked_args(&args),
                        Method::Missing => {
                            self.unchecked_args(&args);
                            self.error_ty()
                        }
                    };
                }
                if uninit && let Some((prim, _, _)) = std_name(base) {
                    let kind = match prim {
                        "bool" => Some(Kind::Bool),
                        "char" => Some(Kind::Char),
                        "f32" => Some(Kind::Float(32)),
                        "f64" => Some(Kind::Float(64)),
                        _ => IntTy::from_name(prim).map(Kind::Int),
                    };
                    if let Some(kind) = kind
                        && !self
                            .cx
                            .sigs
                            .primitive_methods
                            .get(&kind)
                            .is_some_and(|m| m.contains_key(name.as_str()))
                    {
                        let receiver = self.mk(kind);
                        if let Some(partial) = self.companion_type(receiver) {
                            self.partial_conversions.insert(n.index(), PartialOp::Empty);
                            return partial;
                        }
                    }
                }
                if name == "from" && std_name(base).is_some_and(|(name, _, _)| name == "char") {
                    let u32_ty = self.mk(Kind::Int(IntTy::U32));
                    self.payload_args(n, &args, &[u32_ty], "`char::from`", None);
                    return self.mk(Kind::Char);
                }
                if name == "from_bits"
                    && let Some((name, _, _)) = std_name(base)
                    && matches!(name, "f32" | "f64")
                {
                    let (int, width) = if name == "f32" {
                        (IntTy::U32, 32)
                    } else {
                        (IntTy::U64, 64)
                    };
                    let bits_ty = self.mk(Kind::Int(int));
                    self.payload_args(n, &args, &[bits_ty], "`from_bits`", None);
                    return self.mk(Kind::Float(width));
                }
                if let Some(t) = std_name(base).and_then(|(name, _, _)| IntTy::from_name(name)) {
                    let own = self
                        .cx
                        .sigs
                        .primitive_methods
                        .get(&Kind::Int(t))
                        .is_some_and(|m| m.contains_key(name.as_str()));
                    if !own && let Some(fid) = self.model_member(&name) {
                        let receiver = self.mk(Kind::Int(t));
                        return self.call_trait_member(n, last, fid, &args, &[receiver]);
                    }
                    return match self.find_primitive_method(Kind::Int(t), t.name(), &name, last) {
                        Method::Fn(fid, owner) => {
                            self.call_selected(n, fid, owner, last, &args, None)
                        }
                        Method::Member(fid) => {
                            let receiver = self.mk(Kind::Int(t));
                            self.call_member_of(n, last, fid, &args, receiver, None)
                        }
                        Method::Unknown => self.unchecked_args(&args),
                        Method::Missing => {
                            self.unchecked_args(&args);
                            self.error_ty()
                        }
                    };
                }
                // which item a path names is part of the body's content
                if let Some(Def::Item(id)) = base
                    && self.cx.reader.unrecorded().world.is_lang(id, "deed")
                {
                    let qualifier = callee
                        .children()
                        .filter(|n| n.kind() == K::PathSeg)
                        .nth(names.len() - 2)
                        .unwrap();
                    let owner_type = if let Some(written) = qualifier.child(K::GenericArgs) {
                        let types: Vec<_> = written.children().filter(|n| !n.is_token()).collect();
                        let [charter] = types.as_slice() else {
                            self.report(Diagnostic::new(
                                codes::WRONG_COUNT,
                                "`Deed` takes one charter type",
                                written.span(),
                                "write one charter type here",
                            ));
                            self.unchecked_args(&args);
                            return self.error_ty();
                        };
                        let charter = self.lower(*charter);
                        let arguments = self.tys.mk_list(&[charter]);
                        Some(self.mk(Kind::Std(Std::Deed, arguments)))
                    } else {
                        None
                    };
                    let head = Kind::Std(Std::Deed, self.tys.mk_list(&[]));
                    return match self.find_primitive_method(head, "Deed", &name, last) {
                        Method::Fn(fid, owner) => {
                            self.call_selected_on(n, fid, owner, last, &args, None, owner_type)
                        }
                        Method::Member(fid) => {
                            let receiver = match owner_type {
                                Some(t) => t,
                                None => self.mk(head),
                            };
                            self.call_member_of(n, last, fid, &args, receiver, None)
                        }
                        Method::Unknown => self.unchecked_args(&args),
                        Method::Missing => {
                            self.unchecked_args(&args);
                            self.error_ty()
                        }
                    };
                }
                if names.len() >= 2
                    && let Some(Def::Item(id)) = base
                    && self.cx.sigs.adts.contains_key(&id)
                {
                    let owner_type = callee
                        .children()
                        .filter(|n| n.kind() == K::PathSeg)
                        .nth(names.len() - 2)
                        .and_then(|path| path.child(K::GenericArgs))
                        .map(|written| {
                            self.type_lowerer()
                                .applied_data(id, Some(written), written.span())
                        });
                    // Inherent and trait members (including private ones)
                    // take precedence. Derived products supply their own
                    // checked constructor. The fallback can only construct
                    // the standard empty slot, never a value of the ADT.
                    if uninit
                        && !self.cx.sigs.adts[&id].logical
                        && !self
                            .cx
                            .sigs
                            .adt_methods
                            .get(&id)
                            .is_some_and(|m| m.contains_key(name.as_str()))
                    {
                        let receiver = owner_type.unwrap_or_else(|| {
                            let fresh = self.fresh_args(self.cx.sigs.adts[&id].generics.len());
                            let params = self.tys.mk_list(&fresh);
                            self.mk(Kind::Adt(id, params))
                        });
                        if let Some(partial) = self.companion_type(receiver) {
                            self.partial_conversions.insert(n.index(), PartialOp::Empty);
                            return partial;
                        }
                    }
                    match self.find_method(id, &name, last, true, owner_type) {
                        Method::Fn(fid, owner) => {
                            return self
                                .call_selected_on(n, fid, owner, last, &args, None, owner_type);
                        }
                        Method::Member(fid) => {
                            let receiver = match owner_type {
                                Some(t) => t,
                                None => {
                                    let n_args = self.cx.sigs.adts[&id].generics.len();
                                    let fresh = self.fresh_args(n_args);
                                    let l = self.tys.mk_list(&fresh);
                                    self.mk(Kind::Adt(id, l))
                                }
                            };
                            return self.call_member_of(n, last, fid, &args, receiver, None);
                        }
                        Method::Missing => {
                            self.unchecked_args(&args);
                            return self.error_ty();
                        }
                        Method::Unknown => {
                            // a member of `Model`, which every type meets
                            // (`types.logical.model`)
                            if let Some(fid) = self.model_member(&name) {
                                let receiver = match owner_type {
                                    Some(t) => t,
                                    None => {
                                        let n_args = self.cx.sigs.adts[&id].generics.len();
                                        let fresh = self.fresh_args(n_args);
                                        let l = self.tys.mk_list(&fresh);
                                        self.mk(Kind::Adt(id, l))
                                    }
                                };
                                return self.call_trait_member(n, last, fid, &args, &[receiver]);
                            }
                        }
                    }
                }
                self.unchecked_args(&args)
            }
            _ => self.call_value(callee, last, &args),
        }
    }

    fn short_trait_call(
        &mut self,
        n: Node<'r>,
        qualifier: Node<'r>,
        name: Node<'r>,
        interface: ItemId,
        args: &[Node<'r>],
    ) -> Ty {
        let tr = &self.cx.sigs.traits[&interface];
        let Some(fid) = tr
            .methods
            .iter()
            .copied()
            .find(|f| self.cx.sigs.fns[f.0 as usize].name == name.text(self.text))
        else {
            self.report(Diagnostic::new(
                codes::NO_MEMBER,
                format!("the trait has no member `{}`", name.text(self.text)),
                name.span(),
                "not declared by this trait",
            ));
            self.unchecked_args(args);
            return self.error_ty();
        };
        if self.cx.sigs.fns[fid.0 as usize].receiver.is_none() {
            self.report(
                Diagnostic::new(
                    codes::NO_MEMBER,
                    format!(
                        "this trait member `{}` has no receiver argument",
                        name.text(self.text)
                    ),
                    name.span(),
                    "the implementing type must be named",
                )
                .help("Write `<Type as Trait>::member(...)` to select the implementing type."),
            );
            self.unchecked_args(args);
            return self.error_ty();
        }
        let Some(arguments) =
            self.trait_arguments(qualifier, qualifier.child(K::GenericArgs), &tr.generics)
        else {
            self.unchecked_args(args);
            return self.error_ty();
        };
        // The explicit first argument supplies Self through the ordinary
        // argument checker. The member's bound checks the inferred application.
        let actual: Vec<_> = std::iter::once(self.fresh(VarKind::Any))
            .chain(arguments)
            .collect();
        self.call_trait_member(n, name, fid, args, &actual)
    }

    fn qualified_call(&mut self, n: Node<'r>, callee: Node<'r>, args: &[Node<'r>]) -> Ty {
        let types = callee
            .children()
            .filter(|c| is_type_node(c.kind()))
            .collect::<Vec<_>>();
        let [receiver, trait_path] = types.as_slice() else {
            return self.error_ty();
        };
        let Some(name) = callee.child(K::Ident) else {
            return self.error_ty();
        };
        let Some(Def::Item(interface)) =
            last_segment(*trait_path).and_then(|t| self.cx.reader.def(self.file, t.index()))
        else {
            self.unchecked_args(args);
            self.report(Diagnostic::new(
                codes::NO_MEMBER,
                "this qualifier does not name a trait",
                trait_path.span(),
                "expected a trait declaration",
            ));
            return self.error_ty();
        };
        let Some(tr) = self.cx.sigs.traits.get(&interface) else {
            self.unchecked_args(args);
            self.report(Diagnostic::new(
                codes::NO_MEMBER,
                "this qualifier does not name a trait",
                trait_path.span(),
                "expected a trait declaration",
            ));
            return self.error_ty();
        };
        let receiver = self.lower(*receiver);
        let Some(arguments) =
            self.trait_arguments(*trait_path, last_args(*trait_path), &tr.generics)
        else {
            self.unchecked_args(args);
            return self.error_ty();
        };
        let explicit = self.f.bounds.iter().any(|b| {
            b.interface == interface && b.receiver == receiver && b.arguments == arguments
        });
        let actual = std::iter::once(receiver)
            .chain(arguments.iter().copied())
            .collect::<Vec<_>>();
        let list = if tr.generics.iter().all(|p| p.kind == GenericKind::Type) {
            self.tys.mk_list(&actual)
        } else {
            let ordinary = std::iter::once(receiver)
                .chain(
                    tr.generics
                        .iter()
                        .zip(&arguments)
                        .filter_map(|(param, arg)| {
                            (param.kind == GenericKind::Type).then_some(*arg)
                        }),
                )
                .collect::<Vec<_>>();
            self.tys.mk_list(&ordinary)
        };
        let actual_tuple = self.mk(Kind::Tuple(list));
        let mut candidates = 0;
        let mut selected = None;
        for id in self
            .cx
            .sigs
            .impls_of_trait
            .get(&interface)
            .into_iter()
            .flatten()
        {
            let imp = &self.cx.sigs.impls[id.0 as usize];
            let Some(arguments) = &imp.interface_args else {
                continue;
            };
            let head = std::iter::once(imp.self_ty)
                .chain(arguments.iter().copied())
                .collect::<Vec<_>>();
            let list = self.tys.mk_list(&head);
            let head = self.mk(Kind::Tuple(list));
            if crate::coherence::receiver_may_match(self.cx.sigs, &self.tys, head, actual_tuple) {
                candidates += 1;
                selected = Some(*id);
            }
        }
        let member = tr
            .methods
            .iter()
            .find(|f| self.cx.sigs.fns[f.0 as usize].name == name.text(self.text))
            .copied();
        let inherited = !explicit
            && candidates != 1
            && !self.f.bounds.is_empty()
            && crate::queries::inherited_bound(
                &self.cx.reader,
                self.cx.sigs,
                &self.tys,
                &self.f,
                &TraitApplication {
                    interface,
                    receiver,
                    arguments,
                },
            )
            .unwrap_or(false);
        if member.is_none() || (!explicit && !inherited && candidates != 1) {
            self.report(
                Diagnostic::new(
                    if candidates > 1 {
                        codes::METHOD_CLASH
                    } else {
                        codes::NO_MEMBER
                    },
                    format!(
                        "the qualified method `{}` has no unique declared trait evidence",
                        name.text(self.text)
                    ),
                    name.span(),
                    "method is unavailable",
                )
                .help("declare the required trait bound or provide its unique implementation"),
            );
            self.unchecked_args(args);
            return self.error_ty();
        }
        let member = member.unwrap();
        if candidates == 1
            && !explicit
            && !inherited
            && matches!(self.kind(receiver), Kind::Adt(..))
            && let Some(owner) = selected
            && self.concrete_fungible_method(owner, member).is_some()
        {
            return self.call_selected_on(n, member, Some(owner), name, args, None, Some(receiver));
        }
        self.call_trait_member(n, name, member, args, &actual)
    }

    fn concrete_fungible_method(&self, owner: ImplId, declaration: FnId) -> Option<FnId> {
        let sigs = self.cx.sigs;
        let member = &sigs.fns[declaration.0 as usize];
        if member.name != "same" {
            return None;
        }
        let trait_id = member.trait_owner?;
        if !self
            .cx
            .reader
            .resolved()
            .world
            .is_std_item(trait_id, "perm", "Fungible")
        {
            return None;
        }
        sigs.impls[owner.0 as usize]
            .methods
            .iter()
            .copied()
            .find(|id| {
                let provided = &sigs.fns[id.0 as usize];
                provided.name == member.name && provided.permission_step
            })
    }

    fn trait_arguments(
        &mut self,
        qualifier: Node<'r>,
        written: Option<Node<'r>>,
        parameters: &[Generic],
    ) -> Option<Vec<Ty>> {
        let arguments = written
            .into_iter()
            .flat_map(|a| a.children())
            .filter(|a| !a.is_token())
            .enumerate()
            .map(|(i, a)| {
                let parameter = parameters.get(i);
                if parameter.is_some_and(|p| p.kind == GenericKind::Logical) {
                    self.type_lowerer().trait_argument(a, parameter)
                } else if is_type_node(a.kind()) {
                    self.lower(a)
                } else {
                    self.report(Diagnostic::new(
                        codes::NOT_A_VALUE,
                        "a trait type argument must be a type",
                        a.span(),
                        "a value in a type position",
                    ));
                    self.error_ty()
                }
            })
            .collect::<Vec<_>>();
        let expected = parameters.len();
        if arguments.len() == expected {
            return Some(arguments);
        }
        self.report(Diagnostic::new(
            codes::WRONG_COUNT,
            format!(
                "this trait takes {expected} type arguments, and {} are given",
                arguments.len()
            ),
            qualifier.span(),
            "wrong number of trait arguments",
        ));
        None
    }

    fn call_trait_member(
        &mut self,
        n: Node<'r>,
        name: Node<'r>,
        fid: FnId,
        args: &[Node<'r>],
        actual: &[Ty],
    ) -> Ty {
        let f = &self.cx.sigs.fns[fid.0 as usize];
        if !self.visible(f.vis, f.visibility_file) {
            self.report(Diagnostic::new(
                codes::MEMBER_NOT_VISIBLE,
                format!("the trait declaring `{}` is not visible here", f.name),
                name.span(),
                "used outside its visibility",
            ));
        }
        self.call_signature(n, fid, name, args, None, Some(actual))
    }

    /// The member `name` of `Model`, the trait every type meets
    /// (`types.logical.model`): `T::model(s)` reads `T`'s model.
    fn model_member(&self, name: &str) -> Option<FnId> {
        let sigs = self.cx.sigs;
        sigs.traits
            .get(&sigs.model_trait?)?
            .methods
            .iter()
            .copied()
            .find(|f| sigs.fns[f.0 as usize].name == name)
    }

    /// The member of one trait that several same-named methods each
    /// implement, at the trait's different arguments (`impl Truncate<u8>
    /// for u16`, `impl Truncate<i8> for u16`): a call of the name is a
    /// call of that member, whose arguments choose the implementation
    /// (`mod.method.clash`). None where an inherent method or a second
    /// trait is among them.
    fn one_trait_member(&self, many: &[(FnId, Option<ImplId>)], name: &str) -> Option<FnId> {
        let sigs = self.cx.sigs;
        let mut found = None;
        for (f, selected) in many {
            let owner = selected.or(sigs.fns[f.0 as usize].owner)?;
            let Some((Def::Item(t), _)) = &sigs.impls[owner.0 as usize].interface else {
                return None;
            };
            if found.is_some_and(|u| u != *t) {
                return None;
            }
            found = Some(*t);
        }
        sigs.traits
            .get(&found?)?
            .methods
            .iter()
            .copied()
            .find(|f| sigs.fns[f.0 as usize].name == name)
    }

    /// A call of the member of one trait a name stands for, the receiver
    /// type its `Self` (`Method::Member`).
    fn call_member_of(
        &mut self,
        n: Node<'r>,
        at: Node<'r>,
        fid: FnId,
        args: &[Node<'r>],
        receiver: Ty,
        value: Option<Node<'r>>,
    ) -> Ty {
        match value {
            None => self.call_trait_member(n, at, fid, args, &[receiver]),
            Some(recv) => {
                let f = &self.cx.sigs.fns[fid.0 as usize];
                if !self.visible(f.vis, f.visibility_file) {
                    self.report(Diagnostic::new(
                        codes::MEMBER_NOT_VISIBLE,
                        format!("the trait declaring `{}` is not visible here", f.name),
                        at.span(),
                        "used outside its visibility",
                    ));
                }
                self.call_signature(n, fid, at, args, Some((receiver, recv)), Some(&[receiver]))
            }
        }
    }

    fn call_value(&mut self, callee: Node<'r>, at: Node<'r>, args: &[Node<'r>]) -> Ty {
        let t = self.check(callee, None);
        // a proof of a `forall` applied to values: a proof of its body at
        // them, whose proposition the kernel finds (`logic.prop.forall`)
        if self.tys.kind(t) == Kind::Proof {
            // each argument is a term, its type as found: a number nothing
            // fixes is a `Nat` (`types.logical`)
            // `_` is a proof, of a premise (`logic.hole`)
            let was = std::mem::replace(&mut self.logic, true);
            for a in args {
                if a.kind() == K::Hole {
                    let proof = self.mk(Kind::Proof);
                    let exp = Exp {
                        ty: proof,
                        why: None,
                    };
                    self.check(*a, Some(&exp));
                } else {
                    self.check(*a, None);
                }
            }
            self.logic = was;
            return t;
        }
        // a function of the logic applied to terms: each argument at its
        // parameter's type
        if let Kind::Arrow(..) = self.kind(t) {
            let mut f = t;
            for (i, a) in args.iter().enumerate() {
                let Kind::Arrow(p, r) = self.kind(f) else {
                    let shown = self.show(t);
                    let given = args.len();
                    self.report(Diagnostic::new(
                        codes::WRONG_COUNT,
                        format!(
                            "`{}` has type `{shown}` and takes {i} argument{}, and {given} {} given",
                            at.text(self.text),
                            if i == 1 { "" } else { "s" },
                            if given == 1 { "is" } else { "are" }
                        ),
                        a.span(),
                        "one argument too many",
                    ));
                    self.unchecked_args(&args[i..]);
                    return self.error_ty();
                };
                let exp = Exp {
                    ty: p,
                    why: self.why(a.span(), Reason::Said("the function's parameter type")),
                };
                self.logical(|s| s.check(*a, Some(&exp)));
                f = r;
            }
            return f;
        }
        if let Kind::FnPtr(params, ret, ext) = self.kind(self.shallow(t)) {
            return self.call_pointer(callee, at, args, (params, ret, ext));
        }
        if matches!(
            self.tys.kind(t),
            Kind::Int(_)
                | Kind::Float(_)
                | Kind::Bool
                | Kind::Char
                | Kind::Str
                | Kind::Tuple(_)
                | Kind::Array(..)
                | Kind::Adt(..)
                | Kind::Std(..)
        ) {
            let shown = self.show(t);
            let spelling = at.text(self.text);
            self.not_a_value(
                at,
                format!("`{spelling}` has type `{shown}`, which is not callable"),
            );
            self.unchecked_args(args);
            self.error_ty()
        } else {
            self.absorb(t);
            self.unchecked_args(args)
        }
    }

    /// Arguments of a call this stage cannot check: each is checked on its
    /// own, and its type joins nothing.
    fn unchecked_args(&mut self, args: &[Node<'r>]) -> Ty {
        for a in args {
            let inner = if a.kind() == K::RefExpr {
                exprs(*a).first().copied()
            } else {
                Some(*a)
            };
            if let Some(e) = inner {
                let outer = self.logical_arg.replace(e.index());
                let t = self.check(e, None);
                self.logical_arg = outer;
                self.absorb(t);
            }
        }
        self.unknown()
    }

    /// The values given to a variant, against its payload. `decl`: where
    /// the variant is declared, if the program declares it.
    fn payload_args(
        &mut self,
        n: Node<'r>,
        args: &[Node<'r>],
        payload: &[Ty],
        what: &str,
        decl: Option<(FileId, Span)>,
    ) {
        let at = n.child(K::Args).map_or(n.span(), |a| a.span());
        if args.len() != payload.len() {
            let mut d = if payload.is_empty() {
                Diagnostic::new(
                    codes::WRONG_COUNT,
                    format!("{what} holds no value, and is written without `(..)`"),
                    at,
                    "values given to it",
                )
                .fix("remove the parentheses", at, "")
            } else {
                Diagnostic::new(
                    codes::WRONG_COUNT,
                    format!(
                        "{what} holds {} value{}, and {} {} given",
                        payload.len(),
                        if payload.len() == 1 { "" } else { "s" },
                        args.len(),
                        if args.len() == 1 { "is" } else { "are" }
                    ),
                    at,
                    format!("{} given", args.len()),
                )
            };
            if let Some((file, span)) = decl {
                d = self.point(d, file, span, "declared here".to_string());
            }
            self.report(d);
        }
        for (a, t) in args.iter().zip(payload) {
            let exp = Exp { ty: *t, why: None };
            self.check(*a, Some(&exp));
        }
        // what has nowhere to go is checked on its own
        self.unchecked_args(args.get(payload.len()..).unwrap_or_default());
    }

    fn designated_partial(&self, partial: Ty, whole: Ty) -> Option<(ItemId, ItemId)> {
        let (Kind::Adt(x, xs), Kind::Adt(y, ys)) = (self.kind(partial), self.kind(whole)) else {
            return None;
        };
        let sigs = self.cx.sigs;
        let reader = self.cx.reader;
        if self.tys.list(xs) != self.tys.list(ys) || !crate::items::partible_product(&reader, y) {
            return None;
        }
        sigs.impls_of.get(&y)?.iter().any(|i| {
            let imp = &sigs.impls[i.0 as usize];
            matches!(imp.interface, Some((Def::Item(tr), _)) if reader.std().is_lang(tr, "partible"))
                && imp.associated.iter().any(|a| a.name == "Partial" && a.value.is_some_and(|ty|
                    matches!(sigs.interner.global_kind(ty), Kind::Adt(item, _) if item == x)))
        }).then_some((x, y))
    }

    /// A view must be legal for the whole nested pair in the caller's
    /// scope, including private fields of zero size.
    fn view_pair(&mut self, a: Ty, b: Ty, fuel: usize) -> bool {
        let Some(fuel) = fuel.checked_sub(1) else {
            return false;
        };
        let sigs = self.cx.sigs;
        match (self.kind(a), self.kind(b)) {
            (Kind::Adt(id, args), _) if self.cx.reader.std().is_lang(id, "slot") => {
                self.tys.list(args) == [b]
            }
            (Kind::Slice(x), Kind::Slice(y)) => self.view_pair(x, y, fuel),
            (Kind::Array(x, Some(n)), Kind::Array(y, Some(m))) => {
                n == m && self.view_pair(x, y, fuel)
            }
            (Kind::Tuple(xs), Kind::Tuple(ys)) => {
                let xs = self.tys.list(xs).to_vec();
                let ys = self.tys.list(ys).to_vec();
                xs.len() == ys.len()
                    && xs
                        .into_iter()
                        .zip(ys)
                        .all(|(x, y)| self.view_pair(x, y, fuel))
            }
            (Kind::Adt(_, args), Kind::Adt(..)) => {
                let Some((x, y)) = self.designated_partial(a, b) else {
                    return false;
                };
                let (l, r) = (&sigs.adts[&x], &sigs.adts[&y]);
                let args = self.tys.list(args).to_vec();
                l.fields.len() == r.fields.len()
                    && l.fields.iter().zip(&r.fields).all(|(f, g)| {
                        if f.logical
                            || g.logical
                            || f.name != g.name
                            || !self.visible(f.vis, l.file)
                            || !self.visible(g.vis, r.file)
                        {
                            return false;
                        }
                        let x = self.tys.subst(f.ty, &args);
                        let y = self.tys.subst(g.ty, &args);
                        self.view_pair(x, y, fuel)
                    })
            }
            _ => false,
        }
    }

    /// Infer payloads from both resolved types. A source spelling can
    /// request a checked template but cannot supply a structural witness.
    fn partial_arguments(
        &self,
        plan: &proverb_resolve::PartialPlan,
        partial: Ty,
        whole: Ty,
        out: &mut Vec<Ty>,
    ) -> bool {
        use proverb_resolve::PartialPlan as Plan;
        match (plan, self.kind(partial), self.kind(whole)) {
            (Plan::Same, _, _) if partial == whole => {
                out.push(whole);
                true
            }
            (Plan::Slot(name), Kind::Adt(id, xs), _)
                if self.cx.reader.std().is_lang(id, "slot") && self.tys.list(xs) == [whole] =>
            {
                if let Some(name) = name {
                    let Kind::Adt(item, args) = self.kind(whole) else {
                        return false;
                    };
                    return self.tys.list(args).is_empty()
                        && self
                            .cx
                            .sigs
                            .adts
                            .get(&item)
                            .is_some_and(|decl| decl.file == self.file && &decl.name == name);
                }
                out.push(whole);
                true
            }
            (Plan::Product { name, bounds, .. }, _, Kind::Adt(_, args)) => {
                let Some((_, y)) = self.designated_partial(partial, whole) else {
                    return false;
                };
                let product = &self.cx.sigs.adts[&y];
                let args = self.tys.list(args);
                if product.file != self.file || &product.name != name || args.len() != bounds.len()
                {
                    return false;
                }
                out.extend_from_slice(args);
                true
            }
            (Plan::Array(t, n), Kind::Array(a, Some(m)), Kind::Array(b, Some(k))) => {
                m == k
                    && self.kind(m) == Kind::ConstLen(*n as u64)
                    && self.partial_arguments(t, a, b, out)
            }
            (Plan::Tuple(ts), Kind::Tuple(xs), Kind::Tuple(ys)) => {
                let (xs, ys) = (self.tys.list(xs), self.tys.list(ys));
                xs.len() == ts.len()
                    && ys.len() == ts.len()
                    && ts
                        .iter()
                        .zip(xs)
                        .zip(ys)
                        .all(|((t, &a), &b)| self.partial_arguments(t, a, b, out))
            }
            _ => false,
        }
    }

    fn partial_aggregate(
        &self,
        written: Node<'r>,
        opening: bool,
        partial: Ty,
        whole: Ty,
    ) -> Option<(FnId, Vec<Ty>)> {
        let plan = proverb_resolve::PartialPlan::request(
            written,
            self.text,
            self.cx.reader.tree(self.file).root(),
        )?;
        let mut types = vec![];
        if !self.partial_arguments(&plan, partial, whole, &mut types) {
            return None;
        }
        let (name, source) = plan.function(opening)?;
        let reader = self.cx.reader;
        let world = &reader.resolved().world;
        let module = world.module(world.file(self.file).module);
        let [id] = module.names.get(&name)?.as_slice() else {
            return None;
        };
        let decl = reader.item(*id);
        // A function of the same name must never replace the expansion.
        if decl.file != self.file
            || reader.node(decl.file, decl.node).text(self.text).trim() != source
        {
            return None;
        }
        let &fid = self.cx.sigs.fn_of_item.get(id)?;
        Some((fid, types))
    }

    /// The explicit two-type forms of std::partial::{finish, open, get, get_mut}.
    /// Select a checked implementation before checking arguments. The
    /// ordinary call machinery still applies its signature and contract.
    fn partial_call(
        &mut self,
        n: Node<'r>,
        id: ItemId,
        leaf: FnId,
        at: Node<'r>,
        args: &[Node<'r>],
        written: Node<'r>,
    ) -> Option<Ty> {
        let reader = self.cx.reader;
        let opening = reader.std().is_lang(id, "partial.open");
        let view =
            reader.std().is_lang(id, "partial.get") || reader.std().is_lang(id, "partial.get_mut");
        if !opening && !view && !reader.std().is_lang(id, "partial.finish") {
            return None;
        }
        let mut types = written.children().filter(|t| !t.is_token());
        let (a, b) = (types.next()?, types.next()?);
        if types.next().is_some() || !is_type_node(a.kind()) || !is_type_node(b.kind()) {
            return None;
        }
        let partial = self.lower(a);
        let whole = self.lower(b);
        let partial = self.projections_resolved(partial);
        let whole = self.projections_resolved(whole);
        let sigs = self.cx.sigs;
        let abstract_pair = match self.kind(partial) {
            Kind::Associated(owner, member, params) if matches!(self.kind(whole), Kind::Param(_)) => {
                reader.std().is_lang(owner, "partible")
                    && self.tys.list(params) == [whole]
                    && sigs.traits.get(&owner).is_some_and(|tr|
                        matches!(tr.associated.as_slice(), [a] if a.token == member && a.name == "Partial"))
                    && self.available_method_bounds(whole).iter().any(|b|
                        b.interface == owner && b.arguments.is_empty())
            }
            _ => false,
        };
        if view {
            // Keep the standard accessor's parameter and result modes.
            // Only the checked pointwise relation may change their types.
            if let [arg] = args
                && (abstract_pair || self.view_pair(partial, whole, 64))
            {
                let f = &sigs.fns[leaf.0 as usize];
                let [p] = f.params.as_slice() else {
                    return None;
                };
                self.check_parameter_argument(
                    *arg,
                    &f.name,
                    (&p.name, p.mode, partial, p.span, f.file),
                );
                self.calls.push((n.index(), leaf, vec![whole]));
                return Some(whole);
            }
            self.report(Diagnostic::new(codes::GENERIC_REQUIREMENT,
                format!("cannot borrow `{}` through `{}`",b.text(self.text),a.text(self.text)),
                written.span(),"these types do not form a checked view")
                .help("borrow from a full Slot or a matching full companion whose fields are visible here"));
            self.unchecked_args(args);
            return Some(self.error_ty());
        }
        if partial == whole {
            let identity = reader.std().lang_item("partial.identity")?;
            let &fid = sigs.fn_of_item.get(&identity)?;
            return Some(self.call_instantiated(n, fid, at, args, None, vec![whole]));
        }
        if let Kind::Adt(slot, payload) = self.kind(partial)
            && reader.std().is_lang(slot, "slot")
            && self.tys.list(payload) == [whole]
        {
            return Some(self.call_instantiated(n, leaf, at, args, None, vec![whole]));
        }
        // The dictionary fixes both types, even though neither layout
        // is known here. A name match or an unrelated bound is not enough.
        if let [arg] = args
            && abstract_pair
        {
            let (ty, result) = if opening {
                (whole, partial)
            } else {
                (partial, whole)
            };
            self.check(*arg, Some(&Exp { ty, why: None }));
            self.partial_conversions.insert(
                n.index(),
                if opening {
                    PartialOp::Open
                } else {
                    PartialOp::Finish
                },
            );
            return Some(result);
        }
        // A symbolic or large array cannot be expanded into a source
        // function per index. Resolve the exact standard language item
        // and check both types before asking Core for the quantified rule.
        if let [arg] = args
            && let Kind::Array(s, Some(capacity)) = self.kind(partial)
            && let Kind::Array(t, Some(m)) = self.kind(whole)
            && capacity == m
            && (opening || !matches!(self.kind(capacity), Kind::ConstLen(0..=1024)))
            && let Kind::Adt(slot, payload) = self.kind(s)
            && reader.std().is_lang(slot, "slot")
            && self.tys.list(payload) == [t]
        {
            let (ty, result) = if opening {
                (whole, partial)
            } else {
                (partial, whole)
            };
            self.check(*arg, Some(&Exp { ty, why: None }));
            self.partial_conversions.insert(
                n.index(),
                if opening {
                    PartialOp::Open
                } else {
                    PartialOp::Finish
                },
            );
            return Some(result);
        }
        if let Some((fid, types)) = self.partial_aggregate(written, opening, partial, whole) {
            return Some(self.call_instantiated(n, fid, at, args, None, types));
        }
        // Only the actual associated type of a designated product may
        // select its conversion. A structural lookalike or a user method
        // of the same name cannot authorize the pair.
        if let Some((x, y)) = self.designated_partial(partial, whole) {
            let (owner, ty, method) = if opening {
                (y, whole, "open")
            } else {
                (x, partial, "finish")
            };
            match self.find_method(owner, method, at, true, Some(ty)) {
                Method::Fn(fid, None) if sigs.fns[fid.0 as usize].file == sigs.adts[&y].file => {
                    self.spec_closed_member(at, fid, None);
                    let Kind::Adt(_, params) = self.kind(ty) else {
                        return None;
                    };
                    return Some(self.call_instantiated(
                        n,
                        fid,
                        at,
                        args,
                        None,
                        self.tys.list(params).to_vec(),
                    ));
                }
                Method::Missing => return Some(self.error_ty()),
                _ => {}
            }
        }
        let (from, to) = if opening { (b, a) } else { (a, b) };
        self.report(Diagnostic::new(
            codes::GENERIC_REQUIREMENT,
            format!("no conversion to `{}` from `{}`", to.text(self.text), from.text(self.text)),
            written.span(),
            "these types have no checked conversion",
        ).help("use the same type, one Slot layer, a declared companion, or matching tuples or arrays."));
        self.unchecked_args(args);
        Some(self.error_ty())
    }

    /// A call of a function of the program, with `receiver` the type of
    /// the value a method is called on.
    fn call_fn(
        &mut self,
        n: Node<'r>,
        fid: FnId,
        at: Node<'r>,
        args: &[Node<'r>],
        receiver: Option<(Ty, Node<'r>)>,
    ) -> Ty {
        self.call_signature(n, fid, at, args, receiver, None)
    }
    #[allow(clippy::too_many_arguments)]
    fn call_selected(
        &mut self,
        n: Node<'r>,
        fid: FnId,
        owner: Option<ImplId>,
        at: Node<'r>,
        args: &[Node<'r>],
        receiver: Option<(Ty, Node<'r>)>,
    ) -> Ty {
        self.spec_closed_member(at, fid, owner);
        self.call_selected_on(n, fid, owner, at, args, receiver, None)
    }

    /// `mod.spec.closed` (RFC 0051): outside function bodies, a spec
    /// selects no member that only an implementation declares or brings
    /// into scope: a trait's member through a trait declared or imported
    /// only inside one, or an inherent member written inside one that the
    /// spec does not declare.
    fn spec_closed_member(&mut self, at: Node<'r>, fid: FnId, owner: Option<ImplId>) {
        let reader = &self.cx.reader;
        if !reader.in_spec_signature(self.file, at.span()) {
            return;
        }
        let sigs = self.cx.sigs;
        let f = &sigs.fns[fid.0 as usize];
        let interface = owner
            .and_then(|i| match &sigs.impls[i.0 as usize].interface {
                Some((Def::Item(t), _)) => Some(*t),
                _ => None,
            })
            .or(f.trait_owner);
        let found = match interface {
            Some(t) => reader
                .implementation_trait(self.file, t)
                .map(|how| (reader.item(t).name.clone(), how)),
            None => (f.restates.is_none() && reader.inside_implementation(f.file))
                .then(|| (f.name.clone(), "declared")),
        };
        if let Some((name, how)) = found {
            self.report(
                Diagnostic::new(
                    proverb_resolve::codes::SPEC_CLOSED,
                    format!("`{name}` is {how} in the implementation"),
                    at.span(),
                    "selected in the spec",
                )
                .note("outside function bodies, a spec is checked without its implementation: it selects nothing that only the implementation declares or imports"),
            );
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn call_selected_on(
        &mut self,
        n: Node<'r>,
        fid: FnId,
        owner: Option<ImplId>,
        at: Node<'r>,
        args: &[Node<'r>],
        receiver: Option<(Ty, Node<'r>)>,
        owner_type: Option<Ty>,
    ) -> Ty {
        let Some(owner) = owner else {
            if let Some(actual) = owner_type {
                let f = &self.cx.sigs.fns[fid.0 as usize];
                let substitutions = self.fresh_args(f.generics.len());
                if let Some(self_ty) = f.self_ty {
                    let self_ty = self.tys.subst(self_ty, &substitutions);
                    self.unify(self_ty, actual);
                }
                return self.call_signature(n, fid, at, args, receiver, Some(&substitutions));
            }
            return self.call_fn(n, fid, at, args, receiver);
        };
        let implementation = &self.cx.sigs.impls[owner.0 as usize];
        let substitutions = self.fresh_args(implementation.generics.len());
        let self_ty = self.tys.subst(implementation.self_ty, &substitutions);
        if let Some(actual) = receiver.map(|r| r.0).or(owner_type) {
            self.unify(self_ty, actual);
        }
        if let Some(concrete) = self.concrete_fungible_method(owner, fid) {
            return self.call_signature(n, concrete, at, args, receiver, Some(&substitutions));
        }
        let application = std::iter::once(self_ty)
            .chain(
                implementation
                    .interface_args
                    .as_deref()
                    .unwrap_or_default()
                    .iter()
                    .map(|t| self.tys.subst(*t, &substitutions)),
            )
            .collect::<Vec<_>>();
        self.call_signature(n, fid, at, args, receiver, Some(&application))
    }
    fn call_signature(
        &mut self,
        n: Node<'r>,
        fid: FnId,
        at: Node<'r>,
        args: &[Node<'r>],
        receiver: Option<(Ty, Node<'r>)>,
        application: Option<&[Ty]>,
    ) -> Ty {
        let sigs = self.cx.sigs;
        let f = &sigs.fns[fid.0 as usize];
        let targs = self.call_types(n, f);
        if let Some(application) = application {
            for (v, t) in targs.iter().zip(application) {
                self.unify(*v, *t);
            }
        }
        self.call_instantiated(n, fid, at, args, receiver, targs)
    }

    fn call_instantiated(
        &mut self,
        n: Node<'r>,
        fid: FnId,
        at: Node<'r>,
        args: &[Node<'r>],
        receiver: Option<(Ty, Node<'r>)>,
        targs: Vec<Ty>,
    ) -> Ty {
        let f = &self.cx.sigs.fns[fid.0 as usize];
        // A dot selects a method on an owner, but the value passed as self
        // must also satisfy any explicit receiver type in its signature.
        if let Some((rty, rnode)) = receiver
            && let Some(formal) = f.written_receiver.or(f.self_ty)
        {
            let formal = self.tys.subst(formal, &targs);
            if f.written_receiver.is_some() {
                let why = f.receiver.map(|(_, tok)| Why {
                    file: f.file,
                    span: self.cx.reader.node(f.file, tok).span(),
                    reason: Reason::Param("self"),
                });
                self.expect(rnode, rty, Some(&Exp { ty: formal, why }));
            } else {
                self.unify(formal, rty);
            }
            if let Some((Mode::Mut, _)) = f.receiver {
                self.require_mutable(rnode, "borrowed by `&mut`");
            }
        }
        // `Type::method(x, ..)` passes the receiver as the first argument
        let mut params: Vec<(&'r str, Mode, Ty, Span, FileId)> = Vec::new();
        if receiver.is_none()
            && let (Some((mode, tok)), Some(self_ty)) =
                (f.receiver, f.written_receiver.or(f.self_ty))
        {
            let self_ty = self.tys.subst(self_ty, &targs);
            let span = self.cx.reader.node(f.file, tok).span();
            params.push(("self", mode, self_ty, span, f.file));
        }
        for p in &f.params {
            let ty = self.tys.subst(p.ty, &targs);
            params.push((&p.name, p.mode, ty, p.span, f.file));
        }
        if args.len() != params.len() {
            let given = args.len();
            let d = Diagnostic::new(
                codes::WRONG_COUNT,
                format!(
                    "`{}` takes {} argument{}, and {given} {} given",
                    f.name,
                    params.len(),
                    if params.len() == 1 { "" } else { "s" },
                    if given == 1 { "is" } else { "are" }
                ),
                n.child(K::Args).map_or(at.span(), |a| a.span()),
                format!("{given} given"),
            );
            let d = self.point(d, f.file, f.name_span, "declared here".to_string());
            self.report(d);
        }
        for (&argument, &(name, mode, ty, span, file)) in args.iter().zip(&params) {
            let outer = self.logical_arg;
            if f.logic {
                self.logical_arg = Some(argument.index());
            }
            self.check_parameter_argument(argument, &f.name, (name, mode, ty, span, file));
            self.logical_arg = outer;
        }
        self.unchecked_args(args.get(params.len()..).unwrap_or_default());
        if self.cx.locals {
            for (i, (parameter, &ty)) in f.generics.iter().zip(&targs).enumerate() {
                if parameter.opaque_index.is_some()
                    && matches!(self.kind(ty), Kind::Param(_) | Kind::ScopedIndex(..))
                {
                    self.call_input_indices
                        .entry(n.index())
                        .or_default()
                        .push(i);
                }
            }
        }
        if self.cx.locals
            || !f.generics.is_empty()
            || self.f.ret_mode != Mode::Val
            || !f.unit_needs.is_empty()
            || !f.record_needs.is_empty()
            || !f.record_gives.is_empty()
        {
            self.calls.push((n.index(), fid, targs.clone()));
        } else if self.contract_call {
            // `f(..) # (..)`: its contract arguments are checked against it
            self.calls.push((n.index(), fid, targs.clone()));
        }
        self.tys.subst(f.ret, &targs)
    }

    fn check_contract_arguments(&mut self, call: Node<'r>, target: FnId, types: &[Ty]) {
        let f = &self.cx.sigs.fns[target.0 as usize];
        let entries = crate::items::contract_entries(self.cx.reader.node(f.file, f.node), K::Needs);
        let declaration_text = self.cx.reader.text(f.file);
        let arguments = if let Some(list) = call.child(K::Args) {
            let expected = entries.count();
            let arguments = exprs(list);
            if arguments.len() != expected {
                let count = if expected == 2 {
                    "two".to_owned()
                } else {
                    expected.to_string()
                };
                self.report(
                    Diagnostic::new(
                        codes::WRONG_COUNT,
                        format!("`{}` expects {count} contract arguments", f.name),
                        list.span(),
                        format!(
                            "expected {count} contract arguments, got {}",
                            arguments.len()
                        ),
                    )
                    .help("supply every entry in declaration order in a positional list"),
                );
                return;
            }
            arguments.into_iter().map(Some).collect::<Vec<_>>()
        } else if let Some(list) = call.child(K::NamedPerms) {
            let labels = entries
                .map(|entry| {
                    entry
                        .child(K::Ident)
                        .map(|name| name.text(declaration_text))
                })
                .collect::<Vec<_>>();
            let Ok(slots) = crate::items::contract_labels(list, self.text, &labels) else {
                // The common contract elaborator reports the invalid label.
                return;
            };
            slots
                .into_iter()
                .map(|slot| slot.and_then(first_expr))
                .collect()
        } else {
            return;
        };
        // a proof entry takes a proof; which proposition it proves is the
        // kernel's to check (`fn.contract`)
        for (entry, arg) in
            crate::items::contract_entries(self.cx.reader.node(f.file, f.node), K::Needs)
                .zip(&arguments)
        {
            let Some(arg) = *arg else { continue };
            if entry.child(K::ProofType).is_none() {
                continue;
            }
            let label = entry
                .child(K::Ident)
                .map(|n| n.text(declaration_text))
                .unwrap_or("proof");
            let proof = self.mk(Kind::Proof);
            self.check_parameter_argument(
                arg,
                &f.name,
                (label, Mode::Val, proof, entry.span(), f.file),
            );
        }
        for need in &f.unit_needs {
            let Some(arg) = arguments[need.position] else {
                continue;
            };
            let entry = self.cx.reader.node(f.file, need.node);
            let label = entry
                .child(K::Ident)
                .map(|n| n.text(declaration_text))
                .unwrap_or("()");
            self.check_parameter_argument(
                arg,
                &f.name,
                (label, need.mode, self.common.unit, entry.span(), f.file),
            );
        }
        for need in &f.record_needs {
            let Some(arg) = arguments[need.position] else {
                continue;
            };
            let entry = self.cx.reader.node(f.file, need.node);
            let label = entry
                .child(K::Ident)
                .map(|name| name.text(declaration_text))
                .unwrap_or("permission");
            let ty = self.tys.subst(need.ty, types);
            self.check_parameter_argument(
                arg,
                &f.name,
                (label, need.mode, ty, entry.span(), f.file),
            );
        }
    }

    fn check_parameter_argument(
        &mut self,
        a: Node<'r>,
        fname: &str,
        (pname, mode, ty, span, file): (&'r str, Mode, Ty, Span, FileId),
    ) {
        let is_ref = a.kind() == K::RefExpr;
        let is_mut = is_ref && a.child(K::Mut).is_some();
        // a string literal is passed by `&` with no `&` (`text.lit.bare`)
        let bare = a.kind() == K::Lit && a.child(K::Str).is_some();
        let written = match (is_ref, is_mut) {
            (false, _) if bare && mode == Mode::Shr => Mode::Shr,
            (false, _) => Mode::Val,
            (true, false) => Mode::Shr,
            (true, true) => Mode::Mut,
        };
        let inner = if is_ref {
            exprs(a).first().copied()
        } else {
            Some(a)
        };
        let exp = Exp {
            ty,
            why: Some(Why {
                file,
                span,
                reason: Reason::Param(pname),
            }),
        };
        if written != mode {
            self.wrong_mode(a, inner, fname, pname, mode, written, file, span);
        }
        if let Some(e) = inner {
            if is_ref && !self.is_place(e) {
                self.report(
                    Diagnostic::new(
                        codes::NOT_A_PLACE,
                        "only a place can be borrowed",
                        e.span(),
                        "a value, not a place",
                    )
                    .note("a borrow names a local, a field of a place, or an element of one; a computed value is passed by value"),
                );
            }
            self.check(e, Some(&exp));
            if written == Mode::Mut && mode == Mode::Mut {
                self.require_mutable(e, "borrowed by `&mut`");
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn wrong_mode(
        &mut self,
        arg: Node<'r>,
        inner: Option<Node<'r>>,
        fname: &str,
        pname: &str,
        mode: Mode,
        written: Mode,
        file: FileId,
        span: Span,
    ) {
        let mut d = Diagnostic::new(
            codes::WRONG_MODE,
            if pname.is_empty() {
                format!(
                    "`{fname}` takes this argument {}, and it is passed {}",
                    mode.written(),
                    written.written()
                )
            } else {
                format!(
                    "`{fname}` takes `{pname}` {}, and the argument is passed {}",
                    mode.written(),
                    written.written()
                )
            },
            arg.span(),
            format!("passed {}", written.written()),
        );
        d = self.point(d, file, span, format!("taken {}", mode.written()));
        d = d.note("an argument is written with the mode of its parameter");
        let start = arg.span().start;
        let inner_start = inner.map_or(start, |i| i.span().start);
        d = match (mode, written) {
            (Mode::Val, _) => d.fix("pass the value", Span::new(start, inner_start), ""),
            (Mode::Shr, Mode::Val) => d.fix("borrow it", Span::at(start), "&"),
            (Mode::Mut, Mode::Val) => d.fix("borrow it exclusively", Span::at(start), "&mut "),
            (Mode::Shr, Mode::Mut) => d.fix("borrow it shared", Span::new(start, inner_start), "&"),
            (Mode::Mut, Mode::Shr) => d.fix(
                "borrow it exclusively",
                Span::new(start, inner_start),
                "&mut ",
            ),
            _ => d,
        };
        self.report(d);
    }

    /// The method named `name` of an ADT of the program, or an error.
    /// `associated`: called as `Type::name`, so a function without `self`
    /// is wanted too.
    fn find_method(
        &mut self,
        adt: ItemId,
        name: &str,
        at: Node<'r>,
        associated: bool,
        receiver: Option<Ty>,
    ) -> Method {
        let receiver = receiver.map(|t| self.zonk(t));
        let sigs = self.cx.sigs;
        let reader = self.cx.reader;
        let organized = reader.organized(self.file);
        let receiver_matches = |implementation: &crate::items::ImplSig| {
            receiver.is_none_or(|r| {
                crate::coherence::receiver_may_match(sigs, &self.tys, implementation.self_ty, r)
            })
        };
        let trait_hidden =
            |trait_id| {
                organized
                    && !reader.trait_in_scope(self.file, at.span(), trait_id)
                    && !self.f.bounds.iter().any(|bound| {
                        bound.interface == trait_id && receiver == Some(bound.receiver)
                    })
            };
        let mut found = vec![];
        for &(iid, method) in sigs
            .adt_methods
            .get(&adt)
            .and_then(|methods| methods.get(name))
            .into_iter()
            .flatten()
        {
            let implementation = &sigs.impls[iid.0 as usize];
            if !receiver_matches(implementation) {
                continue;
            }
            if let Some((Def::Item(trait_id), _)) = &implementation.interface
                && trait_hidden(*trait_id)
            {
                continue;
            }
            found.push(method);
        }
        let a = &sigs.adts[&adt];
        if organized {
            let inherent = |(id, owner): &(FnId, Option<ImplId>)| {
                owner.is_none()
                    && sigs.fns[id.0 as usize]
                        .owner
                        .is_some_and(|id| sigs.impls[id.0 as usize].interface.is_none())
            };
            let visible_inherent = |candidate: &(FnId, Option<ImplId>)| {
                let sig = &sigs.fns[candidate.0.0 as usize];
                inherent(candidate)
                    && self.visible(sig.vis, sig.visibility_file)
                    && (associated || sig.receiver.is_some())
            };
            if found.iter().any(visible_inherent) {
                found.retain(visible_inherent);
            } else if found.iter().any(|candidate| !inherent(candidate)) {
                found.retain(|candidate| !inherent(candidate));
            }
        }
        match found.as_slice() {
            [] if associated && self.model_member(name).is_some() => Method::Unknown,
            // a logical type's size and its equations (`types.logical.size`),
            // which this stage does not declare yet
            [] if associated
                && sigs
                    .adts
                    .get(&adt)
                    .is_some_and(|a| crate::size_member(a, name)) =>
            {
                Method::Unknown
            }
            [] => {
                // Recover the missing-import diagnostic even for an incomplete
                // implementation whose public methods were unavailable to index.
                let missing_trait = organized
                    .then(|| {
                        sigs.impls_of
                            .get(&adt)
                            .into_iter()
                            .flatten()
                            .find_map(|iid| {
                                let implementation = &sigs.impls[iid.0 as usize];
                                let Some((Def::Item(trait_id), _)) = &implementation.interface
                                else {
                                    return None;
                                };
                                (receiver_matches(implementation)
                                    && trait_hidden(*trait_id)
                                    && sigs.traits.get(trait_id).is_some_and(|tr| {
                                        tr.methods
                                            .iter()
                                            .any(|f| sigs.fns[f.0 as usize].name == name)
                                    }))
                                .then_some(*trait_id)
                            })
                    })
                    .flatten();
                if let Some(id) = missing_trait {
                    let tr = reader.item(id);
                    let d = Diagnostic::new(
                        codes::NO_MEMBER,
                        format!("trait {} is not in scope for method `{name}`", tr.name),
                        at.span(),
                        "the trait supplying this method needs to be in scope",
                    )
                    .help("Import the trait or qualify the call through the trait.");
                    let d = self.point(
                        d,
                        tr.file,
                        tr.name_span,
                        "the trait is declared here".into(),
                    );
                    self.report(d);
                    return Method::Missing;
                }
                // a default body of a trait it implements, or a method
                // of a standard trait, whose functions are not declared
                // to this stage
                let supplied = sigs
                    .impls_of
                    .get(&adt)
                    .into_iter()
                    .flatten()
                    .filter(|i| {
                        receiver.is_none_or(|r| {
                            crate::coherence::receiver_may_match(
                                sigs,
                                &self.tys,
                                sigs.impls[i.0 as usize].self_ty,
                                r,
                            )
                        })
                    })
                    .filter_map(|i| sigs.impls[i.0 as usize].interface.as_ref())
                    .any(|(def, _)| match def {
                        Def::Item(iface) => sigs
                            .interface_fns
                            .get(iface)
                            .is_some_and(|fns| fns.iter().any(|f| f == name)),
                        _ => true,
                    });
                if supplied {
                    return Method::Unknown;
                }
                let methods: Vec<String> = sigs
                    .impls_of
                    .get(&adt)
                    .into_iter()
                    .flatten()
                    .filter(|i| {
                        receiver.is_none_or(|r| {
                            crate::coherence::receiver_may_match(
                                sigs,
                                &self.tys,
                                sigs.impls[i.0 as usize].self_ty,
                                r,
                            )
                        })
                    })
                    .flat_map(|i| sigs.impls[i.0 as usize].methods.iter())
                    .map(|f| format!("`{}`", sigs.fns[f.0 as usize].name))
                    .collect();
                let mut d = Diagnostic::new(
                    codes::NO_MEMBER,
                    format!(
                        "`{}` has no {} `{name}`",
                        a.name,
                        if associated { "function" } else { "method" }
                    ),
                    at.span(),
                    "not found",
                );
                d = if methods.is_empty() {
                    d.note(format!(
                        "no matching `impl` block of `{}` declares an applicable function",
                        a.name
                    ))
                } else {
                    d.note(format!(
                        "the functions of `{}` are {}",
                        a.name,
                        methods.join(", ")
                    ))
                };
                self.report(d);
                Method::Missing
            }
            [one] => {
                let f = &sigs.fns[one.0.0 as usize];
                if !self.visible(f.vis, f.visibility_file) {
                    let d = Diagnostic::new(
                        codes::MEMBER_NOT_VISIBLE,
                        format!(
                            "the method `{name}` of `{}` is visible only in {}",
                            a.name,
                            self.cx
                                .reader
                                .resolved()
                                .world
                                .visibility_reach(f.vis, f.visibility_file)
                        ),
                        at.span(),
                        format!("`{name}` is not visible here"),
                    );
                    let d = self.point(d, f.file, f.name_span, "declared here".to_string());
                    self.report(d);
                }
                Method::Fn(one.0, one.1)
            }
            many => {
                // two own methods of one name are reported where the later
                // is declared (`mod.method.clash`)
                let world = &self.cx.reader.resolved().world;
                let module = world.item(adt).module;
                let own = |(f, owner): &(FnId, Option<ImplId>)| {
                    if owner.is_some() {
                        return false;
                    }
                    let sig = &sigs.fns[f.0 as usize];
                    world.file(sig.file).module == module
                        && sig
                            .owner
                            .is_some_and(|o| sigs.impls[o.0 as usize].interface.is_none())
                };
                if many.iter().all(own) {
                    return Method::Fn(many[0].0, many[0].1);
                }
                if let Some(member) = self.one_trait_member(many, name) {
                    return Method::Member(member);
                }
                let mut d = Diagnostic::new(
                    codes::METHOD_CLASH,
                    format!("`{}` has {} methods named `{name}`", a.name, many.len()),
                    at.span(),
                    "which one is meant is not known",
                );

                for (f, selected_owner) in many {
                    let sig = &sigs.fns[f.0 as usize];
                    let owner = selected_owner
                        .or(sig.owner)
                        .map(|o| &sigs.impls[o.0 as usize]);
                    let label = match owner.and_then(|o| o.interface.as_ref()) {
                        Some((_, iface)) => format!("from the implementation of `{iface}`"),
                        None => "one of its ordinary methods".to_string(),
                    };
                    d = self.point(d, sig.file, sig.name_span, label);
                }
                d = d.help("write a fully qualified call naming the receiver type and the intended trait application");
                self.report(d);
                Method::Missing
            }
        }
    }

    /// Concrete integer members use the same declarations for both call forms.
    fn find_primitive_method(
        &mut self,
        kind: Kind,
        shown: &str,
        name: &str,
        at: Node<'r>,
    ) -> Method {
        let methods = self
            .cx
            .sigs
            .primitive_methods
            .get(&kind)
            .and_then(|m| m.get(name));
        let Some(methods) = methods else {
            // RFC 0003 conversions and universal place/static accessors are
            // outside this stage's concrete declaration coverage.
            if matches!(
                name,
                "truncate" | "narrow" | "try_from" | "lend" | "lend_mut" | "acquire" | "release"
            ) {
                return Method::Unknown;
            }
            self.report(Diagnostic::new(
                codes::NO_MEMBER,
                format!("`{}` has no method `{name}`", shown),
                at.span(),
                if matches!(kind, Kind::Std(Std::Deed, _)) {
                    "no such deed operation"
                } else {
                    "no such integer method"
                },
            ));
            return Method::Missing;
        };
        if methods.len() > 1
            && let Some(member) = self.one_trait_member(methods, name)
        {
            return Method::Member(member);
        }
        if methods.len() != 1 {
            self.report(Diagnostic::new(
                codes::METHOD_CLASH,
                format!("`{}` has {} methods named `{name}`", shown, methods.len()),
                at.span(),
                "which method is meant is not known",
            ));
            return Method::Missing;
        }
        let (fid, owner) = methods[0];
        let f = &self.cx.sigs.fns[fid.0 as usize];
        if !self.visible(f.vis, f.visibility_file) {
            self.report(Diagnostic::new(
                codes::MEMBER_NOT_VISIBLE,
                format!(
                    "the method `{name}` of `{}` is visible only in {}",
                    shown,
                    self.cx
                        .reader
                        .resolved()
                        .world
                        .visibility_reach(f.vis, f.visibility_file)
                ),
                at.span(),
                format!("`{name}` is not visible here"),
            ));
        }
        Method::Fn(fid, owner)
    }

    /// The item the head `head` of the `for` loop at `n` yields, with the
    /// loop's calls of its iterator's members kept by `n`'s `for`, `in`
    /// and pattern (`iterator_calls`); `n` is a `for` loop, or anything
    /// with those children that lowers as one (a template's `$for`).
    pub(crate) fn for_head(&mut self, n: Node<'r>, head: Node<'r>) -> Option<Ty> {
        self.for_iterator = None;
        let elem = self.for_item(head);
        if let Some(iter) = self.for_iterator.take() {
            self.iterator_calls(n, iter);
        }
        elem
    }

    /// The item a `for` loop's head yields; the iterator it steps, when
    /// the head is one, goes to `for_iterator` (`ops.for.iter`,
    /// `ops.for.place`).
    fn for_item(&mut self, head: Node<'r>) -> Option<Ty> {
        // `for x in &mut it` steps the iterator `it` in place; any other
        // borrowed head uses the lending protocol (`ops.for.lend`)
        let place = head.kind() == K::RefExpr;
        let receiver = if place {
            let value = self.check(first_expr(head)?, None);
            self.absorb(value);
            head.child(K::Mut)?;
            value
        } else {
            let value = self.check(head, None);
            self.absorb(value);
            value
        };
        // a range whose ends nothing has fixed yet steps by its ends' type
        // (`ops.range`: each integer type implements `Iterator` for a
        // `Range` of it), which the body's uses of the item or the default
        // fix later; its calls are resolved when the body is done
        if let Some(item) = self.unsettled_range(receiver) {
            self.for_iterator = Some(receiver);
            return Some(item);
        }
        // otherwise the iterator is chosen at the head: a number whose type
        // nothing has fixed by then takes its default (`types.primitive`)
        self.settle_numbers(receiver);
        let receiver = self.zonk(receiver);
        let found = crate::queries::iteration_item(
            &self.cx.reader,
            self.cx.sigs,
            &mut self.tys,
            &self.f,
            receiver,
        );
        match found {
            Ok(Some((item, false))) => {
                self.for_iterator = Some(receiver);
                return Some(item);
            }
            Ok(Some(_)) | Err(_) if place => return None,
            Ok(Some((item, true))) => return Some(item),
            Ok(None) if place => return None,
            Err(_) => return None,
            Ok(None) => {}
        }
        let shown = self.show(receiver);
        self.report(
            Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!("cannot iterate over `{shown}`"),
                head.span(),
                "this loop needs an iterator or a value that converts into one",
            )
            .help("implement `std::iter::Iterator` or `std::iter::Consume` for the loop head"),
        );
        Some(self.error_ty())
    }

    /// The calls a `for` loop makes of its iterator's members, kept for
    /// elaboration: `next` keyed by the loop, `within_start` by its `for`
    /// and `within_step` by its `in` (`ops.for.iter`, `gen.std.iter.within`).
    fn iterator_calls(&mut self, n: Node<'r>, iter: Ty) {
        if !self.cx.locals {
            return;
        }
        let Some(iterator) = self.cx.reader.resolved().world.lang_item("iterator") else {
            return;
        };
        let Some(tr) = self.cx.sigs.traits.get(&iterator) else {
            return;
        };
        let keys = [
            ("next", Some(n)),
            ("within_start", n.child(K::For)),
            ("within_step", n.child(K::In)),
            ("within", n.children().find(|c| is_pattern(c.kind()))),
        ];
        for (name, key) in keys {
            let Some(key) = key else { continue };
            if let Some(&fid) = tr
                .methods
                .iter()
                .find(|f| self.cx.sigs.fns[f.0 as usize].name == name)
            {
                self.calls.push((key.index(), fid, vec![iter]));
                // what `next` returns, `Option<Item>`, kept by the `in`
                if name == "next"
                    && let Some(at) = n.child(K::In)
                {
                    let ret = self.cx.sigs.fns[fid.0 as usize].ret;
                    // resolved when the body is done, when the iterator's
                    // type is
                    let ret = self.tys.subst(ret, &[iter]);
                    self.exprs.push((at.index(), ret));
                }
            }
        }
    }

    /// The ends' type of `t`, a `Range` whose ends are a number nothing
    /// has fixed yet.
    fn unsettled_range(&mut self, t: Ty) -> Option<Ty> {
        let t = self.shallow(t);
        let Kind::Adt(id, l) = self.tys.kind(t) else {
            return None;
        };
        if !self.cx.reader.resolved().world.is_lang(id, "range") {
            return None;
        }
        let [end] = self.tys.list(l) else {
            return None;
        };
        let end = self.shallow(*end);
        match self.tys.kind(end) {
            Kind::Var(i) if matches!(self.vars[i as usize].kind, VarKind::Int) => Some(end),
            _ => None,
        }
    }

    /// Give each number in `t` whose type nothing has fixed its default:
    /// `i32`, or `f64` (`types.primitive`).
    fn settle_numbers(&mut self, t: Ty) {
        let t = self.shallow(t);
        match self.tys.kind(t) {
            Kind::Var(i) => {
                let default = match self.vars[i as usize].kind {
                    VarKind::Int => Kind::Int(IntTy::I32),
                    VarKind::Float => Kind::Float(64),
                    _ => return,
                };
                let d = self.mk(default);
                self.unify(t, d);
            }
            Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => {
                for part in self.tys.list(l).to_vec() {
                    self.settle_numbers(part);
                }
            }
            Kind::Array(e, _) | Kind::Slice(e) => self.settle_numbers(e),
            _ => {}
        }
    }

    fn available_method_bounds(&mut self, receiver: Ty) -> Vec<TraitApplication> {
        let actual = self.zonk(receiver);
        let mut available = self.f.bounds.clone();
        if let Kind::Associated(owner, member, args) = self.kind(actual) {
            let args = self.tys.list(args).to_vec();
            if let Some(assoc) = self
                .cx
                .sigs
                .traits
                .get(&owner)
                .and_then(|tr| tr.associated.iter().find(|a| a.token == member))
            {
                for b in &assoc.bounds {
                    available.push(TraitApplication {
                        interface: b.interface,
                        receiver: self.tys.subst(b.receiver, &args),
                        arguments: b
                            .arguments
                            .iter()
                            .map(|t| self.tys.subst(*t, &args))
                            .collect(),
                    });
                }
            }
        }
        if crate::queries::extend_method_bounds(
            &self.cx.reader,
            self.cx.sigs,
            &mut self.tys,
            &mut available,
        )
        .is_err()
        {
            return vec![];
        }
        available.retain(|b| b.receiver == actual);
        available
    }

    /// A short generic path is selected from declared evidence, independently
    /// of any expected return type. Duplicate bounds name one application.
    fn bound_methods(&mut self, rty: Ty, name: &str) -> Vec<(FnId, TraitApplication)> {
        let mut candidates = vec![];
        for bound in &self.available_method_bounds(rty) {
            if let Some(tr) = self.cx.sigs.traits.get(&bound.interface) {
                for &fid in &tr.methods {
                    if self.cx.sigs.fns[fid.0 as usize].name == name
                        && !candidates.contains(&(fid, bound.clone()))
                    {
                        candidates.push((fid, bound.clone()));
                    }
                }
            }
        }
        candidates
    }

    fn method_call(&mut self, n: Node<'r>) -> Ty {
        let parts: Vec<Node<'r>> = n.children().collect();
        let Some(recv) = parts.iter().copied().find(|c| is_expr(c.kind())) else {
            return self.unknown();
        };
        let name_tok = parts
            .iter()
            .copied()
            .skip_while(|c| c.kind() != K::Dot)
            .find(|c| c.kind() == K::Ident);
        let args = Self::args_of(n);
        let rty = self.check(recv, None);
        let rty = self.resolved_type(rty);
        let Some(name_tok) = name_tok else {
            return self.unchecked_args(&args);
        };
        let name = name_tok.text(self.text).to_string();
        match self.kind(rty) {
            Kind::Array(..) | Kind::Slice(_) | Kind::Str if name == "len" && args.is_empty() => {
                self.mk(Kind::Int(IntTy::Usize))
            }
            Kind::Float(w) if name == "to_bits" => {
                self.payload_args(n, &args, &[], "`to_bits`", None);
                self.mk(Kind::Int(if w == 32 { IntTy::U32 } else { IntTy::U64 }))
            }
            kind @ (Kind::Int(_) | Kind::Bool | Kind::Char | Kind::Float(_) | Kind::Tuple(_)) => {
                let shown = self.show(rty);
                let (fid, owner) = match self.find_primitive_method(kind, &shown, &name, name_tok) {
                    Method::Fn(fid, owner) => (fid, owner),
                    Method::Member(fid) if self.cx.sigs.fns[fid.0 as usize].receiver.is_some() => {
                        return self.call_member_of(n, name_tok, fid, &args, rty, Some(recv));
                    }
                    Method::Member(fid) => (fid, None),
                    Method::Unknown => return self.unchecked_args(&args),
                    Method::Missing => {
                        self.unchecked_args(&args);
                        return self.error_ty();
                    }
                };
                let f = &self.cx.sigs.fns[fid.0 as usize];
                if f.receiver.is_none() {
                    self.report(
                        Diagnostic::new(
                            codes::NO_MEMBER,
                            format!("`{name}` takes no `self`, so it is not called on a value"),
                            name_tok.span(),
                            "an associated function",
                        )
                        .help(format!("call it as `{shown}::{name}(..)`")),
                    );
                    self.unchecked_args(&args);
                    return self.error_ty();
                }
                self.call_selected(n, fid, owner, name_tok, &args, Some((rty, recv)))
            }

            Kind::Adt(id, _) => match self.find_method(id, &name, name_tok, false, Some(rty)) {
                Method::Fn(fid, owner) => {
                    let f = &self.cx.sigs.fns[fid.0 as usize];
                    if f.receiver.is_none() {
                        let adt = self.cx.sigs.adts[&id].name.clone();
                        self.report(
                            Diagnostic::new(
                                codes::NO_MEMBER,
                                format!("`{name}` takes no `self`, so it is not called on a value"),
                                name_tok.span(),
                                "an associated function",
                            )
                            .help(format!("call it as `{adt}::{name}(..)`")),
                        );
                        self.unchecked_args(&args);
                        return self.error_ty();
                    }
                    self.call_selected(n, fid, owner, name_tok, &args, Some((rty, recv)))
                }
                Method::Member(fid) if self.cx.sigs.fns[fid.0 as usize].receiver.is_some() => {
                    self.call_member_of(n, name_tok, fid, &args, rty, Some(recv))
                }
                Method::Member(_) => {
                    let adt = self.cx.sigs.adts[&id].name.clone();
                    self.report(
                        Diagnostic::new(
                            codes::NO_MEMBER,
                            format!("`{name}` takes no `self`, so it is not called on a value"),
                            name_tok.span(),
                            "an associated function",
                        )
                        .help(format!("call it as `{adt}::{name}(..)`")),
                    );
                    self.unchecked_args(&args);
                    self.error_ty()
                }
                Method::Unknown => self.unchecked_args(&args),
                Method::Missing => {
                    self.unchecked_args(&args);
                    self.error_ty()
                }
            },
            Kind::Param(_) | Kind::Associated(..) => {
                let candidates = self.bound_methods(rty, &name);
                if let [(fid, bound)] = candidates.as_slice() {
                    let f = &self.cx.sigs.fns[fid.0 as usize];
                    if f.receiver.is_none() {
                        self.report(
                            Diagnostic::new(
                                codes::NO_MEMBER,
                                format!("`{name}` takes no `self`, so it is not called on a value"),
                                name_tok.span(),
                                "an associated function",
                            )
                            .help("use a qualified associated function call"),
                        );
                        self.unchecked_args(&args);
                        return self.error_ty();
                    }
                    if !self.visible(f.vis, f.visibility_file) {
                        self.report(
                            Diagnostic::new(
                                codes::MEMBER_NOT_VISIBLE,
                                format!("the trait declaring `{name}` is not visible here"),
                                name_tok.span(),
                                "used outside its visibility",
                            )
                            .help("make the trait visible to this caller"),
                        );
                    }
                    let application = std::iter::once(bound.receiver)
                        .chain(bound.arguments.iter().copied())
                        .collect::<Vec<_>>();
                    self.call_signature(
                        n,
                        *fid,
                        name_tok,
                        &args,
                        Some((rty, recv)),
                        Some(&application),
                    )
                } else {
                    let missing = candidates.is_empty();
                    let message = if missing {
                        format!(
                            "no declared bound of `{}` supplies the method `{name}`",
                            self.show(rty)
                        )
                    } else {
                        format!("more than one declared bound supplies the method `{name}`")
                    };
                    self.report(
                        Diagnostic::new(
                            if missing {
                                codes::NO_MEMBER
                            } else {
                                codes::METHOD_CLASH
                            },
                            message,
                            name_tok.span(),
                            if missing {
                                "method is unavailable"
                            } else {
                                "ambiguous method"
                            },
                        )
                        .note("generic bodies use only their declared trait evidence")
                        .help(if missing {
                            "add the trait bound that declares this method"
                        } else {
                            "write a fully qualified call naming the intended trait application"
                        }),
                    );
                    self.unchecked_args(&args);
                    self.error_ty()
                }
            }
            Kind::Error => {
                self.unchecked_args(&args);
                self.error_ty()
            }
            // a method of the standard library, of a bound, of a primitive
            _ => {
                self.absorb(rty);
                self.unchecked_args(&args)
            }
        }
    }

    // ---- members ---------------------------------------------------------

    /// Whether a declaration with this visibility, in this file, can be
    /// used here.
    fn visible(&self, vis: Vis, file: FileId) -> bool {
        self.cx.reader.visibility_permits(vis, file, self.file)
    }

    fn field_not_visible(&mut self, at: Node<'r>, adt: &AdtSig, field: usize) {
        let f = &adt.fields[field];
        let d = Diagnostic::new(
            codes::MEMBER_NOT_VISIBLE,
            format!(
                "the field `{}` of `{}` is visible only in {}",
                f.name,
                adt.name,
                self.cx
                    .reader
                    .resolved()
                    .world
                    .visibility_reach(f.vis, adt.file)
            ),
            at.span(),
            format!("`{}` is not visible here", f.name),
        );
        let label = match f.vis {
            Vis::File
                if self
                    .cx
                    .reader
                    .resolved()
                    .world
                    .organized_modules
                    .contains_key(&self.cx.reader.resolved().world.file(adt.file).module) =>
            {
                "declared private to its module and descendants".into()
            }
            Vis::File => "declared with no visibility, so for its file alone".to_string(),
            v => format!("declared {}", v.written()),
        };
        let d = self.point(d, adt.file, f.span, label);
        self.report(d);
    }

    fn field(&mut self, n: Node<'r>) -> Ty {
        let Some(base) = n.children().find(|c| is_expr(c.kind())) else {
            return self.unknown();
        };
        let name_tok = n
            .children()
            .skip_while(|c| c.kind() != K::Dot)
            .find(|c| matches!(c.kind(), K::Ident | K::Int));
        let bty = self.check(base, None);
        let Some(name_tok) = name_tok else {
            return self.unknown();
        };
        let name = name_tok.text(self.text).to_string();
        let shown = self.show(bty);
        // a field of a structural model is the field's model
        let (bkind, model) = match self.model_view(bty) {
            Some((id, l, view)) => (Kind::Adt(id, l), Some(view)),
            None => (self.kind(bty), None),
        };
        match bkind {
            Kind::Std(Std::Ptr, _) if name == "addr" => {
                if !self.logic && !self.f.logic && self.logical_arg != Some(n.index()) {
                    self.report(
                        Diagnostic::new(
                            codes::LOGICAL_IN_RUNTIME,
                            "a pointer's `addr` is available only in logical code",
                            name_tok.span(),
                            "this field has no runtime value",
                        )
                        .help("use `addr` in a contract or proof, or compare pointers directly at runtime"),
                    );
                    return self.error_ty();
                }
                let Some(id) = self.cx.reader.std().lang_item("mem.addr") else {
                    return self.unknown();
                };
                let args = self.tys.mk_list(&[]);
                self.mk(Kind::Adt(id, args))
            }
            Kind::Adt(id, l) => {
                let adt = &self.cx.sigs.adts[&id];
                if adt.kind != AdtKind::Struct {
                    self.report(
                        Diagnostic::new(
                            codes::NO_MEMBER,
                            format!(
                                "`{shown}` is an {}, and has no fields",
                                if adt.kind == AdtKind::Enum {
                                    "enum"
                                } else {
                                    "union"
                                }
                            ),
                            name_tok.span(),
                            "not a field",
                        )
                        .help("take it apart with `match`"),
                    );
                    return self.error_ty();
                }
                match adt.fields.iter().position(|f| f.name == name) {
                    Some(i) => {
                        if !self.visible(adt.fields[i].vis, adt.file) {
                            self.field_not_visible(name_tok, adt, i);
                        }
                        // `mod.spec.closed`: a field the spec does not list
                        // is declared in the implementation
                        let reader = &self.cx.reader;
                        if reader.in_spec_signature(self.file, name_tok.span())
                            && reader.listed_in_spec(id, &name) == Some(false)
                        {
                            self.report(
                                Diagnostic::new(
                                    proverb_resolve::codes::SPEC_CLOSED,
                                    format!("field `{name}` is declared in the implementation"),
                                    name_tok.span(),
                                    "selected in the spec",
                                )
                                .note("outside function bodies, a spec is checked without its implementation: it names only the fields it lists"),
                            );
                        }
                        let args = self.tys.list(l).to_vec();
                        let ty = self.tys.subst(adt.fields[i].ty, &args);
                        if let Some(view) = model {
                            return self.part_model(view, ty);
                        }
                        if let Kind::Param(j) = self.tys.kind(adt.fields[i].ty) {
                            self.note_default_field(n, bty, j as usize, ty);
                        }
                        ty
                    }
                    None => {
                        let names: Vec<String> = adt
                            .fields
                            .iter()
                            .filter(|f| self.visible(f.vis, adt.file))
                            .map(|f| format!("`{}`", f.name))
                            .collect();
                        let mut d = Diagnostic::new(
                            codes::NO_MEMBER,
                            format!("`{shown}` has no field `{name}`"),
                            name_tok.span(),
                            "not a field",
                        );
                        d = if names.is_empty() {
                            d.note(format!("no field of `{shown}` is visible here"))
                        } else {
                            d.note(format!("its fields are {}", names.join(", ")))
                        };
                        if self.find_method_quiet(id, &name) {
                            d = d.help(format!("`{name}` is a method: call it, `{name}(..)`"));
                        }
                        self.report(d);
                        self.error_ty()
                    }
                }
            }
            Kind::Tuple(l) => {
                let parts = self.tys.list(l).to_vec();
                match name.parse::<usize>().ok().and_then(|i| parts.get(i)) {
                    Some(t) => *t,
                    None => {
                        self.report(Diagnostic::new(
                            codes::NO_MEMBER,
                            format!("`{shown}` has no field `{name}`"),
                            name_tok.span(),
                            format!(
                                "a tuple of {} has fields `0` to `{}`",
                                parts.len(),
                                parts.len().saturating_sub(1)
                            ),
                        ));
                        self.error_ty()
                    }
                }
            }
            Kind::Param(_) => {
                self.report(Diagnostic::new(
                    codes::NO_MEMBER,
                    format!("`{shown}` is a type parameter and has no fields"),
                    name_tok.span(), "no field is declared by this parameter")
                    .note("generic bodies are checked from their declared bounds, independently of the types callers supply")
                    .help("use a method declared by a trait bound to access the value"));
                self.error_ty()
            }
            Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char | Kind::Array(..) => {
                self.report(Diagnostic::new(
                    codes::NO_MEMBER,
                    format!("`{shown}` has no fields"),
                    name_tok.span(),
                    "not a field",
                ));
                self.error_ty()
            }
            _ => {
                self.absorb(bty);
                self.unknown()
            }
        }
    }

    fn find_method_quiet(&self, adt: ItemId, name: &str) -> bool {
        let sigs = self.cx.sigs;
        sigs.impls_of
            .get(&adt)
            .into_iter()
            .flatten()
            .flat_map(|i| sigs.impls[i.0 as usize].methods.iter())
            .any(|f| sigs.fns[f.0 as usize].name == name)
    }

    fn index(&mut self, n: Node<'r>) -> Ty {
        let parts = exprs(n);
        let (Some(base), Some(idx)) = (parts.first().copied(), parts.get(1).copied()) else {
            return self.unknown();
        };
        let bty = self.check(base, None);
        // in logical code an array, a slice or std's `List` is indexed by
        // a `Nat`, as `List`'s `get` (`logic.index`)
        if self.logic && idx.kind() != K::RangeExpr {
            let elem = match self.kind(bty) {
                Kind::Array(e, _) | Kind::Slice(e) => Some(e),
                Kind::Adt(id, l) if self.cx.reader.std().is_lang(id, "list") => {
                    match self.tys.list(l) {
                        [e] => Some(*e),
                        _ => None,
                    }
                }
                _ => None,
            };
            if let Some(e) = elem
                && self.cx.reader.std().lang_item("list.get").is_some()
            {
                let nat = self.mk(Kind::Nat);
                let exp = Exp {
                    ty: nat,
                    why: self.why(
                        base.span(),
                        Reason::Said("an index in logical code is a `Nat`"),
                    ),
                };
                self.check(idx, Some(&exp));
                return e;
            }
        }
        match self.kind(bty) {
            Kind::Array(e, _) | Kind::Slice(e) => {
                if idx.kind() == K::RangeExpr {
                    let usize_ty = self.mk(Kind::Int(IntTy::Usize));
                    let expect = Exp {
                        ty: usize_ty,
                        why: None,
                    };
                    for end in exprs(idx) {
                        self.check(end, Some(&expect));
                    }
                    return self.mk(Kind::Slice(e));
                }
                let usize_ty = self.mk(Kind::Int(IntTy::Usize));
                let exp = Exp {
                    ty: usize_ty,
                    why: self.why(
                        base.span(),
                        Reason::Said("an index of an array is a `usize`"),
                    ),
                };
                self.check(idx, Some(&exp));
                e
            }
            base_kind => {
                self.absorb(bty);
                // a range index is a form of the index operation, not a
                // `Range` value (`ops.range`)
                let parts = if idx.kind() == K::RangeExpr {
                    exprs(idx)
                } else {
                    vec![idx]
                };
                for e in parts {
                    let t = self.check(e, None);
                    self.absorb(t);
                }
                // an error in the base makes the element an error
                if matches!(base_kind, Kind::Error) {
                    self.error_ty()
                } else {
                    self.unknown()
                }
            }
        }
    }

    // ---- operators -------------------------------------------------------

    /// The operator of a binary or assignment expression, as written.
    fn operator(&self, n: Node<'r>) -> (String, Span) {
        let toks: Vec<Node<'r>> = n.children().filter(|c| c.is_token()).collect();
        match (toks.first(), toks.last()) {
            (Some(a), Some(b)) => {
                let span = Span::new(a.span().start, b.span().end);
                (
                    self.text[span.start as usize..span.end as usize].to_string(),
                    span,
                )
            }
            _ => (String::new(), n.span()),
        }
    }

    fn numeric(&self, t: Ty, ints_only: bool) -> bool {
        match self.kind(t) {
            // a generic parameter's bounds are not checked yet
            Kind::Int(_) | Kind::Unknown | Kind::Error | Kind::Never | Kind::Param(_) => true,
            Kind::Float(_) => !ints_only,
            Kind::Var(i) => match self.vars[i as usize].kind {
                VarKind::Int => true,
                VarKind::Float => !ints_only,
                // nothing is known of it yet
                VarKind::Any => true,
            },
            _ => false,
        }
    }

    fn comparison_impl(
        &mut self,
        adt: ItemId,
        actual: Ty,
        interface: &str,
        component_rule: bool,
        selected: &mut Vec<ImplId>,
    ) -> Option<ImplId> {
        let actual = self.zonk(actual);
        let sigs = self.cx.sigs;
        let world = &self.cx.reader.resolved().world;
        sigs.impls_of
            .get(&adt)
            .into_iter()
            .flatten()
            .copied()
            .find(|id| {
                let implementation = &sigs.impls[id.0 as usize];
                let Some((Def::Item(tr), _)) = &implementation.interface else {
                    return false;
                };
                if !world.is_std_item(*tr, "cmp", interface) {
                    return false;
                }
                // T1/T2 specify component-wise availability for the two std enums.
                if component_rule {
                    let matches = crate::coherence::receiver_may_match(
                        sigs,
                        &self.tys,
                        implementation.self_ty,
                        actual,
                    );
                    if matches && self.cx.locals {
                        selected.push(*id);
                    }
                    return matches;
                }
                let Ok(Some(arguments)) = crate::queries::comparison_arguments(
                    &self.cx.reader,
                    sigs,
                    &mut self.tys,
                    &self.f,
                    implementation,
                    actual,
                ) else {
                    return false;
                };
                let mut required = Vec::new();
                let mut prerequisites = Vec::new();
                for bound in &implementation.bounds {
                    let goal = TraitApplication {
                        interface: bound.interface,
                        receiver: self.tys.subst(bound.receiver, &arguments),
                        arguments: bound
                            .arguments
                            .iter()
                            .map(|t| self.tys.subst(*t, &arguments))
                            .collect(),
                    };
                    if self.available_method_bounds(goal.receiver).contains(&goal) {
                        continue;
                    }
                    // Inline bounds apply to an ordinary parameter matched inside
                    // the nominal receiver. Recursing on it inspects a proper subterm.
                    if let Some(name) = ["Eq", "PartialEq", "Ord", "PartialOrd"]
                        .into_iter()
                        .find(|name| world.is_std_item(goal.interface, "cmp", name))
                    {
                        if !goal.arguments.is_empty()
                            || !self.comparable_as(goal.receiver, &[name], &mut prerequisites)
                        {
                            return false;
                        }
                    } else {
                        required.push(goal);
                    }
                }
                let Ok(crate::queries::CallEvidence::Satisfied(dictionaries, _)) =
                    crate::queries::parameter_requirements(
                        &self.cx.reader,
                        sigs,
                        &self.tys,
                        &self.f,
                        (implementation.file, &implementation.generics),
                        &arguments,
                        &required,
                    )
                else {
                    return false;
                };
                if self.cx.locals {
                    retain_implementations(
                        selected,
                        prerequisites.into_iter().chain(dictionaries).chain([*id]),
                    );
                }
                true
            })
    }

    fn nominal_comparison(
        &mut self,
        id: ItemId,
        args: List,
        actual: Ty,
        interfaces: &[&str],
        selected: &mut Vec<ImplId>,
    ) -> Option<ImplId> {
        let world = &self.cx.reader.resolved().world;
        let standard_aggregate =
            world.is_std_item(id, "option", "Option") || world.is_std_item(id, "result", "Result");
        if standard_aggregate
            && !(0..self.tys.list(args).len())
                .all(|i| self.comparable_as(self.tys.at(args, i), interfaces, selected))
        {
            return None;
        }
        interfaces.iter().find_map(|interface| {
            self.comparison_impl(id, actual, interface, standard_aggregate, selected)
        })
    }

    fn comparable(
        &mut self,
        t: Ty,
        ordered: bool,
        selected: &mut Vec<ImplId>,
    ) -> (bool, Option<ImplId>) {
        let interfaces = if ordered {
            ["PartialOrd", "Ord"]
        } else {
            ["PartialEq", "Eq"]
        };
        match self.kind(t) {
            Kind::Adt(id, args) => {
                let implementation = self.nominal_comparison(id, args, t, &interfaces, selected);
                (implementation.is_some(), implementation)
            }
            // a tuple compares through std's implementation for its arity
            // (`gen.std.tuple-impl`), once its components compare
            Kind::Tuple(_) => {
                if !self.comparable_as(t, &interfaces, selected) {
                    return (false, None);
                }
                (true, self.tuple_comparison(t, &interfaces, selected))
            }
            _ => (self.comparable_as(t, &interfaces, selected), None),
        }
    }

    /// std's implementation of one of `interfaces` for the tuple `actual`
    /// (`gen.std.tuple-impl`). `None` where std declares none, as a test
    /// world without std does not.
    fn tuple_comparison(
        &mut self,
        actual: Ty,
        interfaces: &[&str],
        selected: &mut Vec<ImplId>,
    ) -> Option<ImplId> {
        let actual = self.zonk(actual);
        let sigs = self.cx.sigs;
        let world = &self.cx.reader.resolved().world;
        for interface in interfaces {
            let Some(candidates) = world
                .std_item("cmp", interface)
                .and_then(|tr| sigs.impls_of_trait.get(&tr))
            else {
                continue;
            };
            for &id in candidates {
                let head = sigs.impls[id.0 as usize].self_ty;
                // the arity exactly, so an erroneous component cannot pick
                // another arity's implementation
                let same_arity = match (self.kind(head), self.kind(actual)) {
                    (Kind::Tuple(h), Kind::Tuple(a)) => {
                        self.tys.list(h).len() == self.tys.list(a).len()
                    }
                    _ => false,
                };
                if same_arity && crate::coherence::receiver_may_match(sigs, &self.tys, head, actual)
                {
                    if self.cx.locals {
                        selected.push(id);
                    }
                    return Some(id);
                }
            }
        }
        None
    }

    fn comparable_as(&mut self, t: Ty, interfaces: &[&str], selected: &mut Vec<ImplId>) -> bool {
        match self.kind(t) {
            Kind::Int(_) | Kind::Char | Kind::Bool => true,
            Kind::Float(_) => interfaces
                .iter()
                .any(|n| matches!(*n, "PartialEq" | "PartialOrd")),
            Kind::Str => interfaces.iter().any(|n| matches!(*n, "PartialEq" | "Eq")),
            Kind::Unknown | Kind::Error | Kind::Never | Kind::Var(_) => true,
            Kind::Std(Std::Ptr, _) => true,
            Kind::Std(_, _) => false,
            Kind::Param(_) | Kind::Associated(..) => {
                let bounds = self.available_method_bounds(t);
                let world = &self.cx.reader.resolved().world;
                bounds.iter().any(|b| {
                    interfaces
                        .iter()
                        .any(|n| world.is_std_item(b.interface, "cmp", n))
                })
            }
            // logical values are compared in the logic, not at run time
            Kind::ConstLen(_) | Kind::ScopedIndex(..) | Kind::LocalIndex(..) => false,
            Kind::Nat | Kind::LogicInt | Kind::Prop | Kind::Proof | Kind::Arrow(..) => false,
            // function pointers are not compared (`fn.pointer.limits`)
            Kind::FnPtr(..) | Kind::Lent(..) => false,
            // a trait value implements no comparison (`gen.any.no-impl`)
            Kind::Any(..)
            | Kind::Hidden(..)
            | Kind::HiddenValue(_)
            | Kind::Trait(..)
            | Kind::Equal(..)
            | Kind::BoundVar(..) => false,
            // std ships tuple comparisons for `()` and 1 to 12 components
            // only (gen.std.tuple-impl).
            Kind::Tuple(l) => {
                let len = self.tys.list(l).len();
                len <= MAX_COMPARABLE_TUPLE
                    && (0..len).all(|i| self.comparable_as(self.tys.at(l, i), interfaces, selected))
            }
            Kind::Adt(id, args) => self
                .nominal_comparison(id, args, t, interfaces, selected)
                .is_some(),
            Kind::Array(t, _) | Kind::Slice(t) => self.comparable_as(t, interfaces, selected),
        }
    }

    /// A component can support the syntax through the primitive rule, but
    /// a nominal method that calls its dictionary needs the ordinary impl.
    fn retain_comparison_dependencies(
        &self,
        member: FnId,
        receiver: Ty,
        implementations: &mut Vec<ImplId>,
    ) {
        let f = &self.cx.sigs.fns[member.0 as usize];
        let application = TraitApplication {
            interface: f.trait_owner.expect("comparison trait member"),
            receiver,
            arguments: vec![],
        };
        if let Ok(crate::queries::CallEvidence::Satisfied(selected, _)) =
            crate::queries::call_requirements(
                &self.cx.reader,
                self.cx.sigs,
                &self.tys,
                &self.f,
                f,
                &[receiver],
                &[application],
            )
        {
            retain_implementations(implementations, selected);
        }
    }

    fn nominal_comparison_member(
        &self,
        implementation: ImplId,
        interface: &str,
        name: &str,
    ) -> Option<FnId> {
        let sigs = self.cx.sigs;
        let header = &sigs.impls[implementation.0 as usize];
        let Some((Def::Item(trait_id), _)) = header.interface else {
            return None;
        };
        if !self
            .cx
            .reader
            .resolved()
            .world
            .is_std_item(trait_id, "cmp", interface)
            || !header.interface_args.as_ref().is_some_and(Vec::is_empty)
        {
            return None;
        }
        sigs.traits
            .get(&trait_id)?
            .methods
            .iter()
            .copied()
            .find(|id| {
                let f = &sigs.fns[id.0 as usize];
                f.name == name && f.generics.len() == 1
            })
    }

    fn bounded_comparison_member(&mut self, ty: Ty, interface: &str, name: &str) -> Option<FnId> {
        if !matches!(self.kind(ty), Kind::Param(_) | Kind::Associated(..)) {
            return None;
        }
        let world = self.cx.reader.std();
        self.bound_methods(ty, name)
            .into_iter()
            .find(|(id, bound)| {
                bound.arguments.is_empty()
                    && world.is_std_item(bound.interface, "cmp", interface)
                    && self.cx.sigs.fns[id.0 as usize].generics.len() == 1
            })
            .map(|(id, _)| id)
    }

    fn no_operator(&mut self, op: &str, span: Span, t: Ty, what: &str) {
        let shown = self.show(t);
        let mut d = Diagnostic::new(
            codes::NO_OPERATOR,
            format!("`{op}` is not defined for `{shown}`"),
            span,
            format!("`{op}` on `{shown}`"),
        )
        .note(what.to_string());
        if let Kind::Adt(id, _) = self.kind(t)
            && matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=")
        {
            let iface = if matches!(op, "==" | "!=") {
                "PartialEq"
            } else {
                "PartialOrd"
            };
            let name = &self.cx.sigs.adts[&id].name;
            let world = &self.cx.reader.resolved().world;
            if world.is_std_item(id, "option", "Option")
                || world.is_std_item(id, "result", "Result")
            {
                d = d.help(format!(
                    "each component type of `{shown}` must support `{iface}`"
                ));
            } else {
                d = d.help(format!("implement `{iface}` for `{name}`"));
            }
        }
        self.report(d);
    }

    fn binary(&mut self, n: Node<'r>) -> Ty {
        let parts = exprs(n);
        let (Some(l), Some(r)) = (parts.first().copied(), parts.get(1).copied()) else {
            return self.unknown();
        };
        let (op, span) = self.operator(n);
        if self.logic {
            self.logic_binary(n, l, r, &op, span)
        } else {
            self.runtime_binary(n, l, r, &op, span)
        }
    }

    fn runtime_binary(
        &mut self,
        n: Node<'r>,
        l: Node<'r>,
        r: Node<'r>,
        op: &str,
        span: Span,
    ) -> Ty {
        let op = op.to_owned();
        match op.as_str() {
            "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>" => {
                let lt = self.check(l, None);
                if self.operands(&op, span, (l.span(), "the other operand"), lt, r) {
                    // the difference of two naturals can be negative
                    if op == "-" && self.kind(lt) == Kind::Nat {
                        self.mk(Kind::LogicInt)
                    } else {
                        lt
                    }
                } else {
                    self.error_ty()
                }
            }
            "&&" | "||" => {
                let b = self.bool();
                let exp = Exp {
                    ty: b,
                    why: self.why(
                        span,
                        Reason::Said(if op == "&&" {
                            "`&&` joins two `bool`s"
                        } else {
                            "`||` joins two `bool`s"
                        }),
                    ),
                };
                self.check(l, Some(&exp));
                self.check(r, Some(&exp));
                b
            }
            "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                let lt = self.check(l, None);
                let exp = Exp {
                    ty: lt,
                    why: self.why(l.span(), Reason::Said("the other operand")),
                };
                self.check(r, Some(&exp));
                self.comparisons.push((n.index(), n.index(), span, lt));
                self.bool()
            }
            "===" | "!==" | "==>" | "<==>" => {
                self.report(
                    Diagnostic::new(
                        codes::LOGICAL_IN_RUNTIME,
                        format!("`{op}` is an operator of the logic, not of runtime code"),
                        span,
                        "in runtime code",
                    )
                    .note("`===`, `!==`, `==>` and `<==>` are written in contracts and proofs; at run time, `==` compares values")
                    .help(match op.as_str() {
                        "===" => "write `==`",
                        "!==" => "write `!=`",
                        _ => "write the condition with `&&`, `||` and `!`",
                    }),
                );
                for e in [l, r] {
                    let t = self.check(e, None);
                    self.absorb(t);
                }
                self.error_ty()
            }
            _ => {
                for e in [l, r] {
                    let t = self.check(e, None);
                    self.absorb(t);
                }
                self.unknown()
            }
        }
    }

    fn prefix(&mut self, n: Node<'r>) -> Ty {
        let Some(e) = first_expr(n) else {
            return self.unknown();
        };
        let op = n
            .children()
            .find(|c| c.is_token())
            .map_or(K::Error, |t| t.kind());
        let span = n.children().next().map_or(n.span(), |t| t.span());
        if self.logic {
            match op {
                K::Bang => {
                    let t = self.check(e, None);
                    // on an `Int`, `!` is its complement (`ops.trait.logic`)
                    if let Some(number) = self.number(t) {
                        if self.kind(number) == Kind::Nat {
                            self.no_operator(
                                "!",
                                span,
                                t,
                                "in logical code, `!` negates a proposition and complements an `Int`; a `Nat` has no complement",
                            );
                            return self.error_ty();
                        }
                        let int = self.mk(Kind::LogicInt);
                        if matches!(self.kind(number), Kind::Var(_)) {
                            self.unify(number, int);
                        }
                        return int;
                    }
                    // on any other logical type, its trait's member
                    if !matches!(
                        self.kind(t),
                        Kind::Prop | Kind::Bool | Kind::Var(_) | Kind::Unknown | Kind::Error
                    ) && let Some(t) = self.logic_member(n, "logic.complement", &[t])
                    {
                        return t;
                    }
                    if self.model_pending(t) {
                        return self.unknown();
                    }
                    // on a `bool`, `!` is its negation, a `bool`
                    if self.kind(t) == Kind::Bool {
                        return t;
                    }
                    let prop = self.mk(Kind::Prop);
                    let exp = Exp {
                        ty: prop,
                        why: self.why(span, Reason::Said("`!` negates a proposition")),
                    };
                    self.expect(e, t, Some(&exp));
                    return prop;
                }
                // a negative literal is one value, an `Int` unless fixed
                K::Minus if e.kind() == K::Lit && e.child(K::Int).is_some() => {}
                K::Minus => {
                    let t = self.check(e, None);
                    if matches!(self.kind(t), Kind::Unknown | Kind::Error) {
                        return t;
                    }
                    // on any other logical type, its trait's member
                    // (`ops.trait.logic`)
                    if self.number(t).is_none()
                        && let Some(t) = self.logic_member(n, "logic.negation", &[t])
                    {
                        return t;
                    }
                    if self.model_pending(t) {
                        return self.unknown();
                    }
                    let Some(number) = self.number(t) else {
                        self.no_operator(
                            "-",
                            span,
                            t,
                            "in logical code, negation is defined on numbers",
                        );
                        return self.error_ty();
                    };
                    let int = self.mk(Kind::LogicInt);
                    if matches!(self.kind(number), Kind::Var(_)) {
                        self.unify(number, int);
                    }
                    return int;
                }
                _ => {}
            }
        }
        match op {
            K::Minus => {
                // a negative literal is one value
                if e.kind() == K::Lit
                    && let Some(tok) = e.child(K::Int)
                {
                    return self.int_lit(tok, Some((span, n.span())));
                }
                let t = self.check(e, None);
                if !self.numeric(t, false) && self.kind(t) != Kind::LogicInt {
                    self.no_operator(
                        "-",
                        span,
                        t,
                        "negation is defined on signed integers and floats",
                    );
                    return self.error_ty();
                }
                self.negations.push((span, t));
                t
            }
            K::Bang => {
                let t = self.check(e, None);
                match self.kind(t) {
                    Kind::Bool
                    | Kind::Int(_)
                    | Kind::Param(_)
                    | Kind::Unknown
                    | Kind::Error
                    | Kind::Never => t,
                    Kind::Var(i) if self.vars[i as usize].kind != VarKind::Float => t,
                    _ => {
                        self.no_operator(
                            "!",
                            span,
                            t,
                            "`!` is defined on `bool`, and on integers bit by bit",
                        );
                        self.error_ty()
                    }
                }
            }
            // `*r`: through `Deref`, which is the library's
            // (`ops.deref`); a built-in type implements none
            _ => {
                let t = self.check(e, None);
                if matches!(
                    self.kind(t),
                    Kind::Int(_)
                        | Kind::Float(_)
                        | Kind::Bool
                        | Kind::Char
                        | Kind::Str
                        | Kind::Tuple(_)
                        | Kind::Array(..)
                        | Kind::Slice(_)
                ) {
                    self.no_operator(
                        "*",
                        span,
                        t,
                        "`*` reads through a type that implements `Deref`; a parameter or local taken by `&` or `&mut` is itself the place, written by its name",
                    );
                    return self.error_ty();
                }
                self.absorb(t);
                self.unknown()
            }
        }
    }

    fn cast(&mut self, n: Node<'r>) -> Ty {
        let e = first_expr(n);
        let target = n.children().find(|c| crate::items::is_type_node(c.kind()));
        let to = match target {
            Some(t) => self.lower(t),
            None => self.unknown(),
        };
        let Some(e) = e else { return to };
        let from = self.check(e, None);
        let ok = |s: &Self, t: Ty| {
            matches!(s.kind(t), Kind::Int(_) | Kind::Unknown | Kind::Error)
                || matches!(s.kind(t), Kind::Var(i) if s.vars[i as usize].kind == VarKind::Int)
        };
        let char_to_u32 = self.kind(from) == Kind::Char && self.kind(to) == Kind::Int(IntTy::U32);
        if !char_to_u32 && (!ok(self, from) || !ok(self, to)) {
            let (a, b) = (self.show(from), self.show(to));
            self.report(
                Diagnostic::new(
                    codes::NO_OPERATOR,
                    format!("`as` does not convert `{a}` to `{b}`"),
                    n.span(),
                    "not an admitted conversion pair",
                )
                .note("`as` converts between integer types, or from `char` to `u32`; other conversions use explicit functions"),
            );
            return to;
        }
        // a number written under `as` takes the type it is converted to, as
        // in Rust; any other is converted from the type it has
        let literal = e.kind() == K::Lit
            || (e.kind() == K::PrefixExpr
                && e.child(K::Minus).is_some()
                && first_expr(e).is_some_and(|i| i.kind() == K::Lit));
        if literal
            && let Kind::Var(i) = self.kind(from)
            && self.vars[i as usize].kind == VarKind::Int
        {
            self.unify(from, to);
        }
        to
    }

    fn assign(&mut self, n: Node<'r>) -> Ty {
        let parts = exprs(n);
        let (Some(l), Some(r)) = (parts.first().copied(), parts.get(1).copied()) else {
            return self.unit();
        };
        let (op, span) = self.operator(n);
        if !self.is_place(l) {
            let mut d = Diagnostic::new(
                codes::NOT_A_PLACE,
                "only a place can be assigned",
                l.span(),
                "not a place",
            );
            d = match self.called(l) {
                Some(f) => {
                    let d = d.note(format!(
                        "`{}` returns a value; a call is a place only if the function returns by `&mut`",
                        f.name
                    ));
                    let at = f.ret_span.unwrap_or(f.name_span);
                    self.point(d, f.file, at, "returned by value".to_string())
                }
                None => d.note("a place is a local, a field of a place, an element of one, or what an accessor yields"),
            };
            self.report(d);
            let t = self.check(r, None);
            self.absorb(t);
            return self.unit();
        }
        let lt = self.check(l, None);
        self.require_mutable(l, "assigned");
        if op == "=" {
            let exp = Exp {
                ty: lt,
                why: self.why(l.span(), Reason::Said("the place assigned")),
            };
            let assigned = self.check(r, Some(&exp));
            if !self.lending_blocks.is_empty() {
                let mut root = l;
                while matches!(root.kind(), K::FieldExpr | K::ParenExpr | K::IndexExpr)
                    && let Some(base) = first_expr(root)
                {
                    root = base;
                }
                if root.kind() == K::PathExpr
                    && let Some(Def::Local(local)) = last_segment(root)
                        .and_then(|token| self.cx.reader.def(self.file, token.index()))
                {
                    let destination = self.cx.reader.node(self.file, local.decl).span().start;
                    self.reject_escaping_index(assigned, destination, false, r.span());
                }
            }
        } else {
            // `a op= b` is defined where `a op b` is
            self.operands(&op, span, (l.span(), "the place assigned"), lt, r);
        }
        self.unit()
    }

    /// The right operand of a binary operator, or of the compound assignment
    /// written with it, whose left operand is `lt`; and whether the operator
    /// is defined on `lt` (`ops.int.bits`). An error is reported if not.
    /// `left`: where the left operand is, and what to call it.
    fn operands(
        &mut self,
        op: &str,
        span: Span,
        left: (Span, &'static str),
        lt: Ty,
        r: Node<'r>,
    ) -> bool {
        let base = op.strip_suffix('=').unwrap_or(op);
        let shift = matches!(base, "<<" | ">>");
        if shift {
            // An unconstrained literal defaults to u32. A typed count
            // retains its full width, including usize (ops.int.bits).
            let count = self.check(r, None);
            let count = self.resolved_type(count);
            if !matches!(self.kind(count), Kind::Int(i) if !i.signed()) {
                let exp = Exp {
                    ty: self.mk(Kind::Int(IntTy::U32)),
                    why: self.why(span, Reason::Said("a shift amount must be unsigned")),
                };
                self.expect(r, count, Some(&exp));
            }
        } else {
            let exp = Exp {
                ty: lt,
                why: self.why(left.0, Reason::Said(left.1)),
            };
            self.check(r, Some(&exp));
        }
        let (defined, what) = match base {
            "+" | "-" | "*" if matches!(self.kind(lt), Kind::Nat | Kind::LogicInt) => (true, ""),
            "+" | "-" | "*" | "/" | "%" if matches!(self.kind(lt), Kind::Nat | Kind::LogicInt) => (
                false,
                "on `Nat` and `Int`, the logic defines `+`, `-` and `*`",
            ),
            "+" | "-" | "*" | "/" | "%" => (
                self.numeric(lt, false),
                "the arithmetic operators are defined on integers and floats of one type",
            ),
            "&" | "|" | "^" => (
                self.numeric(lt, true) || matches!(self.kind(lt), Kind::Bool),
                "`&`, `|` and `^` are defined on integers of one type, and on `bool`",
            ),
            _ => (
                self.numeric(lt, true),
                "`<<` and `>>` shift an integer by an unsigned count",
            ),
        };
        if !defined {
            self.no_operator(op, span, lt, what);
        }
        defined
    }

    fn struct_expr(&mut self, n: Node<'r>) -> Ty {
        let expected = self.model_expected.take();
        let Some(path) = n.child(K::PathExpr) else {
            return self.unknown();
        };
        let inits: Vec<Node<'r>> = n.children().filter(|c| c.kind() == K::FieldInit).collect();
        let names = segments(path);
        let Some(last) = names.last().copied() else {
            return self.unknown();
        };
        let def = self.cx.reader.def(self.file, last.index());
        let adt_id = match def {
            Some(Def::Item(id)) => self.cx.sigs.adts.get(&id).map(|_| id),
            Some(Def::SelfType) => self.f.owner.and_then(|o| {
                match self.tys.kind(self.cx.sigs.impls[o.0 as usize].self_ty) {
                    Kind::Adt(id, _) => Some(id),
                    _ => None,
                }
            }),
            _ => None,
        };
        let Some(id) = adt_id else {
            for i in &inits {
                self.field_init(*i, None);
            }
            return match def {
                Some(Def::Unresolved) => self.error_ty(),
                _ => self.unknown(),
            };
        };
        let adt = &self.cx.sigs.adts[&id];
        if adt.kind != AdtKind::Struct {
            let name = adt.name.clone();
            self.report(Diagnostic::new(
                codes::NOT_A_VALUE,
                format!("`{name}` is not a struct; only a struct is built with `{{ .. }}`"),
                last.span(),
                format!(
                    "an {}",
                    if adt.kind == AdtKind::Enum {
                        "enum"
                    } else {
                        "union"
                    }
                ),
            ));
            for i in &inits {
                self.field_init(*i, None);
            }
            return self.error_ty();
        }
        let (args, model) = self.adt_arguments(id, expected);
        let adt = &self.cx.sigs.adts[&id];
        let mut given: Vec<(String, Span)> = Vec::new();
        for init in &inits {
            let Some(name_tok) = init.child(K::Ident) else {
                continue;
            };
            let name = name_tok.text(self.text).to_string();
            if let Some((_, first)) = given.iter().find(|(g, _)| *g == name) {
                let first = *first;
                self.report(
                    Diagnostic::new(
                        codes::STRUCT_FIELDS,
                        format!("the field `{name}` is given twice"),
                        name_tok.span(),
                        "given again",
                    )
                    .also(first, "given first"),
                );
                self.field_init(*init, None);
                continue;
            }
            given.push((name.clone(), name_tok.span()));
            match adt.fields.iter().position(|f| f.name == name) {
                Some(i) => {
                    if !self.visible(adt.fields[i].vis, adt.file) {
                        self.field_not_visible(name_tok, adt, i);
                    }
                    // Logical records still check each value against its
                    // field type (types.struct.literal). Absorbing a
                    // numeral here loses its logical Nat or Int type.
                    if adt.fields[i].logical
                        && !adt.logical
                        && !self.cx.sigs.has_permission_indices(adt.item)
                        && !matches!(
                            self.tys.kind(adt.fields[i].ty),
                            Kind::Std(Std::Alive, _) | Kind::Proof
                        )
                    {
                        self.field_init(*init, None);
                        continue;
                    }
                    let mut ty = self.tys.subst(adt.fields[i].ty, &args);
                    if let Some(view) = model {
                        ty = self.part_model(view, ty);
                    }
                    let exp = Exp {
                        ty,
                        why: Some(Why {
                            file: adt.file,
                            span: adt.fields[i].span,
                            reason: Reason::Field(&adt.fields[i].name),
                        }),
                    };
                    self.field_init(*init, Some(&exp));
                }
                None => {
                    let names: Vec<String> =
                        adt.fields.iter().map(|f| format!("`{}`", f.name)).collect();
                    self.report(
                        Diagnostic::new(
                            codes::STRUCT_FIELDS,
                            format!("`{}` has no field `{name}`", adt.name),
                            name_tok.span(),
                            "not a field",
                        )
                        .note(format!("its fields are {}", names.join(", "))),
                    );
                    self.field_init(*init, None);
                }
            }
        }
        // Every field is explicit, including proofs, permissions and witnesses.
        let missing: Vec<&str> = adt
            .fields
            .iter()
            .filter(|f| !given.iter().any(|(g, _)| *g == f.name))
            .map(|f| f.name.as_str())
            .collect();
        if !missing.is_empty() {
            let list: Vec<String> = missing.iter().map(|m| format!("`{m}`")).collect();
            self.report(Diagnostic::new(
                codes::STRUCT_FIELDS,
                format!(
                    "`{}` is built without {} {}",
                    adt.name,
                    if missing.len() == 1 {
                        "its field"
                    } else {
                        "its fields"
                    },
                    list.join(", ")
                ),
                path.span(),
                format!(
                    "{} missing",
                    if missing.len() == 1 {
                        "a field"
                    } else {
                        "fields"
                    }
                ),
            ));
        }
        if model.is_some()
            && let Some(t) = expected
        {
            return t;
        }
        let l = self.tys.mk_list(&args);
        self.mk(Kind::Adt(id, l))
    }

    /// `Name(e, ..)`: a tuple struct built by position
    /// (`types.struct.tuple.literal`).
    /// Whether the callee path names a trait value type's constructor
    /// (`gen.any.construct`): `Any<..>`, an alias of a trait value type,
    /// or bare `Any`, which takes the expected trait value type. `None`
    /// inside for bare `Any` with none expected.
    fn constructed(
        &mut self,
        callee: Node<'r>,
        def: Option<Def>,
        expected: Option<Ty>,
    ) -> Option<Option<Ty>> {
        match def {
            Some(Def::Builtin(i)) if is_any_builtin(i) => {
                if crate::items::last_args(callee).is_some() {
                    Some(Some(self.type_lowerer().path(callee)))
                } else {
                    Some(expected)
                }
            }
            Some(Def::Item(id)) if self.trait_value_alias(id, 0) => {
                Some(Some(self.type_lowerer().path(callee)))
            }
            _ => None,
        }
    }

    /// Whether the alias `id` stands for a trait value type, through
    /// other aliases.
    fn trait_value_alias(&self, id: ItemId, depth: u32) -> bool {
        let Some(&(file, node)) = self.cx.sigs.aliases.get(&id) else {
            return false;
        };
        let decl = self.cx.reader.node(file, node);
        let Some(target) = decl.children().find(|c| {
            !c.is_token() && !matches!(c.kind(), K::Generics | K::Vis | K::Attr | K::Bounds)
        }) else {
            return false;
        };
        if target.kind() != K::PathType || depth > 32 {
            return false;
        }
        match crate::items::last_segment(target).and_then(|t| self.cx.reader.def(file, t.index())) {
            Some(Def::Builtin(i)) => is_any_builtin(i),
            Some(Def::Item(next)) => self.trait_value_alias(next, depth + 1),
            _ => false,
        }
    }

    /// A trait value built from one argument (`gen.any.construct`): the
    /// argument is checked against the body with a witness still to be
    /// found for each binder; the witnesses are checked against the
    /// bounds when the body's types are known (`any_witnesses`).
    fn construct_any(
        &mut self,
        n: Node<'r>,
        callee: Node<'r>,
        any: Option<Ty>,
        args: &[Node<'r>],
    ) -> Ty {
        let Some(any) = any else {
            self.report(
                Diagnostic::new(
                    codes::TRAIT_VALUE_TYPE,
                    "`Any(..)` needs an expected trait value type",
                    callee.span(),
                    "which trait value type is not known here",
                )
                .note("bare `Any` builds the trait value type expected where it is written: by a type annotation, a declaration, a parameter or a function's result")
                .help("write the type: `Any<|S: B| -> Body>(..)`, or annotate the binding"),
            );
            self.unchecked_args(args);
            return self.error_ty();
        };
        let any = self.resolved_type(any);
        let Kind::Any(binders, body) = self.kind(any) else {
            // a malformed type was reported where it is written
            self.unchecked_args(args);
            return self.error_ty();
        };
        if args.len() != 1 {
            let given = args.len();
            self.report(Diagnostic::new(
                codes::WRONG_COUNT,
                format!(
                    "a trait value is built from one value, and {given} {} given",
                    if given == 1 { "is" } else { "are" }
                ),
                n.child(K::Args).map_or(n.span(), |a| a.span()),
                format!("{given} given"),
            ));
            self.unchecked_args(args);
            return any;
        }
        let witnesses: Vec<Ty> = (0..self.tys.list(binders).len())
            .map(|_| self.fresh(VarKind::Any))
            .collect();
        let body = crate::items::instantiate(&mut self.tys, body, &witnesses, 0);
        let exp = Exp {
            ty: body,
            why: None,
        };
        self.check(args[0], Some(&exp));
        self.constructions.push((n.index(), any, witnesses));
        any
    }

    /// Each trait value built in the body, its witnesses against the
    /// binders' bounds where it is built (`gen.any.construct`): the
    /// traits with their arguments, the associated types the bound fixes,
    /// `Copy`, and `Discard` unless the bound has `?Discard`.
    fn any_witnesses(&mut self) {
        for (node, any, witnesses) in std::mem::take(&mut self.constructions) {
            let span = self.cx.reader.node(self.file, node).span();
            let witnesses: Vec<Ty> = witnesses.iter().map(|w| self.final_type(*w)).collect();
            let Kind::Any(binders, _) = self.kind(any) else {
                continue;
            };
            // an argument already reported, or a witness nothing fixed
            if witnesses
                .iter()
                .any(|w| matches!(self.kind(*w), Kind::Var(_) | Kind::Unknown | Kind::Error))
                || self.diags.iter().any(|(file, d)| {
                    *file == self.file
                        && !d.is_warning()
                        && d.primary.span.start >= span.start
                        && d.primary.span.start < span.end
                })
            {
                continue;
            }
            let hidden: Vec<Ty> = self.tys.list(binders).to_vec();
            let mut generics = Vec::with_capacity(hidden.len());
            let mut required = Vec::new();
            let mut equalities = Vec::new();
            for (i, &h) in hidden.iter().enumerate() {
                let name = binder_name(0, i as u32);
                let (entries, flags, logical) = match self.kind(h) {
                    Kind::Hidden(entries, flags) => (Some(entries), flags, false),
                    _ => (None, 0, true),
                };
                generics.push(crate::items::Generic {
                    decl: u32::MAX,
                    name,
                    kind: if logical {
                        crate::items::GenericKind::Logical
                    } else {
                        crate::items::GenericKind::Type
                    },
                    opaque_index: None,
                    maybe_linear: flags & HIDDEN_LINEAR != 0,
                    copy: flags & HIDDEN_COPY != 0,
                    logical: flags & HIDDEN_LOGICAL != 0,
                    bound_nodes: Vec::new(),
                    default: None,
                    in_contract: false,
                    closed: false,
                });
                let Some(entries) = entries else { continue };
                for e in self.tys.list(entries).to_vec() {
                    match self.kind(e) {
                        Kind::Trait(interface, args) => {
                            let arguments = self
                                .tys
                                .list(args)
                                .to_vec()
                                .into_iter()
                                .map(|t| crate::items::instantiate(&mut self.tys, t, &witnesses, 0))
                                .collect();
                            required.push((
                                i,
                                TraitApplication {
                                    interface,
                                    receiver: witnesses[i],
                                    arguments,
                                },
                            ));
                        }
                        Kind::Equal(projection, value) => {
                            let projection =
                                crate::items::instantiate(&mut self.tys, projection, &witnesses, 0);
                            let value =
                                crate::items::instantiate(&mut self.tys, value, &witnesses, 0);
                            equalities.push((i, projection, value));
                        }
                        _ => {}
                    }
                }
            }
            // what may be hidden at all comes first
            if self.closed_witnesses(span, any, binders, &witnesses) {
                continue;
            }
            let applications: Vec<TraitApplication> =
                required.iter().map(|(_, a)| a.clone()).collect();
            if let Ok(crate::queries::CallEvidence::Missing(missing)) =
                crate::queries::parameter_requirements(
                    &self.cx.reader,
                    self.cx.sigs,
                    &self.tys,
                    &self.f,
                    (self.file, &generics),
                    &witnesses,
                    &applications,
                )
            {
                self.missing_witness(span, any, &witnesses, &required, missing);
                continue;
            }
            for (i, projection, value) in equalities {
                let is = self.resolved_type(projection);
                if self.unify(is, value) {
                    continue;
                }
                let Kind::Associated(tr, member, _) = self.kind(projection) else {
                    continue;
                };
                let member = self
                    .cx
                    .sigs
                    .traits
                    .get(&tr)
                    .and_then(|t| t.associated.iter().find(|a| a.token == member))
                    .map_or_else(String::new, |a| a.name.clone());
                let (witness, is, wanted, shown) = (
                    self.show(witnesses[i]),
                    self.show(is),
                    self.show(value),
                    self.show(any),
                );
                let name = binder_name(0, i as u32);
                self.report(
                    Diagnostic::new(
                        codes::GENERIC_REQUIREMENT,
                        format!("`{member}` of `{witness}` is `{is}`, and the trait value type requires `{wanted}`"),
                        span,
                        format!("`{witness}` is hidden as `{name}`"),
                    )
                    .note(format!("`{shown}` hides a type whose `{member}` is `{wanted}`"))
                    .help("hide a type whose associated type is the one required"),
                );
            }
        }
    }

    /// The open names `t` mentions (`gen.any.closed`), each once, in the
    /// order met: a type parameter, `Self` of a trait or a const
    /// parameter not bounded `Closed` (`true`), or a logical parameter not
    /// bounded `Closed`, a scope's key or a logical local (`false`). A
    /// trait value type's own binders are not names of the context.
    fn open_names(&mut self, t: Ty, out: &mut Vec<(Ty, bool)>) {
        let t = self.final_type(t);
        let list = |s: &Self, l: List| s.tys.list(l).to_vec();
        match self.kind(t) {
            Kind::Param(i) => {
                let Some(g) = self.f.generics.get(i as usize) else {
                    return;
                };
                if !g.closed && !out.iter().any(|(n, _)| *n == t) {
                    out.push((t, g.kind != crate::items::GenericKind::Logical));
                }
            }
            Kind::ScopedIndex(..) | Kind::LocalIndex(..) => {
                if !out.iter().any(|(n, _)| *n == t) {
                    out.push((t, false));
                }
            }
            Kind::Tuple(l)
            | Kind::Adt(_, l)
            | Kind::Std(_, l)
            | Kind::Associated(_, _, l)
            | Kind::Hidden(l, _)
            | Kind::Trait(_, l) => {
                for p in list(self, l) {
                    self.open_names(p, out);
                }
            }
            Kind::Array(e, _) | Kind::Slice(e) | Kind::HiddenValue(e) | Kind::Lent(e, _) => {
                self.open_names(e, out)
            }
            Kind::Arrow(a, b) | Kind::Equal(a, b) => {
                self.open_names(a, out);
                self.open_names(b, out);
            }
            Kind::Any(l, b) | Kind::FnPtr(l, b, _) => {
                for p in list(self, l) {
                    self.open_names(p, out);
                }
                self.open_names(b, out);
            }
            _ => {}
        }
    }

    /// A logical name as the program writes it: a scope's key by the
    /// name its `using` gives it.
    fn index_name(&mut self, t: Ty) -> String {
        if let Kind::ScopedIndex(key, _) = self.kind(t)
            && let Some(decl) = self
                .named_scope_keys
                .iter()
                .find(|(_, (k, _))| *k == key)
                .map(|(d, _)| *d)
        {
            return self
                .cx
                .reader
                .node(self.file, decl)
                .text(self.text)
                .to_string();
        }
        self.show(t)
    }

    /// What a witness may hide (`gen.any.closed`, `gen.any.keys`): a type
    /// witness mentions no open type parameter, and every open logical
    /// name it mentions is mentioned by the trait value type; a logical
    /// witness is closed.
    fn closed_witnesses(&mut self, span: Span, any: Ty, binders: List, witnesses: &[Ty]) -> bool {
        let before = self.diags.len();
        let mut visible = Vec::new();
        self.open_names(any, &mut visible);
        let hidden: Vec<Ty> = self.tys.list(binders).to_vec();
        for (i, (&h, &w)) in hidden.iter().zip(witnesses).enumerate() {
            let name = binder_name(0, i as u32);
            // a type a destructure introduced, hidden again
            if let Some(o) = self.opened_as(w) {
                self.rehidden(span, &visible, h, o, &name);
                continue;
            }
            let mut open = Vec::new();
            self.open_names(w, &mut open);
            if matches!(self.kind(h), Kind::HiddenValue(_)) {
                if !open.is_empty() {
                    let shown = self.index_name(w);
                    self.report(
                        Diagnostic::new(
                            codes::GENERIC_REQUIREMENT,
                            format!("`{shown}` is not closed, so it cannot be hidden"),
                            span,
                            format!("`{shown}` is hidden as `{name}`"),
                        )
                        .note("a trait value may hide a logical value only when it names nothing of the context it is built in")
                        .help("hide a value that mentions no parameter or key of this context, or keep it in the trait value type"),
                    );
                }
                continue;
            }
            if let Some(&(p, _)) = open.iter().find(|(_, ty)| *ty) {
                let (shown, param) = (self.show(w), self.show(p));
                let help = if param == "Self" {
                    "build the trait value in an implementation, where `Self` is the implementing type".to_string()
                } else {
                    format!(
                        "bound `{param}` by `Closed`, so that each caller gives a type that names nothing of its context"
                    )
                };
                self.report(
                    Diagnostic::new(
                        codes::GENERIC_REQUIREMENT,
                        format!("`{shown}` is not `Closed`"),
                        span,
                        format!("`{shown}` is hidden as `{name}`"),
                    )
                    .note(format!("`{shown}` mentions `{param}`, which stands for a type the caller chooses; a trait value hides only closed types"))
                    .help(help),
                );
                continue;
            }
            for (k, _) in open {
                if visible.contains(&(k, false)) {
                    continue;
                }
                let (shown, key, any_shown) = (self.show(w), self.index_name(k), self.show(any));
                self.report(
                    Diagnostic::new(
                        codes::GENERIC_REQUIREMENT,
                        format!("`{shown}` mentions `{key}`, which the trait value type does not"),
                        span,
                        format!("`{shown}` is hidden as `{name}`"),
                    )
                    .note(format!("hiding `{shown}` in `{any_shown}` would hide `{key}`, so its scope could not be checked"))
                    .help(format!("name `{key}` in the trait value type, for example through an associated type such as `Needs = Alive({key})`")),
                );
                break;
            }
        }
        self.diags.len() > before
    }

    /// Each argument for a parameter bounded `Closed` mentions no open
    /// name (`gen.any.closed`).
    fn closed_arguments(&mut self, span: Span, callee: &FnSig, arguments: &[Ty]) {
        for (g, &a) in callee.generics.iter().zip(arguments) {
            if !g.closed {
                continue;
            }
            let mut open = Vec::new();
            self.open_names(a, &mut open);
            let Some(&(p, _)) = open.first() else {
                continue;
            };
            let shown = if open.len() == 1 && p == self.final_type(a) {
                self.index_name(p)
            } else {
                self.show(a)
            };
            let param = self.index_name(p);
            let d = Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!(
                    "`{shown}` is not `Closed`, and `{}` requires it",
                    callee.name
                ),
                span,
                format!("`{shown}` is given for `{}`", g.name),
            )
            .note(format!(
                "`{shown}` mentions `{param}`, which names something of this context"
            ));
            let d = if g.decl == u32::MAX {
                d
            } else {
                let at = self.cx.reader.node(callee.file, g.decl).span();
                self.point(
                    d,
                    callee.file,
                    at,
                    format!("`{}` is bounded `Closed` here", g.name),
                )
            };
            self.report(
                d.help("give an argument that mentions no parameter or key of this context"),
            );
        }
    }

    /// A witness that does not satisfy its binder's bound.
    fn missing_witness(
        &mut self,
        span: Span,
        any: Ty,
        witnesses: &[Ty],
        required: &[(usize, TraitApplication)],
        failure: crate::queries::RequirementFailure,
    ) {
        use crate::queries::RequirementFailure as F;
        let shown = self.show(any);
        let (message, i) = match failure {
            F::Bound(k) => {
                let (i, b) = &required[k];
                let name = self
                    .cx
                    .reader
                    .resolved()
                    .world
                    .item(b.interface)
                    .name
                    .clone();
                let args: Vec<String> = b.arguments.iter().map(|t| self.show(*t)).collect();
                let bound = if args.is_empty() {
                    name
                } else {
                    format!("{name}<{}>", args.join(", "))
                };
                let ty = self.show(witnesses[*i]);
                (format!("`{ty}` does not implement `{bound}`"), *i)
            }
            F::Discard(i) => {
                let ty = self.show(witnesses[i]);
                (
                    format!("`{ty}` is linear, and the hidden type is `Discard`"),
                    i,
                )
            }
            F::Copy(i) => {
                let ty = self.show(witnesses[i]);
                (format!("`{ty}` is not `Copy`, and the hidden type is"), i)
            }
            F::TypeArgument(i) => {
                let ty = self.show(witnesses[i]);
                (format!("`{ty}` does not meet its own requirements"), i)
            }
        };
        let name = binder_name(0, i as u32);
        let ty = self.show(witnesses[i]);
        let help = if matches!(failure, F::Discard(_)) {
            format!("hide a type that may be dropped, or write `?Discard` in the bound of `{name}`")
        } else {
            "hide a type that satisfies the bound, or build a different trait value type"
                .to_string()
        };
        self.report(
            Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                message,
                span,
                format!("`{ty}` is hidden as `{name}`"),
            )
            .note(format!(
                "a value of `{shown}` hides a type that satisfies the bound of `{name}`"
            ))
            .help(help),
        );
    }

    fn tuple_struct_literal(
        &mut self,
        n: Node<'r>,
        id: ItemId,
        args: &[Node<'r>],
        expected: Option<Ty>,
    ) -> Ty {
        let (targs, model) = self.adt_arguments(id, expected);
        let adt = &self.cx.sigs.adts[&id];
        if args.len() != adt.fields.len() {
            let given = args.len();
            self.report(Diagnostic::new(
                codes::STRUCT_FIELDS,
                format!(
                    "`{}` has {} field{}, and {given} {} given",
                    adt.name,
                    adt.fields.len(),
                    if adt.fields.len() == 1 { "" } else { "s" },
                    if given == 1 { "is" } else { "are" }
                ),
                n.child(K::Args).map_or(n.span(), |a| a.span()),
                format!("{given} given"),
            ));
        }
        for (i, &a) in args.iter().enumerate() {
            let Some(field) = adt.fields.get(i) else {
                let t = self.check(a, None);
                self.absorb(t);
                continue;
            };
            if !self.visible(field.vis, adt.file) {
                self.field_not_visible(a, adt, i);
            }
            if field.logical && !matches!(self.tys.kind(field.ty), Kind::Std(Std::Alive, _)) {
                let t = self.check(a, None);
                self.absorb(t);
                continue;
            }
            let mut ty = self.tys.subst(field.ty, &targs);
            if let Some(view) = model {
                ty = self.part_model(view, ty);
            }
            let exp = Exp {
                ty,
                why: Some(Why {
                    file: adt.file,
                    span: field.span,
                    reason: Reason::Field(&field.name),
                }),
            };
            self.check(a, Some(&exp));
        }
        if model.is_some()
            && let Some(t) = expected
        {
            return t;
        }
        let l = self.tys.mk_list(&targs);
        self.mk(Kind::Adt(id, l))
    }

    /// The name of a tuple struct where a value is needed: its
    /// constructor's address. Every field must be a runtime field a
    /// function pointer can take, and visible here. Function pointer
    /// types are not checked by this stage yet, so the value's type is
    /// not known here.
    fn tuple_struct_constructor(&mut self, at: Node<'r>, id: ItemId) -> Ty {
        let adt = &self.cx.sigs.adts[&id];
        if let Some(field) = adt.fields.iter().find(|f| f.logical) {
            let what = if field.proof {
                "a proof"
            } else {
                "a logical value or a permission"
            };
            self.report(
                Diagnostic::new(
                    codes::NOT_A_VALUE,
                    format!(
                        "`{}` holds {what} in field {}, so it is not a function",
                        adt.name, field.name
                    ),
                    at.span(),
                    "used as a function",
                )
                .help("pass a closure that builds it, proving the field there"),
            );
            return self.error_ty();
        }
        for (i, f) in adt.fields.iter().enumerate() {
            if !self.visible(f.vis, adt.file) {
                self.field_not_visible(at, adt, i);
                return self.error_ty();
            }
        }
        self.unknown()
    }

    /// `name: value`, or `name` alone, which is the local of that name.
    fn field_init(&mut self, init: Node<'r>, exp: Option<&Exp<'r>>) {
        match init.children().find(|c| is_expr(c.kind())) {
            Some(e) => {
                let t = self.check(e, exp);
                if exp.is_none() {
                    self.absorb(t);
                }
            }
            None => {
                let Some(name) = init.child(K::Ident) else {
                    return;
                };
                let ty = match self.cx.reader.def(self.file, name.index()) {
                    Some(Def::Local(l)) => self.locals.get(&l.decl).map(|l| l.ty),
                    _ => None,
                };
                if let Some(ty) = ty {
                    self.expect(name, ty, exp);
                }
            }
        }
    }

    // ---- control flow ----------------------------------------------------

    /// Two branches meet: what the whole is.
    fn join(&mut self, a: Ty, b: Ty) -> Ty {
        if matches!(self.kind(a), Kind::Never) {
            b
        } else {
            a
        }
    }

    /// `at_result`: the `if` is the function's result, and so are its
    /// branches.
    /// `let p = e` as a link of a condition (`ops.match.if-let`): a `bool`
    /// that is true when `e` matches `p`, binding `p`'s names.
    fn let_link(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let value = n.children().find(|c| is_expr(c.kind()));
        let (ty, mode) = self.scrutinee(value);
        if let Some(p) = n.children().find(|c| is_pattern(c.kind())) {
            self.pattern(p, ty, mode);
            self.require_consumed_kept(value, mode, p, ty);
            self.link_types.push((n.index(), ty));
        }
        // `let p # (st) = it.next()`: its call's proofs (`ops.for.place`)
        self.bind_proof_names(n.child(K::PermBinds));
        let b = self.bool();
        self.expect(n, b, exp);
        b
    }

    /// After a condition is checked: a condition that is one `let` link
    /// can fail (`ops.pat.refutable`), and `if h: c` names a proof of `c`
    /// (`ops.match.named`; the grammar keeps `let` links out of a named
    /// condition).
    fn condition_links(&mut self, n: Node<'r>, cond: Node<'r>, what: &str) {
        if cond.kind() == K::LetExpr
            && let Some(p) = cond.children().find(|c| is_pattern(c.kind()))
            && let Some(&(_, ty)) = self
                .link_types
                .iter()
                .rev()
                .find(|(k, _)| *k == cond.index())
        {
            self.require_refutable(p, ty, what);
        }
        let Some(h) = n.child(K::Ident) else {
            return;
        };
        let proof = self.mk(Kind::Proof);
        self.bind(h, proof, false, Mode::Val);
        let mut links = vec![cond];
        while let Some(c) = links.pop() {
            match c.kind() {
                K::LetExpr => {
                    if let Some(e) = c.children().find(|c| is_expr(c.kind())) {
                        self.named_let_value(h, e);
                    }
                }
                K::BinExpr => links.extend(c.children().filter(|c| !c.is_token())),
                _ => {}
            }
        }
    }

    /// A named `let` proves its value has the pattern's shape, so the
    /// value must be a place (`ops.match.named.let`).
    fn named_let_value(&mut self, h: Node<'r>, e: Node<'r>) {
        let inner = if e.kind() == K::RefExpr {
            e.children().find(|c| is_expr(c.kind())).unwrap_or(e)
        } else {
            e
        };
        if !self.is_place(inner) {
            self.report(
                Diagnostic::new(
                    codes::NAMED_BRANCH,
                    "a `let` can be named only when its value is a place",
                    h.span(),
                    "named here",
                )
                .also(e.span(), "the value is not a place")
                .note(
                    "`h: let p = e` names a proof that `e` has the shape `p`, which needs a place",
                )
                .help("bind the value first: `let v = e;`, then name `let p = v`"),
            );
        }
    }

    fn if_expr(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>, at_result: bool) -> Ty {
        let Some((cond, then, els)) = n.conditional_parts() else {
            return self.unknown();
        };
        let kw = n.child(K::If).map_or(n.span(), |k| k.span());
        // in logical code the condition is a proposition, a `bool` taken
        // as one (`b === true`)
        let cexp = if self.logic {
            Exp {
                ty: self.mk(Kind::Prop),
                why: self.why(
                    kw,
                    Reason::Said("the condition of `if` in logical code is a proposition"),
                ),
            }
        } else {
            Exp {
                ty: self.bool(),
                why: self.why(kw, Reason::Said("the condition of `if` is a `bool`")),
            }
        };
        self.check(cond, Some(&cexp));
        self.condition_links(n, cond, "the `else` of this `if let`");
        match els {
            None => {
                // no `else`: the value is `()`
                let unit = self.unit();
                let uexp = Exp {
                    ty: unit,
                    why: None,
                };
                self.block(then, Some(&uexp), false);
                self.expect(n, unit, exp);
                unit
            }
            Some(e) => match exp {
                Some(exp) => {
                    self.result = at_result;
                    let a = self.block(then, Some(exp), false);
                    self.result = at_result;
                    let b = self.check(e, Some(exp));
                    self.join(a, b)
                }
                None => {
                    self.result = at_result;
                    let a = self.block(then, None, false);
                    self.result = at_result;
                    if self.kind(a) == Kind::Never {
                        return self.check(e, None);
                    }
                    let tail = then
                        .children()
                        .filter(|c| c.kind() == K::ExprStmt)
                        .last()
                        .map_or(then.span(), |s| s.span());
                    let bexp = Exp {
                        ty: a,
                        why: self.why(tail, Reason::FirstBranch),
                    };
                    let b = self.check(e, Some(&bexp));
                    self.join(a, b)
                }
            },
        }
    }

    /// What a `match` or a `let` link takes apart: `&e` and `&mut e` hold
    /// `e` in that mode, a place through a local held by `&` or `&mut` is
    /// held in that mode, anything else is held by value.
    fn scrutinee(&mut self, scrut: Option<Node<'r>>) -> (Ty, Mode) {
        match scrut {
            Some(s) if s.kind() == K::RefExpr => {
                let mode = if s.child(K::Mut).is_some() {
                    Mode::Mut
                } else {
                    Mode::Shr
                };
                let inner = first_expr(s);
                let t = match inner {
                    Some(i) => self.check(i, None),
                    None => self.unknown(),
                };
                if let (Some(i), Mode::Mut) = (inner, mode) {
                    self.require_mutable(i, "borrowed by `&mut`");
                }
                (t, mode)
            }
            // a place reached through a local held by `&` or `&mut` is
            // matched in that mode (`ops.pat.modes`)
            Some(s) => {
                let t = self.check(s, None);
                (t, self.held_mode(Some(s), Mode::Val))
            }
            None => (self.unknown(), Mode::Val),
        }
    }

    /// `let p = e` and a `let` link: `p` consumes `e` when `e` is a value,
    /// or a place it moves a part out of.
    fn require_consumed_kept(&mut self, value: Option<Node<'r>>, mode: Mode, p: Node<'r>, ty: Ty) {
        let Some(e) = value else {
            return;
        };
        if self.held_mode(Some(e), mode) != Mode::Val {
            return;
        }
        let consumed = !self.is_place(e) || self.binds_owned(p);
        self.require_kept(p, ty, consumed);
    }

    /// How a scrutinee's value is held: a place reached through a local
    /// held by `&` or `&mut` is matched in that mode, so a pattern drops
    /// nothing of it (`ops.pat.modes`, `ops.pat.linear`).
    fn held_mode(&self, scrut: Option<Node<'r>>, mode: Mode) -> Mode {
        match scrut {
            Some(s) if mode == Mode::Val && self.is_place(s) => {
                self.root(s).map_or(Mode::Val, |(_, l)| l.mode)
            }
            _ => mode,
        }
    }

    fn match_expr(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>, at_result: bool) -> Ty {
        let scrut = n.children().find(|c| is_expr(c.kind()));
        let (sty, mode) = self.scrutinee(scrut);
        let arms: Vec<Node<'r>> = n.children().filter(|c| c.kind() == K::MatchArm).collect();
        let inner = scrut.map(|s| {
            if s.kind() == K::RefExpr {
                first_expr(s).unwrap_or(s)
            } else {
                s
            }
        });
        let place = inner.is_some_and(|s| self.is_place(s));
        let scrut_root = inner.and_then(|s| Some((self.root(s)?.0, self.field_path(s))));
        let mut result: Option<(Ty, Option<Why>)> = exp.map(|e| (e.ty, e.why.clone()));
        let mut out = None;
        for arm in &arms {
            let pat = arm.children().find(|c| is_pattern(c.kind()));
            if let Some(p) = pat {
                let outer = self.arm_scope.replace(arm.span());
                self.pattern(p, sty, mode);
                self.arm_scope = outer;
            }
            // `h: p =>` (`ops.match.named`)
            if let Some(h) = arm.child(K::Ident) {
                let guard = arm
                    .child(K::If)
                    .and_then(|_| arm.children().find(|c| is_expr(c.kind())));
                self.named_arm(h, pat, guard, sty, place);
            }
            let mut es = arm
                .children()
                .filter(|c| is_expr(c.kind()))
                .collect::<Vec<_>>();
            // a guard is the expression after `if`, before `=>`
            let has_guard = arm.child(K::If).is_some();
            if has_guard && !es.is_empty() {
                let g = es.remove(0);
                let b = self.bool();
                let gexp = Exp { ty: b, why: None };
                let outer = std::mem::take(&mut self.guarded);
                self.guarded = scrut_root.iter().cloned().collect();
                if let Some(p) = pat {
                    let mut names = Vec::new();
                    binders(p, &mut names);
                    self.guarded
                        .extend(names.into_iter().map(|d| (d, Vec::new())));
                }
                self.check(g, Some(&gexp));
                self.guarded = outer;
            }
            let Some(body) = es.first().copied() else {
                continue;
            };
            self.result = at_result;
            let t = match &result {
                Some((ty, why)) => {
                    let e = Exp {
                        ty: *ty,
                        why: why.clone(),
                    };
                    self.check(body, Some(&e))
                }
                None => self.check(body, None),
            };
            if result.is_none() && !matches!(self.kind(t), Kind::Never) {
                result = Some((t, self.why(body.span(), Reason::FirstArm)));
            }
            self.end_opened(arm.span(), t, body.span());
            out = Some(match out {
                None => t,
                Some(o) => self.join(o, t),
            });
        }
        self.check_arms(n, sty, &arms);
        // a by-value arm consumes a value, and a place when the arm moves
        // out of it; an arm that moves nothing leaves the place whole, so
        // its body may still use it (`values.match.move`)
        let pats: Vec<Node<'r>> = arms
            .iter()
            .filter_map(|a| a.children().find(|c| is_pattern(c.kind())))
            .collect();
        if self.held_mode(inner, mode) == Mode::Val {
            for p in pats {
                let consumed = !place || self.binds_owned(p);
                self.require_kept(p, sty, consumed);
            }
        }
        match (out, result) {
            (_, Some((t, _))) if exp.is_none() => t,
            (Some(o), _) => o,
            (None, _) => self.never(),
        }
    }

    // ---- patterns --------------------------------------------------------

    fn bind(&mut self, name: Node<'r>, ty: Ty, mutable: bool, mode: Mode) {
        self.locals.insert(
            name.index(),
            Local {
                name: name.text(self.text).to_string(),
                ty,
                mutable: mutable || mode == Mode::Mut,
                mode,
                span: name.span(),
                deferred: false,
                origin: if mode == Mode::Val {
                    Origin::Let
                } else {
                    Origin::Match
                },
            },
        );
    }

    /// A pattern against the type of what it takes apart. `mode`: how the
    /// bindings hold their parts.
    fn pattern(&mut self, p: Node<'r>, ty: Ty, mode: Mode) {
        // what the pattern takes apart, for the stages after this one
        if self.cx.locals {
            self.pats.push((p.index(), ty));
        }
        let shown = |s: &mut Self, t: Ty| s.show(t);
        match p.kind() {
            K::WildPat | K::RestPat => {}
            K::IdentPat => {
                let Some(name) = p.child(K::Ident) else {
                    return;
                };
                match self.cx.reader.def(self.file, name.index()) {
                    // a later alternative's name for the first's local
                    // (`ops.pat.or`): the same type in each
                    Some(Def::Local(l)) => {
                        if let Some(first) = self.locals.get(&l.decl).map(|x| x.ty) {
                            let why = self.why(
                                self.cx.reader.node(self.file, l.decl).span(),
                                Reason::Said("bound by the first alternative"),
                            );
                            let exp = Exp { ty: first, why };
                            self.expect(name, ty, Some(&exp));
                        }
                    }
                    // a constant or a variant matched against
                    Some(Def::Item(id)) => {
                        if let Some(&t) = self.cx.sigs.values.get(&id) {
                            let exp = Exp { ty, why: None };
                            self.expect(name, t, Some(&exp));
                        }
                    }
                    // a variant with no payload, named alone: `None`
                    Some(Def::Variant(..)) => self.variant_pattern(p, ty, mode),
                    _ => self.bind(name, ty, p.child(K::Mut).is_some(), mode),
                }
            }
            K::LitPat => {
                let negated = p.child(K::Minus).map(|minus| (minus.span(), p.span()));
                let t = match p.children().find(|c| c.kind() != K::Minus) {
                    Some(tok) if tok.kind() == K::Int => self.int_lit(tok, negated),
                    Some(tok) => self.lit_token(tok),
                    None => self.unknown(),
                };
                let exp = Exp { ty, why: None };
                self.expect(p, t, Some(&exp));
            }
            K::TuplePat => {
                let subs: Vec<Node<'r>> = p.children().filter(|c| is_pattern(c.kind())).collect();
                let rest = subs.iter().any(|s| s.kind() == K::RestPat);
                match self.kind(ty) {
                    Kind::Tuple(l) => {
                        let parts = self.tys.list(l).to_vec();
                        if !rest && parts.len() != subs.len() {
                            let s = shown(self, ty);
                            self.report(Diagnostic::new(
                                codes::MISMATCH,
                                format!(
                                    "the pattern has {} parts, and `{s}` has {}",
                                    subs.len(),
                                    parts.len()
                                ),
                                p.span(),
                                format!("{} parts", subs.len()),
                            ));
                            return;
                        }
                        let before = subs.iter().take_while(|s| s.kind() != K::RestPat).count();
                        let after = subs.len().saturating_sub(before + usize::from(rest));
                        for (i, s) in subs.iter().enumerate() {
                            if s.kind() == K::RestPat {
                                continue;
                            }
                            let part = if i < before {
                                parts.get(i)
                            } else {
                                parts
                                    .len()
                                    .checked_sub(after - (i - before - 1))
                                    .and_then(|k| parts.get(k))
                            };
                            let part = part.copied().unwrap_or_else(|| self.unknown());
                            self.pattern(*s, part, mode);
                        }
                    }
                    Kind::Var(_) if !rest => {
                        let parts: Vec<Ty> =
                            subs.iter().map(|_| self.fresh(VarKind::Any)).collect();
                        let l = self.tys.mk_list(&parts);
                        let t = self.mk(Kind::Tuple(l));
                        self.unify(ty, t);
                        for (s, t) in subs.iter().zip(parts) {
                            self.pattern(*s, t, mode);
                        }
                    }
                    Kind::Unknown | Kind::Error | Kind::Var(_) => {
                        for s in subs {
                            let u = self.unknown();
                            self.pattern(s, u, mode);
                        }
                    }
                    _ => {
                        let s = shown(self, ty);
                        self.report(Diagnostic::new(
                            codes::MISMATCH,
                            format!("a tuple pattern, where the value is `{s}`"),
                            p.span(),
                            "a tuple pattern",
                        ));
                    }
                }
            }
            K::TupleStructPat | K::PathPat => self.variant_pattern(p, ty, mode),
            K::StructPat => self.struct_pattern(p, ty, mode),
            K::WitnessPat => {
                if let Some(inner) = p.children().find(|c| is_pattern(c.kind())) {
                    self.pattern(inner, ty, mode);
                }
            }
            K::ParenPat | K::OrPat => {
                for s in p.children().filter(|c| is_pattern(c.kind())) {
                    self.pattern(s, ty, mode);
                }
            }
            K::BindPat => self.bind_pattern(p, ty, mode),
            K::RangePat => self.range_pattern(p, ty, mode),
            K::SlicePat => self.slice_pattern(p, ty, mode),
            // `&p`: through a library reference
            _ => {}
        }
    }

    /// `x @ p` (`ops.pat.bind`), or the proof pattern `Arm @ h`.
    fn bind_pattern(&mut self, p: Node<'r>, ty: Ty, mode: Mode) {
        let subs: Vec<Node<'r>> = p.children().filter(|c| is_pattern(c.kind())).collect();
        let Some(&first) = subs.first() else {
            return;
        };
        let name = first.child(K::Ident);
        let def = name.and_then(|n| self.cx.reader.def(self.file, n.index()));
        if matches!(def, None | Some(Def::Local(_))) {
            // the name binds, or is a later alternative's name for the
            // first's local
            self.pattern(first, ty, mode);
            if let Some(&sub) = subs.get(1) {
                self.pattern(sub, ty, mode);
            }
            return;
        }
        // a constructor of a proposition, then the proof's name
        self.pattern(first, ty, mode);
        if let Some(h) = subs.get(1).and_then(|s| s.child(K::Ident)) {
            let proof = self.mk(Kind::Proof);
            self.bind(h, proof, false, Mode::Val);
        }
    }

    /// `a..=b` and the other ranges (`ops.pat.range`): integers or
    /// characters, each end of the scrutinee's type.
    fn range_pattern(&mut self, p: Node<'r>, ty: Ty, mode: Mode) {
        let ranged = matches!(
            self.kind(ty),
            Kind::Int(_)
                | Kind::Char
                | Kind::Nat
                | Kind::LogicInt
                | Kind::Var(_)
                | Kind::Unknown
                | Kind::Error
        );
        for end in p.children().filter(|c| is_pattern(c.kind())) {
            let t = if ranged { ty } else { self.unknown() };
            self.pattern(end, t, mode);
        }
        if !ranged {
            let shown = self.show(ty);
            self.report(
                Diagnostic::new(
                    codes::MISMATCH,
                    format!("a range pattern, where the value is `{shown}`"),
                    p.span(),
                    "a range of values",
                )
                .note("a range pattern matches integers or characters"),
            );
        }
    }

    /// `[p, .., q]` (`ops.pat.slice`): the parts of an array or a slice;
    /// `rest @ ..` binds those under `..`.
    fn literal_length(&self, n: Option<Ty>) -> Option<u64> {
        if let Kind::ConstLen(n) = self.kind(n?) {
            Some(n)
        } else {
            None
        }
    }
    fn slice_pattern(&mut self, p: Node<'r>, ty: Ty, mode: Mode) {
        let subs: Vec<Node<'r>> = p.children().filter(|c| is_pattern(c.kind())).collect();
        let is_rest = |s: &Node<'_>| {
            s.kind() == K::RestPat
                || (s.kind() == K::BindPat && s.children().any(|c| c.kind() == K::RestPat))
        };
        let rest = subs.iter().find(|s| is_rest(s)).copied();
        let written = subs.len() - usize::from(rest.is_some());
        let (elem, len) = match self.kind(ty) {
            Kind::Array(e, n) => (e, self.literal_length(n)),
            Kind::Slice(e) => (e, None),
            Kind::Unknown | Kind::Error | Kind::Var(_) => {
                for s in subs.iter().filter(|s| !is_rest(s)) {
                    let u = self.unknown();
                    self.pattern(*s, u, mode);
                }
                return;
            }
            _ => {
                let shown = self.show(ty);
                self.report(
                    Diagnostic::new(
                        codes::MISMATCH,
                        format!("a slice pattern, where the value is `{shown}`"),
                        p.span(),
                        "a slice pattern",
                    )
                    .note("a slice pattern matches the parts of an array or a slice"),
                );
                return;
            }
        };
        if let Some(n) = len {
            let n = n as usize;
            if (rest.is_none() && written != n) || written > n {
                let shown = self.show(ty);
                self.report(Diagnostic::new(
                    codes::WRONG_COUNT,
                    format!(
                        "the pattern has {written} part{}{}, and `{shown}` has {n}",
                        if written == 1 { "" } else { "s" },
                        if rest.is_some() { " and `..`" } else { "" }
                    ),
                    p.span(),
                    format!("{written} parts"),
                ));
            }
        }
        for s in subs.iter().filter(|s| !is_rest(s)) {
            self.pattern(*s, elem, mode);
        }
        // `rest @ ..`: an array of what is left when an array is matched
        // by value, else a slice
        if let Some(r) = rest
            && r.kind() == K::BindPat
            && let Some(name_pat) = r.children().find(|c| c.kind() == K::IdentPat)
            && let Some(name) = name_pat.child(K::Ident)
        {
            let t = match (len, mode) {
                (Some(n), Mode::Val) => {
                    let rest = self.mk(Kind::ConstLen(n.saturating_sub(written as u64)));
                    self.mk(Kind::Array(elem, Some(rest)))
                }
                _ => self.mk(Kind::Slice(elem)),
            };
            self.bind(name, t, name_pat.child(K::Mut).is_some(), mode);
        }
    }

    /// A trait value taken apart (`gen.any.destructure`): each binder
    /// becomes a new type of the scope, a type parameter with the
    /// binder's bound, named by `::<..>` or not; the one pattern inside
    /// matches the body with those types in place.
    fn any_pattern(&mut self, p: Node<'r>, ty: Ty, mode: Mode, alias: Option<ItemId>) {
        let subs: Vec<Node<'r>> = p.children().filter(|c| is_pattern(c.kind())).collect();
        let mut any = self.resolved_type(ty);
        if !matches!(self.kind(any), Kind::Any(..)) {
            // an alias with no parameters names its type
            let named = alias
                .filter(|id| {
                    self.cx.sigs.aliases.get(id).is_some_and(|&(file, node)| {
                        self.cx.reader.node(file, node).child(K::Generics).is_none()
                    })
                })
                .map(|id| self.type_lowerer().alias(id, p));
            match named {
                Some(t) if matches!(self.kind(t), Kind::Any(..)) => {
                    let exp = Exp { ty, why: None };
                    self.expect(p, t, Some(&exp));
                    any = t;
                }
                _ => {
                    if !matches!(self.kind(any), Kind::Unknown | Kind::Error) {
                        let shown = self.show(any);
                        let message = if matches!(self.kind(any), Kind::Var(_)) {
                            "the trait value type taken apart here is not known".to_string()
                        } else {
                            format!(
                                "a trait value pattern matches a trait value, and this is `{shown}`"
                            )
                        };
                        self.report(
                            Diagnostic::new(
                                codes::MISMATCH,
                                message,
                                p.span(),
                                "a trait value pattern",
                            )
                            .help("annotate the value with its trait value type"),
                        );
                    }
                    for s in subs {
                        let u = self.unknown();
                        self.pattern(s, u, mode);
                    }
                    return;
                }
            }
        }
        let Kind::Any(binders, body) = self.kind(any) else {
            return;
        };
        let hidden: Vec<Ty> = self.tys.list(binders).to_vec();
        let names: Option<Vec<Node<'r>>> = p.child(K::AnyNames).map(|n| {
            n.children()
                .filter(|c| matches!(c.kind(), K::Ident | K::Underscore))
                .collect()
        });
        if let Some(names) = &names
            && names.len() != hidden.len()
        {
            let shown = self.show(any);
            self.report(Diagnostic::new(
                codes::WRONG_COUNT,
                format!(
                    "`{shown}` hides {} value{}, and the pattern names {}",
                    hidden.len(),
                    if hidden.len() == 1 { "" } else { "s" },
                    names.len()
                ),
                p.child(K::AnyNames).map_or(p.span(), |n| n.span()),
                "one name for each binder, `_` for one left unnamed",
            ));
        }
        let scope = self.arm_scope.or(self.lexical_block).unwrap_or(p.span());
        let first = self.f.generics.len() as u32;
        let opened: Vec<Ty> = (0..hidden.len() as u32)
            .map(|i| self.mk(Kind::Param(first + i)))
            .collect();
        for (i, &h) in hidden.iter().enumerate() {
            let token = names
                .as_ref()
                .and_then(|n| n.get(i).copied())
                .filter(|t| t.kind() == K::Ident);
            let name = token.map_or_else(
                || binder_name(0, i as u32),
                |t| t.text(self.text).to_string(),
            );
            let (kind, opaque_index, flags) = match self.kind(h) {
                Kind::Hidden(_, flags) => (crate::items::GenericKind::Type, None, flags),
                Kind::HiddenValue(t) => (
                    crate::items::GenericKind::Logical,
                    match self.kind(t) {
                        Kind::Adt(id, _) => Some(id),
                        _ => None,
                    },
                    0,
                ),
                _ => (crate::items::GenericKind::Type, None, 0),
            };
            self.f.to_mut().generics.push(crate::items::Generic {
                decl: token.map_or(u32::MAX, |t| t.index()),
                name,
                kind,
                opaque_index,
                maybe_linear: flags & HIDDEN_LINEAR != 0,
                copy: flags & HIDDEN_COPY != 0,
                logical: flags & HIDDEN_LOGICAL != 0,
                bound_nodes: Vec::new(),
                default: None,
                in_contract: false,
                closed: false,
            });
            self.opened.push(Opened {
                index: first + i as u32,
                any,
                binder: i as u32,
                scope,
                ended: false,
                pattern: p.index(),
            });
        }
        // what each binder's bound gives it, with the new types in place
        for (i, &h) in hidden.iter().enumerate() {
            let Kind::Hidden(entries, _) = self.kind(h) else {
                continue;
            };
            for e in self.tys.list(entries).to_vec() {
                match self.kind(e) {
                    Kind::Trait(interface, args) => {
                        let arguments = self
                            .tys
                            .list(args)
                            .to_vec()
                            .into_iter()
                            .map(|t| crate::items::instantiate(&mut self.tys, t, &opened, 0))
                            .collect();
                        self.f.to_mut().bounds.push(TraitApplication {
                            interface,
                            receiver: opened[i],
                            arguments,
                        });
                    }
                    Kind::Equal(projection, value) => {
                        let projection =
                            crate::items::instantiate(&mut self.tys, projection, &opened, 0);
                        let value = crate::items::instantiate(&mut self.tys, value, &opened, 0);
                        self.f.to_mut().equalities.push(crate::items::Equality {
                            projection,
                            value,
                            file: self.file,
                            node: p.index(),
                        });
                    }
                    _ => {}
                }
            }
        }
        // what the scope's queries found before holds still; only new
        // questions meet the new types
        let payload = crate::items::instantiate(&mut self.tys, body, &opened, 0);
        match subs.as_slice() {
            [s] => self.pattern(*s, payload, mode),
            _ => {
                self.report(Diagnostic::new(
                    codes::WRONG_COUNT,
                    format!(
                        "a trait value holds one value, and the pattern has {}",
                        subs.len()
                    ),
                    p.span(),
                    format!("{} here", subs.len()),
                ));
                for s in subs {
                    let u = self.unknown();
                    self.pattern(s, u, mode);
                }
            }
        }
    }

    /// A function's address whose type arguments mention a type a
    /// destructure introduced is rejected (`gen.any.fn-address`): its
    /// code would have to be chosen for a type known only here.
    fn function_address(&mut self, n: Node<'r>) {
        let Some(args) = crate::items::last_args(n) else {
            return;
        };
        for a in args.children().filter(|c| !c.is_token()) {
            let t = self.lower(a);
            let mut names = Vec::new();
            self.open_names(t, &mut names);
            let Some(o) = names.iter().find_map(|&(p, _)| match self.kind(p) {
                Kind::Param(i) => self.opened.iter().find(|o| o.index == i).copied(),
                _ => None,
            }) else {
                continue;
            };
            let name = self.f.generics[o.index as usize].name.clone();
            self.report(
                Diagnostic::new(
                    codes::TRAIT_VALUE_TYPE,
                    format!("a function's address cannot be taken at `{name}`, a type a trait value hides"),
                    a.span(),
                    format!("mentions `{name}`"),
                )
                .note("a function's address is code compiled for its type arguments, and a hidden type is known only where its trait value is taken apart")
                .help("call the function here instead, or take its address at a type the program names"),
            );
            return;
        }
    }

    /// `[a, b, ..]`: its elements of one type, the expected element type
    /// when an array is expected.
    fn array_literal(&mut self, n: Node<'r>, expected: Option<(Ty, &Exp<'r>)>) -> Ty {
        let elems = exprs(n);
        let elem = match expected {
            Some((elem, _)) => elem,
            None => self.fresh(VarKind::Any),
        };
        let mut first: Option<Span> = None;
        for e in &elems {
            let why = match (first, expected) {
                (Some(s), None) => Some(Why {
                    file: self.file,
                    span: s,
                    reason: Reason::Said("the first element"),
                }),
                (_, Some((_, whole))) => whole.why.clone(),
                (None, None) => None,
            };
            let exp = Exp { ty: elem, why };
            self.check(*e, Some(&exp));
            first.get_or_insert(e.span());
        }
        let len = self.mk(Kind::ConstLen(elems.len() as u64));
        self.mk(Kind::Array(elem, Some(len)))
    }

    /// Whether `n` names a function where a function pointer is expected
    /// (`fn.pointer.from`).
    fn names_function_pointer(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> bool {
        let Some(exp) = exp else {
            return false;
        };
        let t = self.shallow(exp.ty);
        if !matches!(self.kind(t), Kind::FnPtr(..)) {
            return false;
        }
        let Some(last) = last_segment(n) else {
            return false;
        };
        matches!(
            self.cx.reader.def(self.file, last.index()),
            Some(Def::Item(id)) if self.cx.sigs.fn_of_item.contains_key(&id)
        )
    }

    /// The name of a function where a function pointer is expected: its
    /// address, at the type its signature gives (`fn.pointer.from`,
    /// `fn.pointer.extern`, `trust.abi.pointer`).
    fn function_pointer(&mut self, n: Node<'r>, exp: &Exp<'r>) -> Ty {
        let last = last_segment(n).expect("a named function");
        let Some(Def::Item(id)) = self.cx.reader.def(self.file, last.index()) else {
            return self.unknown();
        };
        let sigs = self.cx.sigs;
        let fid = sigs.fn_of_item[&id];
        let f = &sigs.fns[fid.0 as usize];
        let Kind::FnPtr(_, _, ext) = self.kind(self.shallow(exp.ty)) else {
            return self.unknown();
        };
        let decl = self.cx.reader.node(f.file, f.node);
        let foreign = decl.child(K::Extern).is_some();
        if foreign != ext {
            let d = if ext {
                Diagnostic::new(
                    codes::MISMATCH,
                    format!("`{}` is an ordinary function, and an ordinary function is not an extern function pointer", f.name),
                    last.span(),
                    "an ordinary function",
                )
                .note("C calls a callback with the C ABI, so a callback is an `extern fn`")
                .help("pass an `extern fn` that calls this function")
            } else {
                Diagnostic::new(
                    codes::MISMATCH,
                    format!("`{}` is an extern function, and the pointer expected here is not", f.name),
                    last.span(),
                    "an extern function",
                )
                .note("`extern fn(..)` and `fn(..)` are different types, and nothing converts between them")
                .help("expect an `extern fn(..)` here")
            };
            let d = self.point(d, f.file, f.name_span, "declared here".to_string());
            self.report(d);
            return self.error_ty();
        }
        let why = if f.logic {
            Some("is a logic function")
        } else if f.owner.is_some() || f.trait_owner.is_some() {
            Some("is a member, and only a function declared on its own gives an address here")
        } else if decl.child(K::Needs).is_some() {
            Some("has a needs block")
        } else if decl.child(K::Gives).is_some() {
            Some("has a gives block")
        } else if f.ret_mode != Mode::Val {
            Some("returns a place, not a value")
        } else if f.generics.iter().any(|g| g.kind != GenericKind::Type) {
            Some("has a logical or const parameter, which a pointer cannot leave open")
        } else {
            None
        };
        if let Some(why) = why {
            let d = Diagnostic::new(
                codes::FN_POINTER,
                format!("`{}` {why}, so it has no function pointer", f.name),
                last.span(),
                "its address is taken here",
            )
            .note("a function pointer has no contract, so a call through it could not meet one")
            .help("pass a function with no contract, or call this one directly");
            let d = self.point(d, f.file, f.name_span, "declared here".to_string());
            self.report(d);
            return self.error_ty();
        }
        // `gen.any.fn-address`
        self.function_address(n);
        let targs = self.generic_arguments(n, f, crate::items::last_args(n));
        let mut params = Vec::with_capacity(f.params.len());
        for p in &f.params {
            let ty = self.tys.subst(p.ty, &targs);
            params.push(match p.mode {
                Mode::Val => ty,
                Mode::Shr => self.mk(Kind::Lent(ty, false)),
                Mode::Mut => self.mk(Kind::Lent(ty, true)),
            });
        }
        let l = self.tys.mk_list(&params);
        let ret = self.tys.subst(f.ret, &targs);
        let t = self.mk(Kind::FnPtr(l, ret, ext));
        self.expect(n, t, Some(exp));
        // the use's generic arguments and what meets their bounds, for
        // the stages after this one, as for a call
        self.calls.push((n.index(), fid, targs));
        t
    }

    /// `f(a1, .., an)` through a function pointer (`fn.pointer.call`): the
    /// arguments at the parameters' types and modes, and the result.
    fn call_pointer(
        &mut self,
        callee: Node<'r>,
        at: Node<'r>,
        args: &[Node<'r>],
        (params, ret, ext): (List, Ty, bool),
    ) -> Ty {
        if self.logic {
            self.report(
                Diagnostic::new(
                    codes::NO_OPERATOR,
                    "a function pointer is not called in logical code",
                    callee.span(),
                    "called here",
                )
                .note("a function pointer has no contract and no model, so the logic knows nothing of what it returns"),
            );
            self.unchecked_args(args);
            return self.error_ty();
        }
        // `trust.abi.call`
        if ext
            && self
                .cx
                .reader
                .node(self.f.file, self.f.node)
                .child(K::TrustedNote)
                .is_none()
        {
            self.report(
                Diagnostic::new(
                    codes::UNTRUSTED_FOREIGN,
                    "a C function is called through an `extern fn` pointer outside a trusted function",
                    callee.span(),
                    "called here",
                )
                .note("Proverb cannot check what C code does; a trusted function says why the call keeps its contract")
                .help("call it inside a function declared `trusted \"..\"`"),
            );
        }
        let params = self.tys.list(params).to_vec();
        let name = at.text(self.text).to_string();
        if args.len() != params.len() {
            let given = args.len();
            self.report(Diagnostic::new(
                codes::WRONG_COUNT,
                format!(
                    "`{name}` takes {} argument{}, and {given} {} given",
                    params.len(),
                    if params.len() == 1 { "" } else { "s" },
                    if given == 1 { "is" } else { "are" }
                ),
                callee.span(),
                format!("{given} given"),
            ));
        }
        let span = callee.span();
        for (&a, &p) in args.iter().zip(&params) {
            let (mode, ty) = match self.kind(p) {
                Kind::Lent(t, true) => (Mode::Mut, t),
                Kind::Lent(t, false) => (Mode::Shr, t),
                _ => (Mode::Val, p),
            };
            self.check_parameter_argument(a, &name, ("", mode, ty, span, self.file));
        }
        self.unchecked_args(args.get(params.len()..).unwrap_or_default());
        ret
    }

    /// The destructure that introduced `t`, when `t` is exactly such a
    /// type or logical value.
    fn opened_as(&mut self, t: Ty) -> Option<Opened> {
        let t = self.final_type(t);
        let Kind::Param(i) = self.kind(t) else {
            return None;
        };
        self.opened.iter().copied().find(|o| o.index == i)
    }

    /// A type a destructure introduced, hidden again (`gen.any.construct`,
    /// `gen.any.keys`): only under the traits of the bound it was
    /// destructured with and their supertraits, and the open names the
    /// trait value type it came from mentions stay visible.
    fn rehidden(&mut self, span: Span, visible: &[(Ty, bool)], h: Ty, o: Opened, name: &str) {
        let Kind::Any(from, _) = self.kind(o.any) else {
            return;
        };
        let own = self.tys.at(from, o.binder as usize);
        let mut allowed = Vec::new();
        if let Kind::Hidden(entries, _) = self.kind(own) {
            for e in self.tys.list(entries).to_vec() {
                if let Kind::Trait(id, _) = self.kind(e) {
                    self.supertraits(id, &mut allowed);
                }
            }
        }
        let shown = self.f.generics[o.index as usize].name.clone();
        if let Kind::Hidden(entries, _) = self.kind(h) {
            for e in self.tys.list(entries).to_vec() {
                let Kind::Trait(id, _) = self.kind(e) else {
                    continue;
                };
                if allowed.contains(&id) {
                    continue;
                }
                let tr = self.cx.reader.resolved().world.item(id).name.clone();
                self.report(
                    Diagnostic::new(
                        codes::GENERIC_REQUIREMENT,
                        format!("`{tr}` is not a trait of the bound it was destructured with"),
                        span,
                        format!("`{shown}` is hidden as `{name}`"),
                    )
                    .note(format!("`{shown}` is hidden again only under the traits of its own bound and their supertraits, whose member tables the trait value carries"))
                    .help(format!("hide `{shown}` under its own bound, or under a trait that bound has as a supertrait")),
                );
                return;
            }
        }
        let mut carried = Vec::new();
        self.open_names(o.any, &mut carried);
        if let Some(&(k, _)) = carried.iter().find(|n| !visible.contains(n)) {
            let (key, from) = (self.index_name(k), self.show(o.any));
            self.report(
                Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    format!("`{shown}` may hold `{key}`, which the trait value type does not mention"),
                    span,
                    format!("`{shown}` is hidden as `{name}`"),
                )
                .note(format!("`{shown}` came from `{from}`, which mentions `{key}`, so hiding it again keeps `{key}` visible"))
                .help(format!("name `{key}` in the trait value type as `{from}` does")),
            );
        }
    }

    /// `id` and its supertraits, each once.
    fn supertraits(&self, id: ItemId, out: &mut Vec<ItemId>) {
        if out.contains(&id) {
            return;
        }
        out.push(id);
        if let Some(t) = self.cx.sigs.traits.get(&id) {
            for b in &t.bounds {
                self.supertraits(b.interface, out);
            }
        }
    }

    /// The end of a block or `match` arm (`gen.any.scope`): a type a
    /// destructure introduced in it is in scope no longer, so neither its
    /// value nor a local declared outside it mentions the type.
    fn end_opened(&mut self, scope: Span, value: Ty, at: Span) {
        let ending: Vec<Opened> = self
            .opened
            .iter()
            .filter(|o| !o.ended && o.scope == scope)
            .copied()
            .collect();
        if ending.is_empty() {
            return;
        }
        for o in self.opened.iter_mut().filter(|o| o.scope == scope) {
            o.ended = true;
        }
        let mentions = |s: &mut Self, t: Ty| -> Option<Opened> {
            let mut names = Vec::new();
            s.open_names(t, &mut names);
            ending.iter().copied().find(|o| {
                names
                    .iter()
                    .any(|(n, _)| matches!(s.kind(*n), Kind::Param(i) if i == o.index))
            })
        };
        if let Some(o) = mentions(self, value) {
            let (name, shown) = (
                self.f.generics[o.index as usize].name.clone(),
                self.show(value),
            );
            self.report(
                Diagnostic::new(
                    codes::TRAIT_VALUE_TYPE,
                    format!("this value's type `{shown}` mentions `{name}`, which is in scope only inside the block"),
                    at,
                    format!("`{name}` ends here"),
                )
                .note("a type a trait value hides is known only where it is taken apart")
                .help("give the value a type that does not mention it, or build a trait value of it again"),
            );
        }
        let outside: Vec<(u32, String, Ty)> = self
            .locals
            .iter()
            .filter(|(_, l)| l.span.start < scope.start || l.span.end > scope.end)
            .map(|(&d, l)| (d, l.name.clone(), l.ty))
            .collect();
        for (_, local, ty) in outside {
            if let Some(o) = mentions(self, ty) {
                let name = self.f.generics[o.index as usize].name.clone();
                let shown = self.show(ty);
                self.report(
                    Diagnostic::new(
                        codes::TRAIT_VALUE_TYPE,
                        format!("`{local}` is `{shown}`, which mentions `{name}` after its scope"),
                        at,
                        format!("`{name}` ends here"),
                    )
                    .note("a type a trait value hides is known only where it is taken apart, so nothing outside holds a value of it")
                    .help(format!("keep the value of `{local}` inside the block, or build a trait value of it again")),
                );
            }
        }
    }

    fn variant_pattern(&mut self, p: Node<'r>, ty: Ty, mode: Mode) {
        let names: Vec<Node<'r>> = p
            .children()
            .take_while(|c| !matches!(c.kind(), K::LParen | K::LBrace))
            .filter(|c| matches!(c.kind(), K::Ident | K::SelfUpper | K::SelfLower))
            .collect();
        let subs: Vec<Node<'r>> = p.children().filter(|c| is_pattern(c.kind())).collect();
        let Some(last) = names.last().copied() else {
            return;
        };
        let def = self.cx.reader.def(self.file, last.index());
        match def {
            Some(Def::Builtin(i)) if is_any_builtin(i) => {
                return self.any_pattern(p, ty, mode, None);
            }
            Some(Def::Item(id)) if self.trait_value_alias(id, 0) => {
                return self.any_pattern(p, ty, mode, Some(id));
            }
            _ => {}
        }
        let (made, payload, what): (Ty, Vec<Ty>, String) = match def {
            Some(Def::Variant(id, i)) => {
                if !self.cx.sigs.adts.contains_key(&id) {
                    return;
                }
                // a variant of a structural model holds its parts' models
                let (args, model) = self.adt_arguments(id, Some(ty));
                let adt = &self.cx.sigs.adts[&id];
                let mut payload: Vec<Ty> = adt.variants[i as usize]
                    .payload
                    .iter()
                    .map(|t| self.tys.subst(*t, &args))
                    .collect();
                let what = format!("`{}::{}`", adt.name, adt.variants[i as usize].name);
                let made = if let Some(view) = model {
                    payload = payload
                        .into_iter()
                        .map(|t| self.part_model(view, t))
                        .collect();
                    ty
                } else {
                    let l = self.tys.mk_list(&args);
                    self.mk(Kind::Adt(id, l))
                };
                (made, payload, what)
            }
            Some(Def::Item(id)) if self.cx.sigs.adts.get(&id).is_some_and(|a| a.tuple) => {
                let (args, model) = self.adt_arguments(id, Some(ty));
                let adt = &self.cx.sigs.adts[&id];
                let mut fields: Vec<Ty> = adt
                    .fields
                    .iter()
                    .map(|f| {
                        if f.logical && !matches!(self.tys.kind(f.ty), Kind::Std(Std::Alive, _)) {
                            self.unknown()
                        } else {
                            self.tys.subst(f.ty, &args)
                        }
                    })
                    .collect();
                if let Some(view) = model {
                    fields = fields
                        .into_iter()
                        .map(|t| self.part_model(view, t))
                        .collect();
                }
                for (i, f) in adt.fields.iter().enumerate() {
                    if p.kind() == K::TupleStructPat && !self.visible(f.vis, adt.file) {
                        self.field_not_visible(last, adt, i);
                    }
                }
                let made = if model.is_some() {
                    ty
                } else {
                    let l = self.tys.mk_list(&args);
                    self.mk(Kind::Adt(id, l))
                };
                (made, fields, format!("`{}`", adt.name))
            }
            Some(Def::Item(id)) => {
                if let Some(&t) = self.cx.sigs.values.get(&id) {
                    let exp = Exp { ty, why: None };
                    self.expect(p, t, Some(&exp));
                }
                return;
            }
            _ => {
                for s in subs {
                    let u = self.unknown();
                    self.pattern(s, u, mode);
                }
                return;
            }
        };
        let exp = Exp { ty, why: None };
        self.expect(p, made, Some(&exp));
        let rest = subs.iter().any(|s| s.kind() == K::RestPat);
        let named = subs.len() - usize::from(rest);
        let tuple_struct = matches!(def, Some(Def::Item(_)));
        if !tuple_struct && p.kind() == K::TupleStructPat && payload.is_empty() && !subs.is_empty()
        {
            let open = p.child(K::LParen).map_or(p.span().end, |l| l.span().start);
            self.report(
                Diagnostic::new(
                    codes::WRONG_COUNT,
                    format!("{what} holds no value, and is matched without `(..)`"),
                    p.span(),
                    "values matched in it",
                )
                .fix("remove the parentheses", Span::new(open, p.span().end), ""),
            );
        } else if tuple_struct
            && p.kind() == K::TupleStructPat
            && named != payload.len()
            && (!rest || named > payload.len())
        {
            self.report(Diagnostic::new(
                codes::STRUCT_FIELDS,
                format!(
                    "{what} has {} field{}; the pattern names {named}{}",
                    payload.len(),
                    if payload.len() == 1 { "" } else { "s" },
                    if rest { "" } else { " and has no `..`" }
                ),
                p.span(),
                format!("{named} here"),
            ));
        } else if p.kind() == K::TupleStructPat
            && named != payload.len()
            && (!rest || named > payload.len())
        {
            self.report(Diagnostic::new(
                codes::WRONG_COUNT,
                format!(
                    "{what} holds {} value{}, and the pattern has {named}",
                    payload.len(),
                    if payload.len() == 1 { "" } else { "s" },
                ),
                p.span(),
                format!("{named} here"),
            ));
        } else if p.kind() == K::PathPat && !payload.is_empty() {
            self.report(Diagnostic::new(
                codes::WRONG_COUNT,
                format!("{what} holds a value, and the pattern takes none"),
                p.span(),
                "write `(..)` after it, or name the values",
            ));
        }
        // the parts before `..` match the first values, those after it the
        // last ones
        let before = subs.iter().take_while(|s| s.kind() != K::RestPat).count();
        for (i, s) in subs
            .iter()
            .enumerate()
            .filter(|(_, s)| s.kind() != K::RestPat)
        {
            let at = if i < before {
                Some(i)
            } else {
                (payload.len() + i).checked_sub(subs.len())
            };
            // a part beyond the values has been reported, and binds nothing
            if let Some(&t) = at.and_then(|k| payload.get(k)) {
                self.pattern(*s, t, mode);
            }
        }
    }

    fn struct_pattern(&mut self, p: Node<'r>, ty: Ty, mode: Mode) {
        let names: Vec<Node<'r>> = p
            .children()
            .take_while(|c| c.kind() != K::LBrace)
            .filter(|c| matches!(c.kind(), K::Ident | K::SelfUpper))
            .collect();
        let fields: Vec<Node<'r>> = p.children().filter(|c| c.kind() == K::FieldPat).collect();
        let rest = p.children().any(|c| c.kind() == K::RestPat);
        let def = names
            .last()
            .and_then(|n| self.cx.reader.def(self.file, n.index()));
        let adt = match def {
            Some(Def::Item(id)) => self
                .cx
                .sigs
                .adts
                .get(&id)
                .filter(|a| a.kind == AdtKind::Struct),
            _ => None,
        };
        if let (Some(Def::Variant(..)), Some(last)) = (def, names.last()) {
            // a variant's payload is positional (`types.enum`)
            let name = last.text(self.text);
            self.report(
                Diagnostic::new(
                    codes::STRUCT_FIELDS,
                    format!("`{name}` is a variant, and its payload has no field names"),
                    p.span(),
                    "fields of a variant",
                )
                .help(format!("match the payload by position: `{name}(..)`")),
            );
        }
        let Some(adt) = adt else {
            for f in fields {
                let u = self.unknown();
                self.field_pattern(f, u, mode);
            }
            return;
        };
        let (args, model) = self.adt_arguments(adt.item, Some(ty));
        let made = if model.is_some() {
            ty
        } else {
            let l = self.tys.mk_list(&args);
            self.mk(Kind::Adt(adt.item, l))
        };
        let exp = Exp { ty, why: None };
        self.expect(p, made, Some(&exp));
        let mut named = Vec::new();
        for f in fields {
            let Some(name_tok) = f.child(K::Ident) else {
                continue;
            };
            let name = name_tok.text(self.text);
            named.push(name);
            match adt.fields.iter().position(|x| x.name == name) {
                Some(i) => {
                    if !self.visible(adt.fields[i].vis, adt.file) {
                        self.field_not_visible(name_tok, adt, i);
                    }
                    let t = if adt.fields[i].logical
                        && !self.cx.sigs.has_permission_indices(adt.item)
                        && !matches!(self.tys.kind(adt.fields[i].ty), Kind::Adt(id, _) if self.cx.sigs.has_permission_indices(id))
                        && !matches!(self.tys.kind(adt.fields[i].ty), Kind::Std(Std::Alive, _))
                    {
                        self.unknown()
                    } else if let Some(view) = model {
                        let t = self.tys.subst(adt.fields[i].ty, &args);
                        self.part_model(view, t)
                    } else {
                        self.tys.subst(adt.fields[i].ty, &args)
                    };
                    self.field_pattern(f, t, mode);
                }
                None => {
                    self.report(Diagnostic::new(
                        codes::STRUCT_FIELDS,
                        format!("`{}` has no field `{name}`", adt.name),
                        name_tok.span(),
                        "not a field",
                    ));
                    let u = self.unknown();
                    self.field_pattern(f, u, mode);
                }
            }
        }
        if !rest {
            let missing: Vec<String> = adt
                .fields
                .iter()
                .filter(|f| !named.contains(&f.name.as_str()))
                .map(|f| format!("`{}`", f.name))
                .collect();
            if !missing.is_empty() {
                let last = p.children().filter(|c| c.kind() == K::FieldPat).last();
                let (at, text) = match last {
                    Some(f) => (Span::at(f.span().end), ", .."),
                    None => {
                        let close = p.children().last().map_or(p.span(), |c| c.span());
                        (Span::at(close.start), ".. ")
                    }
                };
                self.report(
                    Diagnostic::new(
                        codes::STRUCT_FIELDS,
                        format!("the pattern does not name {}", missing.join(", ")),
                        p.span(),
                        "fields left out",
                    )
                    .note("a struct pattern names every field, or ends with `..` for the rest")
                    .fix("write `..` for the fields not named", at, text),
                );
            }
        }
    }

    /// `name: pattern`, or `name` alone, which binds it.
    fn field_pattern(&mut self, f: Node<'r>, ty: Ty, mode: Mode) {
        match f.children().find(|c| is_pattern(c.kind())) {
            Some(sub) => self.pattern(sub, ty, mode),
            None => {
                if let Some(name) = f.child(K::Ident) {
                    self.bind(name, ty, f.child(K::Mut).is_some(), mode);
                }
            }
        }
    }
}

/// `` `a` ``, `` `a` and `b` ``, `` `a`, `b` and `c` ``.
fn and_list(names: &[String]) -> String {
    let quoted: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
    match quoted.as_slice() {
        [] => String::new(),
        [one] => one.clone(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
    }
}

fn int_value_float_suffix(text: &str) -> Option<u8> {
    let s: String = text.chars().filter(|c| *c != '_').collect();
    if s.ends_with("f32") {
        Some(32)
    } else if s.ends_with("f64") {
        Some(64)
    } else {
        None
    }
}

/// How a binder of a trait value type is shown: `S`, `T`, .. in the
/// outermost one, then with the level, `S1`, `T1`, .. inside it.
/// Whether builtin `i` is `Any`.
fn is_any_builtin(i: u16) -> bool {
    let b = proverb_resolve::names::BUILTIN[i as usize];
    (b.0, b.1) == proverb_resolve::names::ANY
}

fn binder_name(level: u32, i: u32) -> String {
    const NAMES: [&str; 6] = ["S", "T", "U", "V", "W", "X"];
    let base = NAMES
        .get(i as usize)
        .map_or_else(|| format!("S{i}_"), |n| (*n).to_string());
    if level == 0 {
        base
    } else {
        format!("{base}{level}")
    }
}

/// A bound's type arguments and, apart, its logical ones, when it holds
/// an argument for every parameter of its trait (`T: Tagged<a>`); else its
/// arguments are all type arguments.
fn split_logical(sigs: &Sigs, b: &TraitApplication) -> (Vec<Ty>, Vec<Ty>) {
    let generics = sigs
        .traits
        .get(&b.interface)
        .map_or(&[][..], |tr| &tr.generics[..]);
    if generics.len() != b.arguments.len()
        || !generics.iter().any(|g| g.kind == GenericKind::Logical)
    {
        return (b.arguments.clone(), Vec::new());
    }
    let (mut types, mut indices) = (Vec::new(), Vec::new());
    for (g, &a) in generics.iter().zip(&b.arguments) {
        if g.kind == GenericKind::Logical {
            indices.push(a);
        } else {
            types.push(a);
        }
    }
    (types, indices)
}
