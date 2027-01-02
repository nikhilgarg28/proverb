//! Checking the runtime code of one function body.
//!
//! Types are inferred inside a body, bidirectionally: what an expression
//! is expected to be is passed down, and what it is found to be is
//! unified with that. A literal's type is a variable until something fixes
//! it. Nothing is inferred across a declaration: a signature is what it
//! says (`mod.declaration.complete`).

use crate::codes;
use crate::count::NoCount;
use crate::exposure::{Use, implementor};
use crate::queries::{ScopeEntry, ScopeKind};
use crate::{closure_inputs, takes_closure};
use proverb_typed::SizeMember;

mod by;
pub(crate) mod chain;
mod const_fn;
mod decided;
pub(crate) mod deref;
mod handles;
pub(crate) use decided::decider_site;
mod macros;
pub(crate) use macros::{derive_options, simple_computation};
mod patterns;
mod pointers;
pub(crate) mod props;
pub(crate) mod strategy;
mod type_applications;
mod unsized_types;
mod unused;
pub(crate) mod usefulness;
use crate::items::{
    AdtKind, AdtSig, Filled, FnId, FnSig, Generic, GenericKind, ImplId, Lower, Mode, Reader, Sigs,
    SomeAt, TraitApplication, index_binding, is_type_node, last_args, last_segment, segments,
    std_name, written_generics,
};
use crate::ty::{
    FastMap, HIDDEN_COPY, HIDDEN_LINEAR, HIDDEN_LOCAL, HIDDEN_LOGICAL, IntTy, Interner, Kind, List,
    Named, Std, Store, Ty, Types,
};
pub(crate) use by::operation;
use proverb_resolve::names::Standing;
use proverb_resolve::{Def, FileId, ItemId, ItemKind, Vis};
use proverb_syntax::diag::{Edit, Help, Invented};
use proverb_syntax::expansion::is_closure_generic;
use proverb_syntax::{Diagnostic, Kind as K, Node, Source, Span};

/// The parts of a function's result that are themselves proofs, where
/// `final!` may stand (`fn.contract.final`). A proof inside another type,
/// `Option<@(..)>`, is not one: its holder could read it at any time.
fn result_proofs(decl: Node<'_>) -> Vec<Node<'_>> {
    let Some(ret) = decl.child(K::Ret) else {
        return vec![];
    };
    if let Some(proof) = ret.proof_annotation() {
        return vec![proof];
    }
    if let Some(named) = ret.child(K::NamedRet) {
        return named
            .children()
            .filter_map(Node::proof_annotation)
            .collect();
    }
    let tuple = ret.child(K::TupleType).map(Node::unparenthesized_type);
    tuple
        .into_iter()
        .filter(|t| t.kind() == K::TupleType)
        .flat_map(Node::children)
        .map(|part| {
            if is_type_node(part.kind()) {
                part.unparenthesized_type()
            } else {
                part
            }
        })
        .filter(|part| part.kind() == K::ProofType)
        .collect()
}

/// Own generic arguments, excluding arguments of the receiver or trait.
pub(crate) fn written_call_args(n: Node<'_>) -> Option<Node<'_>> {
    if n.kind() == K::MethodCall {
        n.child(K::GenericArgs)
    } else if matches!(
        n.kind(),
        K::BinExpr | K::PrefixExpr | K::AssignExpr | K::DerefExpr
    ) {
        None // An operand's type arguments belong to the operand.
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

/// The largest tuple std gives comparison impls (gen.std.tuple-impl).
const MAX_COMPARABLE_TUPLE: usize = 12;

/// A literal's suffix.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Suffix {
    Int(IntTy),
    Float(u8),
}

pub(crate) fn text_literal(token: &str) -> bool {
    token.starts_with('"') || token.starts_with("r\"")
}

/// Keep the suffix even when the magnitude exceeds u128, so the range
/// diagnostic can name the written type.
fn integer_literal(text: &str) -> Option<(Option<u128>, Option<Suffix>)> {
    let s: String = text.chars().filter(|c| *c != '_').collect();
    let (value, suffix) = proverb_syntax::integer_parts(&s);
    let suffix = match suffix {
        "" => None,
        "f32" => Some(Suffix::Float(32)),
        "f64" => Some(Suffix::Float(64)),
        s => Some(Suffix::Int(IntTy::from_name(s)?)),
    };
    Some((value, suffix))
}

pub(crate) fn int_value(text: &str) -> Option<(u128, Option<Suffix>)> {
    let (value, suffix) = integer_literal(text)?;
    Some((value?, suffix))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum VarKind {
    Any,
    Int,
    Float,
    /// what follows `by`: a proof or a strategy, which its type tells
    /// (`logic.prove.strategy`)
    Evidence,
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
    /// the type of a constant or a static
    Declared,
    Param(&'r str),
    GenericParam(&'r str),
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
            Reason::Declared => format!("declared as `{want}`"),
            // a function pointer's parameters have no names
            Reason::Param("") | Reason::GenericParam("") => format!("the parameter is `{want}`"),
            Reason::Param(name) | Reason::GenericParam(name) => {
                format!("the parameter `{name}` is `{want}`")
            }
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

/// A `_`, or a `prove!(_) by e`, whose place does not yet say that a proof
/// is expected there.
#[derive(Clone, Copy, Debug)]
struct OpenHole {
    span: Span,
    ty: Ty,
    prove: bool,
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
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
enum Origin {
    Param,
    Receiver,
    /// a `needs` entry
    Need,
    /// A permission bound by the contract, without a `let mut` slot.
    ContractPermission,
    /// a named result
    Result,
    /// `let x = e;` or a pattern of one
    Let,
    /// `let x = &p;`
    Alias,
    /// a binding of a `match` on a borrow
    Match,
}

/// What `<T as Tr>::f` names.
struct QualifiedMember<'r> {
    name: Node<'r>,
    /// The trait's own declaration of it.
    declared: FnId,
    /// `T` and the arguments of `Tr`.
    actual: Vec<Ty>,
    /// The implementation, where no bound says that there is one.
    implementation: Option<ImplId>,
}

/// What a method's name finds.
enum Method {
    Fn(FnId, Option<ImplId>),
    /// one exists, and its signature is not declared to this stage
    Unknown,
    /// none; the error is reported
    Missing,
    /// one the compiler declares, about the size of the type's values
    Size(SizeMember),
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
    /// where the loop starts, for a value that a `break` takes out of it
    start: u32,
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
    block_tail(block).filter(|e| is_entries_after_value(*e))
}

/// A block directly supplying a generated arm retains its proof locals
/// until the arm's final value and entries have both been checked.
pub(crate) fn generated_arm_block(block: Node<'_>) -> bool {
    block.parent().is_some_and(|arm| {
        arm.kind() == K::MatchArm
            && arm.parent().is_some_and(|p| p.kind() == K::TemplateExpr)
            && exprs(arm)
                .last()
                .is_some_and(|n| n.index() == block.index())
    })
}

/// Each expression that a function's body ends in, or a `return`'s value:
/// the last ones of the blocks and branches inside `e`
/// (`fn.contract.tail.branches`).
pub(crate) fn each_last<'a>(e: Node<'a>, found: &mut impl FnMut(Node<'a>)) {
    each_exit(e, false, found);
}

/// Include implicit unit exits when checking whether every path carries
/// evidence. A diverging block has no such exit, as its checked type shows.
pub(crate) fn each_exit<'a>(e: Node<'a>, implicit: bool, found: &mut impl FnMut(Node<'a>)) {
    match e.kind() {
        K::Block => {
            if let Some(tail) = block_tail(e) {
                each_exit(tail, implicit, found);
            } else if implicit {
                found(e);
            }
        }
        K::ParenExpr => {
            for inner in exprs(e) {
                each_exit(inner, implicit, found);
            }
        }
        K::UsingExpr => {
            if let Some(&body) = exprs(e).get(1) {
                each_exit(body, implicit, found);
            }
        }
        K::IfExpr => {
            if implicit && e.child(K::Else).is_none() {
                found(e);
            }
            let parts = e.children().filter(|c| !c.is_token());
            for branch in parts.skip(1) {
                each_exit(branch, implicit, found);
            }
        }
        K::MatchExpr => {
            for arm in e.children().filter(|c| c.kind() == K::MatchArm) {
                if let Some(body) = arm.children().filter(|c| is_expr(c.kind())).last() {
                    each_exit(body, implicit, found);
                }
            }
        }
        // the entries of `&x # (p)` and `*x # (p)` belong to the exit
        K::RefExpr | K::DerefExpr => match first_expr(e) {
            Some(v) if is_entries_after_value(v) && e.child(K::DotStar).is_none() => found(v),
            _ => found(e),
        },
        _ => found(e),
    }
}

/// The operation whose outputs `let y # (..) = init;` names: `init`
/// without the entries passed to it or parentheses around it, which make
/// no difference (`fn.contract.explicit`).
pub(crate) fn outermost_call(mut init: Node<'_>) -> Node<'_> {
    while matches!(init.kind(), K::WithPerms | K::ParenExpr)
        && let Some(inner) = first_expr(init)
    {
        init = inner;
    }
    init
}

/// The expression that ends a block and is its value, with no `;` after it.
pub(crate) fn block_tail(block: Node<'_>) -> Option<Node<'_>> {
    let last = block.children().filter(|c| !c.is_token()).last()?;
    if last.kind() != K::ExprStmt {
        return Some(last);
    }
    if last.children().any(|c| c.kind() == K::Semi) {
        return None;
    }
    last.children().find(|c| !c.is_token())
}

/// Whether `e` is `v # (..)` after a `v` that is not a call: entries
/// passed at an exit, not a call's own.
pub(crate) fn is_entries_after_value(e: Node<'_>) -> bool {
    e.kind() == K::WithPerms
        && first_expr(e)
            .is_some_and(|v| !matches!(v.kind(), K::CallExpr | K::MethodCall | K::DerefExpr))
}

/// What a body's check found.
#[derive(Default)]
pub struct FnResult {
    pub(crate) exposure: Vec<Use>,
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
    pub(crate) generated_read: Option<u32>,
    pub(crate) dispatch: crate::declaring_calls::Dispatch,
    /// For a function with a `Some` result: the type each opaque type of
    /// it hides, at the function's own parameters (`gen.some.result`).
    pub hidden: Option<HiddenTypes>,
}

/// References between opaque results, including type arguments.
pub(crate) fn opaque_refs(sigs: &Sigs) -> FastMap<FnId, Vec<FnId>> {
    fn mentions(store: &Interner, t: Ty, out: &mut Vec<FnId>) {
        let kind = store.kind(t);
        if let Kind::Opaque(f, _, _) = kind
            && !out.contains(&f)
        {
            out.push(f);
        }
        for part in kind.parts(|l| store.global_list(l)) {
            mentions(store, part, out);
        }
    }
    let mut direct: FastMap<FnId, Vec<FnId>> = FastMap::default();
    for (&f, types) in &sigs.hidden {
        let mut out = Vec::new();
        for &t in types {
            mentions(&sigs.interner, t, &mut out);
        }
        direct.insert(f, out);
    }
    direct
}

/// Each function whose `Some` result hides a type that holds an opaque
/// type of the function itself, directly or through the hidden types of
/// other functions (`gen.some.result`): reported at the function.
pub(crate) fn own_results(sigs: &Sigs) -> Vec<(FnId, FileId, Diagnostic)> {
    let direct = opaque_refs(sigs);
    let mut found = Vec::new();
    for &f in direct.keys() {
        let mut parents = FastMap::default();
        let mut pending = vec![f];
        'search: while let Some(g) = pending.pop() {
            for &next in direct.get(&g).into_iter().flatten() {
                if next == f {
                    let mut path = vec![f, g];
                    while *path.last().unwrap() != f {
                        path.push(parents[path.last().unwrap()]);
                    }
                    path.reverse();
                    found.push((f, path));
                    break 'search;
                }
                if let std::collections::hash_map::Entry::Vacant(e) = parents.entry(next) {
                    e.insert(g);
                    pending.push(next);
                }
            }
        }
    }
    found.sort_by_key(|(f, _)| f.0);
    found
        .into_iter()
        .map(|(f, path)| {
            let sig = &sigs.fns[f.0 as usize];
            let mut note = String::from("the type a `Some` result hides is known from the function and the call's arguments; a type that holds the result itself would have no end");
            if path.len() > 2 {
                let names = path.iter().map(|id| sigs.fns[id.0 as usize].name.as_str()).collect::<Vec<_>>();
                note.push_str(&format!(" ({})", names.join(" -> ")));
            }
            (
                f,
                sig.file,
                Diagnostic::new(
                    codes::SOME_RESULT,
                    format!("`{}` hides a type that holds its own result", sig.name),
                    sig.ret_span.unwrap_or(sig.name_span),
                    "hidden here",
                )
                .note(note)
                .help("hide a type that does not hold a value this function returns"),
            )
        })
        .collect()
}

/// Types in an arena of their own, which names nothing outside it.
pub struct HiddenTypes {
    pub arena: Interner,
    pub types: Vec<Ty>,
}

impl HiddenTypes {
    /// `types`, read from `from`, in an arena of their own.
    pub(crate) fn new(from: crate::ty::View<'_>, types: &[Ty]) -> Self {
        let mut arena = Interner::default();
        let mut memo = FastMap::default();
        let types = types
            .iter()
            .map(|&t| crate::ty::import_type(&mut arena, from, t, &mut memo))
            .collect();
        HiddenTypes { arena, types }
    }

    pub(crate) fn view(&self) -> crate::ty::View<'_> {
        crate::ty::View {
            global: &self.arena,
            local: &self.arena,
        }
    }
}

/// Primitive operations written as calls. Resolution is complete here:
/// later stages need neither the method spelling nor another lookup.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum BuiltinOp {
    ArraySnapshots,
    ArraySize,
    SequenceUpdate,
    SequenceSplice,
    Element,
    Length,
    CharFrom,
    FloatFromBits,
    FloatToBits,
    SnapshotValue,
    RequireField,
    HasAttribute(ItemId),
    GetAttribute(ItemId),
    /// A size declaration of a type, whose operand is the callee's path: the
    /// type is that path's, and as a value the call is the path itself.
    Size(SizeMember),
}

/// The types found in one body, for the stages after this one: of each
/// expression, by its node in the file's tree, and of each local, by the
/// token that declares it. A type made for the body alone is in `local`.
#[derive(Default, Clone)]
pub struct Body {
    pub local: Interner,
    pub exprs: FastMap<u32, Ty>,
    /// A projection before choosing its private representation. Ownership
    /// checks must still use the public bounds of the receiver.
    pub source_projections: FastMap<u32, Ty>,
    /// What each pattern takes apart.
    pub pats: FastMap<u32, Ty>,
    pub locals: FastMap<u32, BodyLocal>,
    /// Resolved declaration and inferred arguments retained for elaboration.
    pub calls: FastMap<u32, BodyCall>,
    /// The steps that a dot or an index leaves out before its last one, in
    /// order, each with the type of the place it yields. The last one is in
    /// `calls`, by the same token (`ops.deref.auto`).
    pub chains: Chains,
    /// Concrete dictionaries needed by checked calls and operators in this body.
    pub implementations: Vec<ImplId>,
    /// Opaque arguments fixed by the inputs or by the use of the result.
    pub call_input_indices: FastMap<u32, Vec<usize>>,
    /// The names a `let` gives to what a block or a form with branches hands
    /// on (`fn.contract.tail`).
    pub passed_names: Vec<PassedName>,
    /// Primitive operation and operand node, indexed by call.
    pub builtins: FastMap<u32, (BuiltinOp, u32)>,
    /// The logic fn each name of a `names!` is, by the name's node.
    pub names: FastMap<u32, FnId>,
    /// Each scope a `using` block enters (`ops.using.head`), by the node
    /// the scope is named by: the block's statement, or a component of a
    /// tuple of places.
    pub scopes: FastMap<u32, ScopeEntry>,
    /// The expressions of logical code whose `bool` value stands where a
    /// proposition is expected, and is the proposition `b === true`
    /// (`types.logical.bool`), sorted.
    pub props: Vec<u32>,
    /// The expressions of logical code whose `Int` value stands where a
    /// `Nat` is expected: each is converted by std's `to_nat`, its proof
    /// left to search (`types.logical`; issues/narrowing-conversions.md),
    /// sorted.
    pub to_nat: Vec<u32>,
    /// The expressions of run-time code whose value stands where a number of
    /// the logic is expected, and is read as its model
    /// (`types.logical.model.structural`), sorted.
    pub models: Vec<u32>,
    /// The expressions of run-time code whose value is a `Nat`, or has one
    /// as its model, and stands where an `Int` is expected, sorted.
    pub to_int: Vec<u32>,
    /// The constant expressions and names of statics that stand where a
    /// `Static` is expected, and form a handle to their value
    /// (`types.static.form`), sorted.
    pub handles: Vec<u32>,
    /// The type arguments of each declared proposition applied in logical
    /// code, by the application's node.
    pub prop_types: FastMap<u32, Vec<Ty>>,
    /// The `needs` entries and the names of proofs that nothing in the
    /// source names, by declaring token, sorted: whether a proof found by
    /// search uses each is elaboration's to say (RFC 0050 U2).
    pub unwritten: Vec<u32>,
    /// The hidden types the body takes apart (`gen.any.destructure`), each
    /// a generic parameter after the signature's, by parameter index.
    pub opened: Vec<BodyOpened>,
    /// Each type parameter a `let`'s `Some` makes, with the type it hides
    /// (`gen.some.let`), by parameter, with its Copy and ?Discard marks.
    pub let_hidden: Vec<(u32, Ty, bool, bool)>,
    /// Fully resolved trait value constructions, sorted by call node.
    /// A missing entry cannot be elaborated.
    pub constructions: Vec<BodyConstruction>,
}

/// Inferred witnesses and evidence for one `Any` constructor or alias
/// (`gen.any.construct`, `core.check.evidence`).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct BodyConstruction {
    pub node: u32,
    /// One per binder, in declaration order.
    pub witnesses: Vec<Ty>,
    /// One per trait bound, in binder order then bound order.
    pub impls: Vec<CallImpl>,
}

/// An entry that an expression leaves in scope where it stands.
#[derive(Clone, Copy)]
struct Passed<'r> {
    /// The call that gives it, the first where branches meet, and its
    /// position in the callee's `gives`.
    call: u32,
    position: usize,
    /// The file and node of its declaration.
    entry: (u32, u32),
    label: Option<&'r str>,
    /// Whether it has left a form with branches.
    merged: bool,
    /// `None` for a proof, whose proposition elaboration knows.
    ty: Option<Ty>,
}

/// Why an entry given inside a block or a form with branches does not leave
/// it (`fn.contract.tail`).
enum Stays<'r> {
    Differ,
    /// It is a place, or tells of one, whose access ends inside.
    Place,
    /// It is about this local, which ends inside.
    Mentions(&'r str),
}

impl Stays<'_> {
    /// The error of a `let` whose `#` list `list` names such an entry.
    fn diagnostic(&self, list: Node<'_>) -> Diagnostic {
        let (message, help) = match self {
            Stays::Differ => (
                "the branches do not give the same proofs or permissions, so a `let` cannot name them".to_owned(),
                "name what a branch gives in a `let` inside the branch, and make it a part of the branch's value",
            ),
            Stays::Place => (
                "a borrowed entry does not leave the block that it is given in".to_owned(),
                "name it in a `let` inside the block, and use it there",
            ),
            Stays::Mentions(name) => (
                format!("what this `let` names mentions `{name}`, which ends with the block"),
                "declare that local before the block, or name the proof in a `let` inside the block",
            ),
        };
        Diagnostic::new(codes::WRONG_COUNT, message, list.span(), "named here").help(help)
    }
}

/// A name for an entry that the form at `form` hands on: the entry of the first path
/// that reaches the form's end, by the call that gives it and its position
/// in the callee's `gives`, and the declaring token.
#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct PassedName {
    pub form: u32,
    pub call: u32,
    pub position: usize,
    pub token: u32,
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
        let nested = match self {
            CallImpl::Bound(_) => return,
            CallImpl::Impl { id, nested, .. } => {
                into.push(*id);
                nested
            }
            CallImpl::Builtin { nested, .. } => nested,
        };
        for n in nested {
            n.collect_impls(into);
        }
    }

    /// The same, with every type mapped; `None` if one does not map.
    pub(crate) fn map_types(&self, f: &mut impl FnMut(Ty) -> Option<Ty>) -> Option<CallImpl> {
        Some(match self {
            CallImpl::Bound(a) => CallImpl::Bound(a.map_types(f)?),
            CallImpl::Builtin { goal, nested } => CallImpl::Builtin {
                goal: goal.map_types(f)?,
                nested: nested
                    .iter()
                    .map(|c| c.map_types(f))
                    .collect::<Option<_>>()?,
            },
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
            CallImpl::Builtin { goal, nested } => CallImpl::Builtin {
                goal: TraitApplication {
                    interface: trait_of(goal.interface)?,
                    receiver: goal.receiver,
                    arguments: goal.arguments.clone(),
                },
                nested: nested
                    .iter()
                    .map(|c| c.map_names(trait_of, impl_of))
                    .collect::<Option<_>>()?,
            },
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

const CMP_PARTIAL_EQ: &str = "cmp.partial_eq";
const CMP_EQ: &str = "cmp.eq";
const CMP_PARTIAL_ORD: &str = "cmp.partial_ord";
const CMP_ORD: &str = "cmp.ord";

/// The trait and member an operator calls on a type that compares through
/// its own implementation (`ops.trait.compare`): `==` and `!=` call `eq`
/// (`!=` negating it), `<`, `<=`, `>`, `>=` call `lt`, `le`, `gt`, `ge`.
fn comparison_member(op: &str) -> (&'static str, &'static str) {
    match op {
        "<" => (CMP_PARTIAL_ORD, "lt"),
        "<=" => (CMP_PARTIAL_ORD, "le"),
        ">" => (CMP_PARTIAL_ORD, "gt"),
        ">=" => (CMP_PARTIAL_ORD, "ge"),
        _ => (CMP_PARTIAL_EQ, "eq"),
    }
}

/// The operator trait of `std::ops` and its member that an operator calls
/// on a type that is not built in (`ops.trait`, `ops.trait.assign`):
/// `op` is a binary or compound assignment operator, or, with `prefix`, a
/// prefix one.
pub(crate) fn operator_member(op: &str, prefix: bool) -> Option<(&'static str, &'static str)> {
    Some(match (op, prefix) {
        ("-", true) => ("Neg", "neg"),
        ("!", true) => ("Not", "not"),
        (_, true) => return None,
        ("+", _) => ("Add", "add"),
        ("-", _) => ("Sub", "sub"),
        ("*", _) => ("Mul", "mul"),
        ("/", _) => ("Div", "div"),
        ("%", _) => ("Rem", "rem"),
        ("&", _) => ("BitAnd", "bitand"),
        ("|", _) => ("BitOr", "bitor"),
        ("^", _) => ("BitXor", "bitxor"),
        ("<<", _) => ("Shl", "shl"),
        (">>", _) => ("Shr", "shr"),
        ("+=", _) => ("AddAssign", "add_assign"),
        ("-=", _) => ("SubAssign", "sub_assign"),
        ("*=", _) => ("MulAssign", "mul_assign"),
        ("/=", _) => ("DivAssign", "div_assign"),
        ("%=", _) => ("RemAssign", "rem_assign"),
        ("&=", _) => ("BitAndAssign", "bitand_assign"),
        ("|=", _) => ("BitOrAssign", "bitor_assign"),
        ("^=", _) => ("BitXorAssign", "bitxor_assign"),
        ("<<=", _) => ("ShlAssign", "shl_assign"),
        (">>=", _) => ("ShrAssign", "shr_assign"),
        _ => return None,
    })
}

/// Whether every implementation named is one of `count`.
fn retain_implementations(into: &mut Vec<ImplId>, selected: impl IntoIterator<Item = ImplId>) {
    for id in selected {
        if !into.contains(&id) {
            into.push(id);
        }
    }
}

#[derive(Debug, Clone)]
pub struct BodyCall {
    /// Argument position, literal node (possibly at a local binding),
    /// and trait inputs instantiated in the caller's inference arena.
    pub callback_inputs: Vec<(usize, u32, Vec<Ty>)>,
    pub function: FnId,
    /// Declared arguments followed by the resolved projected receivers.
    pub arguments: Vec<Ty>,
    /// The type of each permission entry of the callee's contract at this
    /// call, in signature slot order: its type at the call's arguments, with
    /// the projections known here replaced by their values.
    pub contract: Vec<Ty>,
    /// Written output names, by position in `gives` and declaring token.
    pub output_names: Vec<(usize, u32)>,
    /// What meets each bound of the callee, in the order of its
    /// `bounds`; `None` when this stage could not find it.
    pub impls: Option<Vec<CallImpl>>,
    /// Each later finding of a logical parameter by a proof argument
    /// (`logic.call.infer.agree`): the parameter's position among the
    /// callee's parameters, the generic's index, and the found term's node.
    pub agreements: Vec<(u32, u32, u32)>,
}

/// By node, the steps before its last one, each with the type it leads to.
pub type Chains = FastMap<u32, Vec<(BodyCall, Ty)>>;

/// The calls of a body by their node, and apart from them the steps before
/// the last one at each node that has a type `between` its steps. The steps
/// of a node come in order.
pub(crate) fn separate_chains(
    all: impl IntoIterator<Item = (u32, BodyCall)>,
    between: FastMap<u32, Vec<Ty>>,
) -> (FastMap<u32, BodyCall>, Chains) {
    let mut calls = FastMap::default();
    let mut earlier: FastMap<u32, Vec<BodyCall>> = FastMap::default();
    for (n, call) in all {
        if let Some(before) = calls.insert(n, call)
            && between.contains_key(&n)
        {
            earlier.entry(n).or_default().push(before);
        }
    }
    let chains = between.into_iter().map(|(n, types)| {
        let mut made = earlier.remove(&n).unwrap_or_default();
        // those of an earlier look at the same expression come first
        let made = made.split_off(made.len().saturating_sub(types.len()));
        (n, made.into_iter().zip(types).collect())
    });
    (calls, chains.collect())
}

/// What meets one requirement of a call.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum CallImpl {
    /// A bound of the caller, or one it implies: the requirement, in the
    /// caller's terms.
    Bound(TraitApplication),
    /// An implementation at these arguments, with what meets each of its
    /// own bounds. After its parameters' come the associated types its
    /// bounds are on (`items::impl_projected`).
    Impl {
        id: ImplId,
        args: Vec<Ty>,
        nested: Vec<CallImpl>,
    },
    /// The implementation the compiler provides for a tuple
    /// (`gen.scope.tuple`, `perm.fungible.builtin`): the requirement, with
    /// what gives each component the same trait.
    Builtin {
        goal: TraitApplication,
        nested: Vec<CallImpl>,
    },
}

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct BodyLocal {
    /// The source binding may hide a linear value even when its representation is plain.
    pub opaque_linear: bool,
    pub ty: Ty,
    /// owned, or held by `&` or `&mut`
    pub mode: Mode,
    pub mutable: bool,
}

pub(crate) struct Cx<'r> {
    pub foreign: &'r crate::foreign::Values<'r>,
    pub reader: Reader<'r>,
    pub sigs: &'r Sigs,
    /// keep the types found: of each local, to be shown, and of each
    /// expression, for the stages after this one
    pub locals: bool,
    /// Checking the original function of a resolved module template.
    /// Only this pass sees declaration queries instead of placed values.
    pub module_template: bool,
    /// Reserve lexical captures before the derive headers exist. This
    /// provisional pass never supplies an executable reader.
    pub capture_only: bool,
    /// some implementation's bound fixes an associated type,
    /// `impl<I: Tr<N = U>> ..`, which each use of it must meet
    pub impl_conditions: bool,
    /// `Ref` and `RefMut`, which a `using` head sees through
    pub shared_reference: Option<ItemId>,
    pub mutable_reference: Option<ItemId>,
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

struct ContractResult {
    call: u32,
    index: usize,
    ty: Ty,
    at: Span,
    function: String,
    param: String,
}

#[derive(Clone, Copy)]
enum ProtectedField {
    Reference(ItemId),
    Metadata(&'static str),
}

/// A `let` with a `Some` type: where it was written, its stated type and
/// each binder's parameter with the variable its initializer fixed.
type LetSome = (Span, Ty, Vec<(u32, Ty)>);

struct Fcx<'c, 'r> {
    /// What a returned value is checked against: the result type with
    /// each opaque type of the function's own `Some` a variable, whose
    /// solution is its hidden type (`gen.some.hide`, `gen.some.result`).
    ret: Ty,
    /// those variables, by binder, and the function
    hiding: Vec<Ty>,
    hiding_fn: Option<FnId>,
    /// Each `Some` a `let` states (`gen.some.let`): where, the `Some`
    /// type, and for each binder its parameter in the extended scope and
    /// the variable its hidden type is found in.
    let_somes: Vec<LetSome>,
    cx: &'c Cx<'r>,
    /// the written references of the signature and the body that took
    /// defaults
    filled: Vec<Filled>,
    /// the explicit parameters of calls that take their defaults if the
    /// body's inference leaves them unfixed (`gen.param.default.call`)
    call_defaults: Vec<CallDefault>,
    // Contract arguments supplied by the result. Keep the call site until
    // later uses have constrained the variable (fn.contract.determined).
    contract_results: Vec<ContractResult>,
    /// the places that closures borrow, for which a call could not tell the
    /// type yet: the argument, its type and what the closure's interface
    /// says it is
    closure_places: Vec<(Node<'r>, Ty, Ty)>,
    /// what an expression's type took from a default, said by a
    /// diagnostic about it
    default_notes: FastMap<u32, String>,
    file: FileId,
    text: &'r proverb_syntax::SourceText,
    /// the scope: the function's signature, extended in a body by the
    /// types each destructure of a trait value introduces
    f: std::borrow::Cow<'r, FnSig>,
    /// the function's signature as declared
    sig: &'r FnSig,
    /// A computed entry or helper checks its body with the written code types.
    computing_code: bool,
    field_quote: Option<Span>,
    /// A direct entry of a stored, heterogeneous element list.
    stored_element: Option<u32>,
    /// in a struct's scope, the types of its fields, for a later field's
    /// type taking an earlier field as a logical argument
    field_tys: Vec<Ty>,
    tys: Types<'r>,
    vars: Vec<Var>,
    locals: FastMap<u32, Local>,
    /// the open types already reported, or left to elaboration
    /// (`gen.infer.known`)
    open_known: Vec<Ty>,
    /// the expression of each statement of running code whose value nothing
    /// uses, with its type (`ops.statement.value`)
    ignored: Vec<(Span, Ty)>,
    closure_initializers: FastMap<u32, Node<'r>>,
    /// The `@(..)` written for a proof local of this body, by its
    /// declaring token: its stated proposition (`logic.call.infer.proposition`).
    stated: FastMap<u32, u32>,
    loops: Vec<LoopCx<'r>>,
    /// The carriers of the try blocks around, innermost last: where a `?`
    /// goes (`ops.try.control`).
    try_targets: Vec<Ty>,
    /// with the file each is in
    diags: Vec<(FileId, Diagnostic)>,
    /// integer literals to hold to their type's range: where, the type,
    /// the value with its sign
    literals: Vec<(Span, Ty, Option<u128>, bool)>,
    /// Repetition uses the element's source class after inference.
    repeats: Vec<(Span, Ty, Ty)>,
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
    /// `Body::scopes`
    scopes: Vec<(u32, ScopeEntry)>,
    /// `Body::unwritten`
    unwritten: Vec<u32>,
    calls: Vec<(u32, FnId, Vec<Ty>)>,
    /// Those of `calls` that take the address of an `extern fn`.
    extern_addresses: Vec<u32>,
    /// Each type that the body writes or makes a value of, with its place:
    /// its arguments must be what its declaration asks for
    /// ([`Self::body_applications`]).
    applied: Vec<(Ty, Span)>,
    /// What each parameter of a call stands for in its signature's types,
    /// by the call's node, where the call's `needs` entries mention one
    /// (`types.param.index`, `fn.contract.entries`)
    call_values: FastMap<u32, Vec<Ty>>,
    /// Only this call receives the written evidence. Calls nested in
    /// its arguments still have to determine their own contract indices.
    contract_call: Option<(u32, Node<'r>)>,
    /// The value whose outputs the `let` being checked names: the calls and
    /// types in it are kept for [`Self::bind_given_outputs`].
    named_value: Option<Span>,
    /// the iterator the `for` loop being checked steps (`ops.for.iter`)
    for_iterator: Option<Ty>,
    /// The place under assignment or an explicit exclusive loan.
    /// The last `model!(x)` of a declared model, and the type of `x`.
    model_operand: Option<(u32, Ty)>,
    mutable_place: Option<u32>,
    /// Each step to the value that another leads to, by the expression that
    /// writes it or leaves it out (`ops.deref`).
    steps: deref::Steps,
    /// A mutable binding cannot make these projections writable.
    protected_fields: Vec<(u32, ProtectedField)>,
    /// the tails `v # (p)` of loops' `else` blocks about to be checked,
    /// with the loop's `gives` (`ops.loop.gives`)
    exit_tails: Vec<(u32, Option<Node<'r>>)>,
    /// the results `v # (p)` that pass the function's own `gives`: its
    /// body's tail and a `return`'s value (`fn.contract.return`)
    return_tails: Vec<u32>,
    call_input_indices: FastMap<u32, Vec<usize>>,
    call_output_names: FastMap<u32, Vec<(usize, u32)>>,
    call_agreements: FastMap<u32, Vec<(u32, u32, u32)>>,
    /// Each call through a function pointer, with the parameters and entries
    /// of the pointer's type.
    pointer_calls: Vec<(u32, List)>,
    passed_names: Vec<PassedName>,
    /// Set where [`Self::call_impls`] stops at a bound of an implementation
    /// that nothing meets, not at something it cannot represent.
    unmet: bool,
    builtins: FastMap<u32, (BuiltinOp, u32)>,
    /// the logic fn each name of a `names!` is, by the name's node
    names: FastMap<u32, FnId>,
    /// inside a closure that is the strategy after `by`, where `names!` is
    /// written (`logic.strategy.names`)
    names_allowed: bool,
    /// where a `bool` stands for a proposition
    props: Vec<u32>,
    to_nat: Vec<u32>,
    /// `Body::models`
    models: Vec<u32>,
    /// `Body::handles`
    handles: Vec<u32>,
    /// `Body::to_int`
    to_int: Vec<u32>,
    /// `Body::prop_types`
    prop_types: Vec<(u32, Vec<Ty>)>,
    /// the declared proposition whose arms are being checked
    declaring: Option<props::Declaring<'r>>,
    /// what the pattern being checked takes apart, where it is written
    matched: Option<Node<'r>>,
    lending_blocks: FastMap<u32, Span>,
    /// what each name `using<k>` gives a key is as an index: the block's
    /// `ScopedIndex` or `ScopeKey`
    named_scope_keys: FastMap<u32, Ty>,
    lexical_block: Option<Span>,
    normalizations: FastMap<Ty, Ty>,
    /// checking logical code: a proposition, a quantifier, a proof
    logic: bool,
    /// the types of the parameters written without one of each proof closure
    /// being checked (`logic.prop.forall`)
    hypotheses: Vec<Ty>,
    /// integer literals of logical code, which are `Nat`s unless something
    /// fixes another type (`types.logical`)
    logic_literals: Vec<(Ty, bool)>,
    /// each `_` that nothing expected to be a proof where it was checked,
    /// with its type: reported in [`Self::finish`] unless inference made
    /// it a proof (`types.tuple.dependent`)
    open_holes: Vec<OpenHole>,
    /// the sites of the equations that a `decide!` being checked decides,
    /// and each one checked with the type it compares (`logic.decide.forms`)
    deciding: Vec<u32>,
    decided: Vec<(u32, Ty)>,
    /// checking the operation before a `by`: each type is recorded, for
    /// what it owes (`ops.by.ops`)
    by_operands: bool,
    /// The type a constructor about to be checked is expected to have,
    /// where that is the structural model of a runtime struct or enum
    /// (RFC 0044 T6): its arguments are found there, and its parts read
    /// at their models.
    model_expected: Option<Ty>,
    /// The type a call about to be checked is expected to have, where the
    /// payload of a variant written there is checked against it
    /// ([`Self::expects_payload`]).
    payload_expected: Option<Ty>,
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
    /// Prefix of the openings which appear in the signature.
    signature_unfolds: usize,
    /// First body call of a logical definition, after its signature.
    definition_calls: Option<usize>,
    exposure: Vec<Use>,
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

pub(crate) fn is_expr(k: K) -> bool {
    !k.is_token()
        && !matches!(
            k,
            K::Error
                | K::Args
                | K::UsingKey
                | K::MatchArm
                | K::MacroOption
                | K::FieldInit
                | K::PathSeg
                | K::GenericArgs
                | K::ValueArgs
                | K::Params
                | K::ClosureParam
                | K::Needs
                | K::Gives
                | K::PermBinds
        )
        && !is_pattern(k)
        && !crate::items::is_type_node(k)
}

pub(crate) fn is_pattern(k: K) -> bool {
    matches!(
        k,
        K::WildPat
            | K::MacroPat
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

/// Whether a block statement is code that runs: an expression with
/// something in it, or a `let`, never a declaration.
fn runs(s: Node<'_>) -> bool {
    match s.kind() {
        K::ExprStmt => s.children().any(|c| is_expr(c.kind())),
        K::LetStmt => true,
        _ => false,
    }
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
            | K::TryBlockExpr
            | K::AsmExpr
    )
}

/// Line up written evidence with the callee's slots. Inference, argument
/// checking and typed export must agree about omitted and named entries.
pub(crate) fn contract_inputs<'a>(
    call: Node<'a>,
    text: &str,
    sig: &FnSig,
) -> Result<Vec<Option<Node<'a>>>, &'static str> {
    if let Some(args) = call.child(K::Args) {
        return Ok(args
            .children()
            .filter(|child| is_expr(child.kind()))
            .map(Some)
            .collect());
    }
    let named = call.child(K::NamedPerms).ok_or("`#` with no entries")?;
    let labels = sig
        .needs
        .iter()
        .map(|e| e.label.as_deref())
        .collect::<Vec<_>>();
    let slots = crate::items::contract_labels(named, text, &labels)
        .map_err(|_| "`#` entries with wrong labels")?;
    Ok(slots
        .into_iter()
        .map(|slot| slot.and_then(first_expr))
        .collect())
}

/// The expressions directly inside a node.
pub(crate) fn exprs(n: Node<'_>) -> Vec<Node<'_>> {
    n.children().filter(|c| is_expr(c.kind())).collect()
}

/// Whether an argument is written as a tuple of places, `(&p, &q)`
/// (`values.place.tuple`). `()` is the one of no places. A part may again be
/// such a tuple, and one that is neither is a proof about the places
/// (`values.place.tuple.proofs`).
pub(crate) fn is_place_tuple(argument: Node<'_>) -> bool {
    argument.kind() == K::TupleExpr && {
        let parts = exprs(argument);
        parts.is_empty()
            || parts
                .iter()
                .any(|&part| part.kind() == K::RefExpr || is_place_tuple(part))
    }
}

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
    let mut stmts = block.children().filter(|c| !c.is_token());
    let (Some(stmt), None) = (stmts.next(), stmts.next()) else {
        return false;
    };
    stmt.children()
        .find(|c| !c.is_token())
        .is_some_and(|e| e.kind() == K::RangeExpr && exprs(e).is_empty())
}

/// Portable bodies contain types, not permission to compute code. Recheck
/// the stage in the current module (including the helper set, options and
/// quote boundaries) before using a cached body for a private program.
pub(crate) fn private_stage(cx: &Cx<'_>, id: FnId) -> bool {
    let f = &cx.sigs.fns[id.0 as usize];
    let decl = cx.reader.node(f.file, f.node);
    let file = cx.reader.unrecorded().world.file(f.file);
    if !file.parsed.diags.is_empty() {
        return false;
    }
    let Some(code) = cx.sigs.computation(f, decl) else {
        return false;
    };
    macros::stages(cx, &code.signature(f), decl, true).is_ok()
}

pub(crate) fn check_fn(cx: &Cx<'_>, id: FnId) -> FnResult {
    check_body_at(cx, &cx.sigs.fns[id.0 as usize], Some(id))
}

pub(crate) fn check_body<'r>(cx: &Cx<'r>, f: &'r FnSig) -> FnResult {
    let id = cx
        .sigs
        .fns
        .iter()
        .position(|sig| std::ptr::eq(sig, f))
        .map(|i| FnId(i as u32));
    check_body_at(cx, f, id)
}
fn check_body_at<'r>(cx: &Cx<'r>, f: &'r FnSig, id: Option<FnId>) -> FnResult {
    let sigs = cx.sigs;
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
    let own = sigs.computation(f, decl).map(|code| code.signature(f));
    let f = own.as_deref().unwrap_or(f);
    if let Err(diagnostic) = macros::stages(cx, f, decl, own.is_some()) {
        // A missing member inside an unavailable operation is a more
        // precise error than rejecting the entire enclosing expression.
        // This path runs only after rejection. Discard all typed output,
        // including any other diagnostics, calls and generated reads.
        // private_stage still applies exactly the original admission rule.
        let mut diagnostic = *diagnostic;
        let op = diagnostic.primary.span;
        if own.is_some()
            && diagnostic.code == codes::MACRO_UNSUPPORTED
            && block.is_some_and(|b| b.span().start < op.start && op.end < b.span().end)
            && let Some((_, member)) = check_typed_body(cx, f, decl, block, true, id)
                .diags
                .into_iter()
                .find(|(file, d)| {
                    let at = d.primary.span;
                    *file == f.file
                        && d.code == codes::NO_MEMBER
                        && op.start <= at.start
                        && at.end <= op.end
                })
        {
            diagnostic = member;
        }
        // A helper excluded from the guest may still have a checked
        // signature. Prefer an argument staging error at its own source.
        // This is diagnostic recovery only, never a permission to run it.
        if own.is_some()
            && diagnostic.code == codes::MACRO_STAGE
            && let Some(block) = block
            && let Some(args) = block
                .subtree()
                .filter(|n| n.kind() == K::CallExpr)
                .find_map(|call| {
                    let token = last_segment(first_expr(call)?)?;
                    if token.span() != op {
                        return None;
                    }
                    let Def::Item(id) = cx.reader.def(f.file, token.index())? else {
                        return None;
                    };
                    let callee = &sigs.fns[sigs.fn_of_item.get(&id)?.0 as usize];
                    if callee.generics.is_empty() || cx.reader.item(id).kind != ItemKind::Fn {
                        return None;
                    }
                    call.child(K::Args).map(|a| a.span())
                })
            && let Some((_, argument)) = check_typed_body(cx, f, decl, Some(block), true, id)
                .diags
                .into_iter()
                .find(|(file, d)| {
                    let at = d.primary.span;
                    *file == f.file
                        && d.code == codes::MACRO_STAGE
                        && args.start <= at.start
                        && at.end <= args.end
                })
        {
            diagnostic = argument;
        }
        return FnResult {
            diags: vec![(f.file, diagnostic)],
            ..FnResult::default()
        };
    }
    if own.is_none() && decl.kind() == K::MacroItem {
        // The written result selects the template grammar. After a bad
        // result type the parser may only have saved the template's tokens.
        if matches!(sigs.interner.global_kind(f.ret), Kind::Error) {
            return FnResult::default();
        }
        if let Err(diagnostic) = macros::fixed(cx, f, decl) {
            return FnResult {
                diags: vec![(f.file, *diagnostic)],
                ..FnResult::default()
            };
        }
    }
    if let Some(diagnostic) = crate::foreign::function(&cx.reader, cx.foreign, f) {
        return FnResult {
            diags: vec![(f.file, diagnostic)],
            ..FnResult::default()
        };
    }
    check_typed_body(cx, f, decl, block, own.is_some(), id)
}

fn check_typed_body<'r>(
    cx: &Cx<'r>,
    f: &'r FnSig,
    decl: Node<'r>,
    block: Option<Node<'r>>,
    computing: bool,
    id: Option<FnId>,
) -> FnResult {
    // a constant's body is its initializer (`const.logical`)
    let written = if decl.kind() == K::ConstItem {
        decl.children()
            .skip_while(|c| c.kind() != K::Eq)
            .find(|c| is_expr(c.kind()))
    } else {
        block.filter(|b| !elided(*b))
    };
    // a logic fn's body is logical code (`logic.fn`)
    let logic = f.logic;
    let names = |tok: u32| cx.reader.def(f.file, tok);
    let mut fcx = Fcx::new(cx, f);
    fcx.computing_code = computing;
    if let Some(clause) = decl.child(K::WhereClause) {
        fcx.where_requirements(clause, &f.bounds);
    }
    fcx.signature_arguments();
    fcx.signature_sized();
    fcx.result_modes(decl);
    if !fcx.diags.is_empty() || (written.is_none() && !has_propositions(decl, &names)) {
        return FnResult {
            diags: fcx.diags,
            ..FnResult::default()
        };
    }
    fcx.bind_value_params();
    fcx.ret = fcx.f.ret;
    if written.is_some()
        && let Some(id) = id
    {
        fcx.hide_in_result(id);
    }
    fcx.params(decl);
    fcx.signature(decl);
    fcx.signature_unfolds = fcx.unfolds.len();
    fcx.measure(decl);
    fcx.decidable(decl);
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
        reason: if decl.kind() == K::ConstItem {
            Reason::Declared
        } else {
            Reason::Returns
        },
    });
    let sigs = cx.sigs;
    // The method body is checked in each constructor's lexical scope.
    // A reservation keeps only the dependencies needed to select it.
    if let Some(dependency) = sigs.method_dependency(f, body) {
        // Retain the dependency without inventing a runtime call. Its
        // subject dictionaries are selected after the batch is merged,
        // just like evidence for a field projection.
        if let Some(subject) = sigs.generated_subject(f.owner) {
            let _ = sigs.adts.get(&subject);
        }
        let mut checked = fcx.finish();
        checked.callees.push(dependency);
        if logic {
            checked.logical = checked.body.take();
        }
        return checked;
    }
    if logic {
        fcx.definition_calls = Some(fcx.calls.len());
        let ret = fcx.f.ret;
        if decl.kind() == K::ConstItem {
            // a logical constant's initializer, at its type (`const.logical`)
            fcx.logical(|s| {
                let exp = Exp { ty: ret, why };
                s.check(body, Some(&exp));
            });
        } else {
            fcx.logical(|s| s.body(body, ret, why));
        }
        if let Some(id) = id {
            fcx.open_recursion(id, decl);
        }
        fcx.unused_locals(decl);
        let mut result = fcx.finish();
        result.logical = result.body.take();
        return result;
    }
    if decl.kind() == K::ConstItem {
        let ty = fcx.f.ret;
        fcx.check(body, Some(&Exp { ty, why }));
        return fcx.finish();
    }
    fcx.push_return_tails(body);
    let ret = fcx.ret;
    fcx.body(body, ret, why);
    fcx.unused_locals(decl);
    let mut checked = fcx.finish();
    if computing
        && checked.diags.iter().all(|(_, d)| d.is_warning())
        && let Some(body) = &checked.body
    {
        for method in decl
            .subtree()
            .filter(|m| m.kind() == K::FnItem && needs_evidence(*m))
        {
            if let Some(block) = method.child(K::Block)
                && sigs
                    .method_body(f.file, block.index(), None)
                    .is_some_and(|(m, _)| m.expression().is_some())
                && let Some(d) = missing_proof(method, sigs, body)
            {
                checked.diags.push((f.file, d));
            }
        }
    }
    if cx.module_template
        && needs_evidence(decl)
        && checked.diags.iter().all(|(_, d)| d.is_warning())
        && let Some(body) = &checked.body
        && let Some(d) = missing_proof(decl, sigs, body)
    {
        checked.diags.push((f.file, d));
    }
    checked
}

fn needs_evidence(decl: Node<'_>) -> bool {
    crate::items::contract_entries(decl, K::Gives).any(|e| e.proof_annotation().is_some())
}

fn missing_evidence(n: Node<'_>) -> Diagnostic {
    Diagnostic::new(
        codes::MACRO_STAGE,
        "the template leaves this proof to be found",
        n.span(),
        "return a written proof of the guarantee with the value",
    )
}

/// A declaring template may forward a proof or call a lemma. Leaving
/// a guarantee to search would run that search again for every subject.
/// Check the presence of evidence here, and its proposition in the kernel
/// after placement, when the subject's model is known.
fn missing_proof(decl: Node<'_>, sigs: &Sigs, body: &Body) -> Option<Diagnostic> {
    let block = decl.child(K::Block)?;
    let types = crate::ty::View {
        global: &sigs.interner,
        local: &body.local,
    };
    let kind = |n: Node<'_>| body.exprs.get(&n.index()).map(|&ty| types.kind(ty));
    let check = |e| {
        let mut missing = None;
        each_exit(e, true, &mut |v| {
            if missing.is_none()
                && !is_entries_after_value(v)
                && !matches!(kind(v), Some(Kind::Never))
                && v.kind() != K::ReturnExpr
            {
                missing = Some(missing_evidence(v));
            }
        });
        missing
    };
    for n in block.subtree() {
        match n.kind() {
            K::ReturnExpr if kind(n).is_some() => {
                if let Some(d) = first_expr(n).map_or_else(|| Some(missing_evidence(n)), check) {
                    return Some(d);
                }
            }
            K::Hole if matches!(kind(n), Some(Kind::Proof)) => return Some(missing_evidence(n)),
            _ => {}
        }
    }
    check(block)
}

impl<'c, 'r> Fcx<'c, 'r> {
    /// A checker of code in the scope of `f`: its generics, bounds, `Self`
    /// and owner.
    /// In the body, a parameter written as a logical type argument of
    /// the signature is the parameter's local (`types.param.index`).
    fn bind_value_params(&mut self) {
        let values: Vec<Ty> = self
            .f
            .params
            .iter()
            .map(|p| p.decl)
            .collect::<Vec<_>>()
            .into_iter()
            .map(|decl| self.mk(Kind::LocalTerm(decl)))
            .collect();
        let mut params = self.f.params.clone();
        let mut changed = false;
        for p in &mut params {
            let t = self.tys.subst_values(p.ty, &values);
            changed |= t != p.ty;
            p.ty = t;
        }
        let ret = self.tys.subst_values(self.f.ret, &values);
        if changed || ret != self.f.ret {
            let f = self.f.to_mut();
            f.params = params;
            f.ret = ret;
        }
    }

    fn new(cx: &'c Cx<'r>, f: &'r FnSig) -> Self {
        let mut fcx = Fcx {
            cx,
            file: f.file,
            text: cx.reader.text(f.file),
            f: std::borrow::Cow::Borrowed(f),
            sig: f,
            computing_code: false,
            field_quote: None,
            stored_element: None,
            field_tys: Vec::new(),
            ret: f.ret,
            hiding: Vec::new(),
            hiding_fn: None,
            let_somes: Vec::new(),
            tys: Types::new(&cx.sigs.interner),
            vars: Vec::new(),
            locals: FastMap::default(),
            open_known: Vec::new(),
            ignored: Vec::new(),
            closure_initializers: FastMap::default(),
            stated: FastMap::default(),
            loops: Vec::new(),
            try_targets: Vec::new(),
            diags: Vec::new(),
            literals: Vec::new(),
            repeats: Vec::new(),
            comparisons: Vec::new(),
            pattern_literals: Vec::new(),
            link_types: Vec::new(),
            guarded: Vec::new(),
            negations: Vec::new(),
            result: false,
            exprs: Vec::new(),
            pats: Vec::new(),
            scopes: Vec::new(),
            unwritten: Vec::new(),
            calls: Vec::new(),
            extern_addresses: Vec::new(),
            applied: Vec::new(),
            call_values: FastMap::default(),
            contract_call: None,
            named_value: None,
            for_iterator: None,
            model_operand: None,
            mutable_place: None,
            steps: FastMap::default(),
            protected_fields: Vec::new(),
            exit_tails: Vec::new(),
            return_tails: Vec::new(),
            call_input_indices: FastMap::default(),
            call_output_names: FastMap::default(),
            call_agreements: FastMap::default(),
            passed_names: Vec::new(),
            pointer_calls: Vec::new(),
            unmet: false,
            builtins: FastMap::default(),
            names: FastMap::default(),
            names_allowed: false,
            props: Vec::new(),
            to_nat: Vec::new(),
            models: Vec::new(),
            to_int: Vec::new(),
            handles: Vec::new(),
            prop_types: Vec::new(),
            declaring: None,
            matched: None,
            lending_blocks: FastMap::default(),
            named_scope_keys: FastMap::default(),
            lexical_block: None,
            normalizations: FastMap::default(),
            filled: f.filled.clone(),
            call_defaults: Vec::new(),
            contract_results: Vec::new(),
            closure_places: Vec::new(),
            default_notes: FastMap::default(),
            logic: false,
            hypotheses: Vec::new(),
            logic_literals: Vec::new(),
            open_holes: Vec::new(),
            deciding: Vec::new(),
            decided: Vec::new(),
            by_operands: false,
            model_expected: None,
            payload_expected: None,
            any_expected: None,
            constructions: Vec::new(),
            opened: Vec::new(),
            arm_scope: None,
            by_types: Vec::new(),
            unfolds: Vec::new(),
            signature_unfolds: 0,
            definition_calls: None,
            exposure: Vec::new(),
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

/// The logical code of an implementation's value of an associated type,
/// `type Bound<p: Prop> = @(p && q);` or `type At = (i: Nat, @(i < 4));`:
/// checked in the implementation's scope, each index a value of the type it
/// is declared with (`gen.assoc`).
pub(crate) fn check_associated(cx: &Cx<'_>, id: ImplId, k: usize) -> FnResult {
    let imp = &cx.sigs.impls[id.0 as usize];
    let a = &imp.associated[k];
    let member = cx.reader.node(imp.file, a.node);
    let (Some(ret), Some(value)) = (a.value, member.children().find(|c| is_type_node(c.kind())))
    else {
        return FnResult::default();
    };
    let names = |tok: u32| cx.reader.def(imp.file, tok);
    let mut found = Vec::new();
    proposition_at(value, &names, &mut found);
    if found.is_empty() {
        return FnResult::default();
    }
    // the implementation's scope; the member yields its value
    let token = cx.reader.node(imp.file, a.token);
    let scope = impl_scope(cx, id, a.name.clone(), a.node, token.span(), ret);
    let mut fcx = Fcx::new(cx, &scope);
    fcx.bind_indices(&a.indices);
    fcx.bind_components(value);
    for p in found {
        fcx.proposition(p);
    }
    let mut result = fcx.finish();
    result.logical = result.body.take();
    result.locals.clear();
    result
}

/// The scope of logical code written in an implementation outside its
/// functions: its generics and bounds, with `ret` standing for the result.
fn impl_scope(cx: &Cx<'_>, id: ImplId, name: String, node: u32, name_span: Span, ret: Ty) -> FnSig {
    let imp = &cx.sigs.impls[id.0 as usize];
    FnSig {
        opaques: Vec::new(),
        some_params: 0,
        somes: Vec::new(),
        inherited_generics: 0,
        name,
        file: imp.file,
        node,
        name_span,
        vis: Vis::File,
        visibility_file: imp.file,
        generics: imp.generics.clone(),
        logical_tys: Vec::new(),
        receiver: None,
        written_receiver: None,
        params: Vec::new(),
        needs: Vec::new(),
        contract_tys: Vec::new(),
        ret,
        ret_mode: Mode::Val,
        ret_places: Vec::new(),
        ret_span: None,
        logic: true,
        const_fn: false,
        erase: false,
        open: false,
        owner: Some(id),
        self_ty: Some(imp.self_ty),
        trait_owner: None,
        projected_copy: Vec::new(),
        bounds: imp.bounds.clone(),
        equalities: imp.equalities.clone(),
        filled: Vec::new(),
        restated_by: None,
        restates: None,
        decidable: None,
    }
}

/// The logical code written in an implementation's header: the terms
/// given as logical arguments of its types, `impl PlaceMut<T, a> for
/// Grant<T, a, {full()}>` (`types.param.index`).
pub(crate) fn check_impl_header(cx: &Cx<'_>, id: ImplId) -> FnResult {
    let imp = &cx.sigs.impls[id.0 as usize];
    let decl = cx.reader.node(imp.file, imp.node);
    let names = |tok: u32| cx.reader.def(imp.file, tok);
    let mut found = Vec::new();
    for ty in decl.children().filter(|c| is_type_node(c.kind())) {
        proposition_at(ty, &names, &mut found);
    }
    if !imp.interface_indices.is_empty()
        && let Some(app) = imp.application()
    {
        let mut store = crate::ty::Types::with_local(&cx.sigs.interner, Default::default());
        let evidence = crate::founded::argument_evidence(cx.sigs, &mut store, id);
        for (arg, proofs) in app.arguments.iter().zip(evidence) {
            if let Some((tr, _)) = proofs.iter().find(|(_, proof)| proof.is_none()) {
                let name = &cx.reader.item(*tr).name;
                let scope = impl_scope(cx, id, String::new(), imp.node, decl.span(), imp.self_ty);
                let mut fcx = Fcx::new(cx, &scope);
                let shown = fcx.show(*arg);
                fcx.report(Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    format!("`{shown}` does not satisfy `{name}` at the given arguments"),
                    decl.span(),
                    "the trait requires this bound",
                ));
                return fcx.finish();
            }
        }
    }
    let scope = impl_scope(cx, id, String::new(), imp.node, decl.span(), imp.self_ty);
    let mut fcx = Fcx::new(cx, &scope);
    // the types of the header, and those it gives the trait's associated
    // types, are applications that their declarations admit
    let mut written = decl.children().filter(|c| is_type_node(c.kind()));
    let first = written.next().map_or(decl.span(), |ty| ty.span());
    let own = written.last().map_or(first, |ty| ty.span());
    let mut visited = Vec::new();
    fcx.type_application(imp.self_ty, own, &mut visited);
    for ty in imp
        .application()
        .into_iter()
        .flat_map(|a| a.arguments.to_vec())
    {
        fcx.type_application(ty, first, &mut visited);
    }
    for a in &imp.associated {
        if let Some(ty) = a.value {
            let at = cx.reader.node(imp.file, a.node).span();
            fcx.type_application(ty, at, &mut visited);
        }
    }
    if found.is_empty() {
        return FnResult {
            diags: fcx.diags,
            ..FnResult::default()
        };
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
pub(crate) fn item_scope(item: &proverb_resolve::Item, ret: Ty) -> FnSig {
    FnSig {
        opaques: Vec::new(),
        some_params: 0,
        somes: Vec::new(),
        inherited_generics: 0,
        name: item.name.clone(),
        file: item.file,
        node: item.node,
        name_span: item.name_span,
        vis: Vis::File,
        visibility_file: item.file,
        generics: Vec::new(),
        logical_tys: Vec::new(),
        receiver: None,
        written_receiver: None,
        params: Vec::new(),
        needs: Vec::new(),
        contract_tys: Vec::new(),
        ret,
        ret_mode: Mode::Val,
        ret_places: Vec::new(),
        ret_span: None,
        logic: false,
        const_fn: false,
        erase: false,
        open: false,
        owner: None,
        self_ty: None,
        trait_owner: None,
        projected_copy: Vec::new(),
        bounds: Vec::new(),
        equalities: Vec::new(),
        filled: Vec::new(),
        restated_by: None,
        restates: None,
        decidable: None,
    }
}

pub(crate) fn check_initializer(cx: &Cx<'_>, id: ItemId) -> Vec<(FileId, Diagnostic)> {
    let Some(ty) = cx.sigs.declared(&cx.reader, id) else {
        return vec![];
    };
    let item = cx.reader.item(id);
    let decl = cx.reader.node(item.file, item.node);
    let scope = FnSig {
        self_ty: self_of_local(cx, item, decl),
        ..item_scope(item, ty)
    };
    let shared = crate::statics::is_shared(&cx.reader, cx.sigs, &scope, id);
    let mut fcx = Fcx::new(cx, &scope);
    // a constant that is a function was checked as its body
    if (item.kind == ItemKind::Static || cx.sigs.fn_of_item.get(&id).is_none())
        && let Some(init) = crate::constants::initializer(decl)
    {
        let why = declared_type(item.file, decl);
        fcx.check(init, Some(&Exp { ty, why }));
        if shared {
            fcx.advise_new(ty, init);
        }
    }
    if item.kind == ItemKind::Static && crate::not_discard(cx.sigs, ty) == Some(true) {
        fcx.report(Diagnostic::new(
            codes::STATIC_LINEAR,
            "a static must implement Discard",
            item.name_span,
            "the value would never be consumed",
        ));
    } else if shared {
        fcx.shared_class(ty, item.name_span);
    } else if decl.child(K::Mut).is_none() {
        // the value of a `static mut` may change (`static.mut`)
        fcx.literal_type(ty, item.kind.noun(), item.name_span);
    }
    fcx.finish().diags
}

/// What `Self` stands for in a constant or a static that a function of an
/// implementation declares (`const.local`), if it is written there.
fn self_of_local(cx: &Cx<'_>, item: &proverb_resolve::Item, decl: Node<'_>) -> Option<Ty> {
    if !item.local || !decl.subtree().any(|n| n.kind() == K::SelfUpper) {
        return None;
    }
    let at = (item.file, crate::associated::around(decl)?.index());
    let mut impls = cx.sigs.impls.unrecorded().iter();
    let i = impls.position(|imp| !imp.gone() && (imp.file, imp.node) == at)?;
    Some(cx.sigs.impls[i].self_ty)
}

/// Where the constant or static `decl` says its type.
fn declared_type(file: FileId, decl: Node<'_>) -> Option<Why<'static>> {
    let ty = decl
        .children()
        .find(|c| crate::items::is_type_node(c.kind()))?;
    Some(Why {
        file,
        span: ty.span(),
        reason: Reason::Declared,
    })
}

/// The initializer of constant `k` of the implementation `id`, checked in
/// the scope of the implementation's parameters (`items.impl.const`).
pub(crate) fn check_associated_constant(
    cx: &Cx<'_>,
    id: ImplId,
    k: usize,
) -> Vec<(FileId, Diagnostic)> {
    let imp = &cx.sigs.impls[id.0 as usize];
    let crate::items::ConstSig { name, node, ty, .. } = &imp.consts[k];
    let decl = cx.reader.node(imp.file, *node);
    let span = decl.child(K::Ident).map_or(decl.span(), |n| n.span());
    let mut scope = impl_scope(cx, id, name.clone(), *node, span, *ty);
    scope.logic = false;
    let mut fcx = Fcx::new(cx, &scope);
    // one that is a function was checked as its body
    if imp.consts[k].function.is_none()
        && let Some(init) = crate::constants::initializer(decl)
    {
        let why = declared_type(imp.file, decl);
        fcx.check(init, Some(&Exp { ty: *ty, why }));
    }
    fcx.literal_type(*ty, "constant", span);
    fcx.finish().diags
}

/// The logical code of the types a struct or a static is declared with.
pub(crate) fn check_written_types(cx: &Cx<'_>, id: ItemId) -> FnResult {
    match cx.reader.item(id).kind {
        ItemKind::Struct => check_struct(cx, id),
        ItemKind::Enum => check_enum(cx, id),
        ItemKind::Static => check_static_type(cx, id),
        ItemKind::Prop => props::check_prop(cx, id),
        _ => FnResult::default(),
    }
}

/// The logical code of a static's type, `Pages<{1 << 20}, 4096>`
/// (`static.class`), which names no parameter.
fn check_static_type(cx: &Cx<'_>, id: ItemId) -> FnResult {
    let item = cx.reader.item(id);
    let decl = cx.reader.node(item.file, item.node);
    let (Some(ty), Some(written)) = (
        cx.sigs.declared(&cx.reader, id),
        decl.children()
            .find(|c| crate::items::is_type_node(c.kind())),
    ) else {
        return FnResult::default();
    };
    let names = |tok: u32| cx.reader.def(item.file, tok);
    let mut found = Vec::new();
    proposition_at(written, &names, &mut found);
    let scope = FnSig {
        logic: true,
        ..item_scope(item, ty)
    };
    let mut fcx = Fcx::new(cx, &scope);
    fcx.type_application(ty, written.span(), &mut Vec::new());
    for p in found {
        fcx.proposition(p);
    }
    let mut result = fcx.finish();
    result.logical = result.body.take();
    result.locals.clear();
    result
}

/// The values that an enum's variants hold.
fn check_enum(cx: &Cx<'_>, item: ItemId) -> FnResult {
    let adt = &cx.sigs.adts[&item];
    let Some(&first) = adt.variants.iter().find_map(|v| v.payload.first()) else {
        return FnResult::default();
    };
    let scope = FnSig {
        name_span: adt.class_span,
        generics: adt.generics.clone(),
        bounds: adt.bounds.clone(),
        logic: true,
        ..item_scope(cx.reader.item(item), first)
    };
    let mut fcx = Fcx::new(cx, &scope);
    let mut visited = Vec::new();
    for variant in &adt.variants {
        for &ty in &variant.payload {
            fcx.type_application(ty, variant.span, &mut visited);
            fcx.sized(ty, variant.span, "what a variant holds");
        }
    }
    FnResult {
        diags: fcx.diags,
        ..FnResult::default()
    }
}

/// The logical code of a struct's field types, `small: @(n < 100)`:
/// checked in the struct's scope, each field a value of its type
/// (`types.struct.fields`).
fn check_struct(cx: &Cx<'_>, item: ItemId) -> FnResult {
    let adt = &cx.sigs.adts[&item];
    if adt.kind != AdtKind::Struct {
        return FnResult::default();
    }
    let node = cx.reader.item(item).node;
    let decl = cx.reader.node(adt.file, node);
    if decl.kind() != K::StructItem {
        return FnResult::default();
    }
    let names = |tok: u32| cx.reader.def(adt.file, tok);
    let fields = named_fields(decl);
    let mut found = Vec::new();
    for &(_, ty) in &fields {
        proposition_at(ty, &names, &mut found);
    }
    let Some(ret) = adt.fields.first().map(|f| f.ty) else {
        return FnResult::default();
    };
    // the struct's scope; it yields nothing, so its first field stands for
    // the result
    let scope = FnSig {
        inherited_generics: 0,
        name_span: adt.class_span,
        generics: adt.generics.clone(),
        bounds: adt.bounds.clone(),
        logic: true,
        ..item_scope(cx.reader.item(item), ret)
    };
    // Attribute expressions are ordinary data. Check them even if no
    // producer reads them. Do not bind the struct's logical field locals
    // or emit these values as part of its logical header.
    let mut attributes = decl
        .child(K::FieldList)
        .into_iter()
        .flat_map(|list| list.children())
        .filter(|f| f.kind() == K::Field)
        .filter(|f| f.child(K::Attr).is_some())
        .peekable();
    let mut attribute_errors = Vec::new();
    if attributes.peek().is_some() {
        let data = item_scope(cx.reader.item(item), ret);
        let mut values = Fcx::new(cx, &data);
        for field in attributes {
            let mut seen = Vec::new();
            for value in field
                .children()
                .filter(|n| n.kind() == K::Attr && n.child(K::FieldCheck).is_none())
                .flat_map(|a| a.children())
                .filter(|n| !n.is_token())
            {
                let before = values.diags.len();
                let inner = unparen(value);
                // A bare unit record denotes its unique value. Other paths
                // still name ordinary constants.
                let unit = if inner.kind() == K::PathExpr
                    && let Some(Def::Item(id)) =
                        last_segment(inner).and_then(|name| cx.reader.def(adt.file, name.index()))
                    && let Some(unit) = cx.sigs.adts.get(&id)
                    && unit.kind == AdtKind::Struct
                    && !unit.tuple
                    && unit.fields.is_empty()
                    && unit.generics.is_empty()
                    && unit.indices.is_empty()
                {
                    Some(id)
                } else {
                    None
                };
                let ty = if let Some(id) = unit {
                    let empty = values.tys.mk_list(&[]);
                    values.mk(Kind::Adt(id, empty))
                } else {
                    let ty = values.check(value, None);
                    values.shallow(ty)
                };
                if values.diags.len() != before {
                    continue;
                }
                let id =
                    match values.kind(ty) {
                        Kind::Adt(id, _)
                            if cx.sigs.adts.get(&id).is_some_and(|a| {
                                matches!(a.kind, AdtKind::Struct | AdtKind::Enum)
                            }) =>
                        {
                            id
                        }
                        _ => {
                            values.report(*macros::stage(
                                value,
                                "a field attribute needs a struct or enum value",
                            ));
                            continue;
                        }
                    };
                // The resolver already catches repeated constructor names.
                // Constant references only reveal their type here.
                let site = inner.child(K::PathExpr).unwrap_or(inner).span();
                if let Some(&(_, first)) = seen.iter().find(|(key, _)| *key == ty) {
                    let name = field.child(K::Ident).map_or("", |n| n.text(values.text));
                    let attr = &cx.reader.item(id).name;
                    values.report(
                        Diagnostic::new(
                            proverb_resolve::codes::DECLARED_TWICE,
                            format!("{name} already has a {attr}"),
                            site,
                            "second attribute of this type",
                        )
                        .also(first, "first attached here"),
                    );
                    continue;
                }
                seen.push((ty, site));
                values.literal_type(ty, "field attribute", value.span());
                if values.diags.len() == before && !values.structural_input(ty) {
                    values.report(*macros::stage(
                        value,
                        &format!("{} is not Structural", cx.reader.item(id).name),
                    ));
                    continue;
                }
                if unit.is_none()
                    && values.diags.len() == before
                    && crate::constants::attribute_value(&cx.reader, cx.sigs, adt.file, value, id)
                        .is_err()
                {
                    if let Some(reason) =
                        crate::constants::argument_restriction(&cx.reader, cx.sigs, adt.file, value)
                    {
                        values.report(*macros::stage(
                            value,
                            &format!("a field attribute {reason}"),
                        ));
                    } else {
                        values.report(*macros::stage(
                            value,
                            "a field attribute must be a constant",
                        ));
                    }
                }
            }
        }
        attribute_errors = values.finish().diags;
    }
    let mut fcx = Fcx::new(cx, &scope);
    fcx.diags.extend(attribute_errors);
    // each field's type is an application its declarations admit, a later
    // field taking an earlier one as a logical argument
    // (`types.param.index`)
    fcx.field_tys = adt.fields.iter().map(|f| f.ty).collect();
    let mut visited = Vec::new();
    for field in &adt.fields {
        fcx.type_application(field.ty, field.span, &mut visited);
        fcx.sized(field.ty, field.span, "the type of a field");
    }
    if found.is_empty() {
        return FnResult {
            diags: fcx.diags,
            ..FnResult::default()
        };
    }
    fcx.bind_indices(&adt.indices);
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
        if n.kind() == K::GenericArgs && c.kind() == K::Block {
            // a logical argument written as a term, `Grant<T, a, {full()}>`
            // (`types.param.index`)
            out.push(c);
        } else {
            proposition_at(c, names, out);
        }
    }
}

/// A type annotation can itself be an indexed path. Use the same
/// classification at the root and at every nested type.
fn proposition_at<'t>(n: Node<'t>, names: Names<'_>, out: &mut Vec<Node<'t>>) {
    if n.kind() == K::ProofType || index_terms(n, names).is_some() || value_indexed(n, names) {
        out.push(n);
    } else {
        propositions_in(n, names, out);
    }
}

/// `P<..>(e, ..)`: a type of an item written with value indices. The declaration
/// determines the expected types of the logical arguments.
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
        proposition_at(c, names, &mut out);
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
        if self.tys.settled(t) {
            return t;
        }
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
                let n = self.zonk(n);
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
            Kind::Entry(t, g) => {
                let t = self.zonk(t);
                self.mk(Kind::Entry(t, g))
            }
            Kind::Adt(id, l) => {
                let l = each(self, l);
                self.mk(Kind::Adt(id, l))
            }
            Kind::Std(s, l) => {
                let l = each(self, l);
                self.mk(Kind::Std(s, l))
            }
            Kind::Associated(id, m, l, own) => {
                let l = each(self, l);
                let own = each(self, own);
                self.mk(Kind::Associated(id, m, l, own))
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
            Kind::Opaque(f, k, l) => {
                let l = each(self, l);
                self.mk(Kind::Opaque(f, k, l))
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
            | Kind::Associated(_, _, l, _)
            | Kind::Hidden(l, _)
            | Kind::Opaque(_, _, l)
            | Kind::Trait(_, l) => self.tys.list(l).iter().any(|t| self.occurs(v, *t)),
            Kind::Slice(e) | Kind::HiddenValue(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => {
                self.occurs(v, e)
            }
            Kind::Array(a, b) | Kind::Arrow(a, b) | Kind::Equal(a, b) => {
                self.occurs(v, a) || self.occurs(v, b)
            }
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

    /// The same, for types that may not be known in full yet.
    fn reads_as_model(&mut self, found: Ty, expected: Ty) -> bool {
        let (found, expected) = (self.resolved_type(found), self.resolved_type(expected));
        self.by_model(found, expected)
    }

    /// Record that `n`, of the type `found`, stands in run-time code for its
    /// model, a value of `expected`.
    fn read_as_model(&mut self, n: Node<'r>, found: Ty, expected: Ty) {
        let logical = |t: Ty| self.logic_number(t) || self.kind(t) == Kind::Prop;
        if !logical(expected) {
            return;
        }
        if !logical(found) {
            self.models.push(n.index());
        }
        if self.kind(expected) == Kind::LogicInt
            && !matches!(self.kind(found), Kind::Int(i) if i.signed())
        {
            self.to_int.push(n.index());
        }
    }

    /// Whether `t` is a number of the logic, which no run-time operator
    /// computes (`logic.classify`).
    fn logic_number(&self, t: Ty) -> bool {
        matches!(self.kind(t), Kind::Nat | Kind::LogicInt)
    }

    fn fits(&self, var: u32, t: Ty) -> bool {
        let v = self.vars[var as usize];
        match v.kind {
            VarKind::Any | VarKind::Evidence => true,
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

    /// What logical code sees of a value of the type `t`: a handle is the
    /// value it leads to, and its address is not seen (`types.static`).
    fn value_in_logic(&self, mut t: Ty) -> Ty {
        while self.logic
            && let Kind::Std(Std::Static, l) = self.tys.kind(t)
        {
            t = self.shallow(self.tys.at(l, 0));
        }
        t
    }

    /// `Snap<t>`, reduced where it is not a type of its own
    /// (`types.logical.snapshot`).
    fn snap(&mut self, t: Ty) -> Ty {
        let mut t = self.shallow(t);
        // a handle's snapshot is that of the value it leads to
        // (`types.static`)
        while let Kind::Std(Std::Static, l) = self.tys.kind(t) {
            t = self.shallow(self.tys.at(l, 0));
        }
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

    /// Retain each literal's own substituted trait arguments. A closure
    /// can occur before another callback, a seed or a trailing option.
    fn callback_inputs(&mut self, node: u32, fid: FnId, args: &[Ty]) -> Vec<(usize, u32, Vec<Ty>)> {
        let callee = &self.cx.sigs.fns[fid.0 as usize];
        if callee.bounds.is_empty() || callee.logic || callee.erase {
            return vec![];
        }
        let Some(actuals) = self.cx.reader.node(self.file, node).child(K::Args) else {
            return vec![];
        };
        let mut result = vec![];
        let actuals = (actuals.children().filter(|c| !c.is_token())).collect::<Vec<_>>();
        let implied = self.implied_places(callee, &actuals);
        let params = callee.params.iter().enumerate();
        let params = params.filter(|(position, _)| !implied.contains(position));
        for ((position, param), actual) in params.zip(actuals) {
            if param.mode != Mode::Val || !matches!(self.kind(param.ty), Kind::Param(_)) {
                continue;
            }
            // A local's environment is constructed at its initializer. Its
            // single-method target can come from a later argument position.
            let c = match actual.kind() {
                K::ClosureExpr => actual,
                K::PathExpr => {
                    let Some(last) = segments(actual).last().copied() else {
                        continue;
                    };
                    let Some(Def::Local(local)) = self.cx.reader.def(self.file, last.index())
                    else {
                        continue;
                    };
                    let Some(&literal) = self.closure_initializers.get(&local.decl) else {
                        continue;
                    };
                    literal
                }
                _ => continue,
            };
            let mut bounds = callee.bounds.iter().filter(|b| b.receiver == param.ty);
            let Some(bound) = bounds.next() else { continue };
            if bounds.next().is_some() {
                continue;
            }
            let inputs: Vec<_> = bound
                .arguments
                .iter()
                .map(|t| {
                    let t = self.tys.subst(*t, args);
                    self.resolved_type(t)
                })
                .collect();
            let method = crate::closure_interface(self.cx.sigs, bound.interface);
            let method = method.map(|i| &self.cx.sigs.fns[i.method.0 as usize]);
            if let Some(method) = method
                && let Some(d) = self.closure_count(
                    c,
                    closure_inputs(self.cx.sigs, callee, position, method).len(),
                )
            {
                let declared = self.cx.reader.node(callee.file, param.decl).span();
                let label = format!("`{}` is called here", param.name);
                let d = self.point(d, callee.file, declared, label);
                self.report(d);
                result.push((position, c.index(), inputs));
                continue;
            }
            // Record calls for permission inference even with an explicit
            // return type. The driver checks the generated method again.
            if let Some(method) = method
                && !method.logic
                && !method.erase
                && let Some(params) = c.child(K::Params)
                && let Some(expr) = c.children().last().filter(|e| is_expr(e.kind()))
            {
                let mut sub = vec![self.unknown()];
                sub.extend(&inputs);
                sub.extend(self.closure_generics(c, method));
                if c.child(K::Generics).is_some() {
                    self.closure_needs(c);
                }
                for (pat, p) in params
                    .children()
                    .filter(|n| n.kind() == K::ClosureParam)
                    .zip(closure_inputs(self.cx.sigs, callee, position, method))
                {
                    if let Some(pattern) = pat.children().find(|p| is_pattern(p.kind())) {
                        let ty = self.tys.subst(p.ty, &sub);
                        self.pattern(pattern, ty, p.mode);
                    }
                }
                // A result annotation also fixes nested outputs when the
                // body cannot supply them (for example, a bare None).
                let expected = c
                    .children()
                    .find(|n| crate::items::is_type_node(n.kind()))
                    .map(|ty| Exp {
                        ty: self.lower(ty),
                        why: self.why(ty.span(), Reason::Said("the closure declares this result")),
                    });
                self.check(expr, expected.as_ref());
            }
            result.push((position, c.index(), inputs));
        }
        result
    }

    fn implied_places(&self, f: &FnSig, args: &[Node<'r>]) -> Vec<usize> {
        crate::implied_places(self.cx.sigs, f, args, self.text)
    }

    /// The types that a closure's capture list has entries by
    /// (`fn.capture.by-type`). The driver finds each where its node is.
    fn captured_types(&mut self, closure: Node<'r>) {
        let entries = closure.child(K::CaptureList);
        for entry in entries.into_iter().flat_map(|l| l.children()) {
            let Some(written) = entry.children().find(|c| c.kind().is_type_node()) else {
                continue;
            };
            let local = entry.captured_name().is_some_and(|name| {
                let def = self.cx.reader.def(self.file, name.index());
                matches!(def, Some(Def::Local(l)) if self.locals.contains_key(&l.decl))
            });
            let star = entry.child(K::Star);
            if let Some(star) = star
                && !entry
                    .captured_name()
                    .is_some_and(|name| self.holds_borrow(name))
            {
                self.report(
                    Diagnostic::new(
                        codes::GENERIC_REQUIREMENT,
                        "`*` in a closure's list follows a name that is a borrow",
                        star.span(),
                        "this is no borrow",
                    )
                    .help("list it without the `*`"),
                );
            }
            if local {
                continue;
            }
            let ty = self.lower(written);
            self.propositions(written);
            let help = "list a local by its name, or a type whose values are interchangeable";
            // Without a type for the entry the driver leaves the closure as it
            // is written, and this error stands.
            if self.kind(ty) == Kind::Proof || self.fungible(ty, written, help) {
                self.exprs.push((written.index(), ty));
            }
        }
    }

    /// Whether the local that `name` names is bound by `&` or `&mut`.
    fn holds_borrow(&self, name: Node<'r>) -> bool {
        let def = self.cx.reader.def(self.file, name.index());
        matches!(def, Some(Def::Local(l))
        if self.locals.get(&l.decl).is_some_and(|l| {
            l.mode != Mode::Val && l.origin != Origin::ContractPermission
        }))
    }

    /// Whether `ty`, written at `written`, is `Fungible`; reported if not.
    fn fungible(&mut self, ty: Ty, written: Node<'r>, help: &str) -> bool {
        let Some(interface) = self.cx.reader.std().lang_item("fungible") else {
            return false;
        };
        // reported where the type is read
        if self.kind(ty) == Kind::Error {
            return false;
        }
        let goal = TraitApplication {
            interface,
            receiver: ty,
            arguments: vec![],
        };
        let known = crate::founded::requirement_in(
            &self.cx.reader,
            self.cx.sigs,
            &mut self.tys,
            &self.f,
            &goal,
        );
        if !known {
            let shown = self.show(ty);
            self.report(crate::not_fungible(&shown, written.span()).help(help));
        }
        known
    }

    /// What stands for the parameters of `method` itself in the body of a
    /// closure that implements it, with the closure's names for them
    /// (`fn.closure.generics`). Each is a value that nothing else names. The
    /// driver reports names that fit no parameter.
    fn closure_generics(&mut self, closure: Node<'r>, method: &FnSig) -> Vec<Ty> {
        let own = &method.generics[method.inherited_generics..];
        let named: Vec<_> = (closure.child(K::Generics).into_iter())
            .flat_map(|l| l.children())
            .filter_map(|p| p.child(K::Ident))
            .collect();
        let mut each = Vec::new();
        for (i, parameter) in own.iter().enumerate() {
            let key = named
                .get(i)
                .map_or(closure.index() + i as u32, |n| n.index());
            let ty = match parameter.opaque_index {
                Some(item) => self.mk(Kind::ScopedIndex(key, item)),
                None => self.unknown(),
            };
            if parameter.opaque_index.is_some() && named.get(i).is_some() {
                self.named_scope_keys.insert(key, ty);
            }
            each.push(ty);
        }
        each
    }

    /// The entries of a run-time closure's `needs` (`fn.closure.needs`), each
    /// with a name a local of the body. The driver finds the type of each
    /// where its node is.
    fn closure_needs(&mut self, closure: Node<'r>) {
        for entry in crate::items::contract_entries(closure, K::Needs) {
            let written = entry.children().find(|c| c.kind().is_type_node());
            let Some(written) = written else {
                continue;
            };
            if entry.proof_annotation().is_some() || entry.child(K::If).is_some() {
                self.report(
                    Diagnostic::new(
                        codes::MISMATCH,
                        "a closure's `needs` lists types, not facts",
                        entry.span(),
                        "a call cannot supply this",
                    )
                    .help(format!(
                        "List a fact about captured values before the closure's parameters: `[{}] |..| ..`.",
                        entry.text(self.text)
                    )),
                );
                continue;
            }
            if self.about_a_local(closure, written) {
                continue;
            }
            let (mode, Some(path)) = crate::items::mode_of(written) else {
                continue;
            };
            let ty = self.lower(path);
            self.propositions(path);
            let help = "pass the value as a parameter of the closure, or capture it";
            if !self.fungible(ty, path, help) {
                continue;
            }
            self.exprs.push((path.index(), ty));
            // the driver writes the entry again where a key has another name
            for token in path.subtree() {
                if let Some(Def::Local(local)) = self.cx.reader.def(self.file, token.index())
                    && let Some(&key) = self.named_scope_keys.get(&local.decl)
                {
                    self.exprs.push((token.index(), key));
                }
            }
            if let Some(name) = entry.child(K::Ident) {
                self.locals.insert(
                    name.index(),
                    Local {
                        name: name.text(self.text).to_owned(),
                        ty,
                        mutable: mode == Mode::Mut || entry.child(K::Mut).is_some(),
                        mode,
                        span: name.span(),
                        deferred: false,
                        origin: Origin::ContractPermission,
                    },
                );
            }
        }
    }

    /// Reports an entry of a closure's `needs` that is about a value of the
    /// body around it or about a parameter (`fn.closure.needs.about`). The
    /// keys of `using` blocks are types' parts, not values.
    fn about_a_local(&mut self, closure: Node<'r>, written: Node<'r>) -> bool {
        let found = written.subtree().find_map(|n| {
            let Some(Def::Local(local)) = self.cx.reader.def(self.file, n.index()) else {
                return None;
            };
            let within = |kind| {
                let decl = self.cx.reader.node(self.file, local.decl);
                std::iter::successors(decl.parent(), |n| n.parent())
                    .take_while(|n| !matches!(n.kind(), K::Block | K::ClosureExpr))
                    .any(|n| n.kind() == kind)
            };
            let value = matches!(
                local.kind,
                proverb_resolve::LocalKind::Let
                    | proverb_resolve::LocalKind::Param
                    | proverb_resolve::LocalKind::Held
            ) && !within(K::UsingKey);
            value.then_some((n, within(K::ClosureParam)))
        });
        let Some((name, parameter)) = found else {
            return false;
        };
        let text = name.text(self.text);
        let what = if parameter {
            "its parameter"
        } else {
            "the local"
        };
        self.report(
            Diagnostic::new(
                codes::MISMATCH,
                format!("what a closure needs cannot be about {what} `{text}`"),
                name.span(),
                "this value differs from call to call or from closure to closure",
            )
            .also(closure.span(), "in the `needs` of this closure")
            .help("name only types, generic parameters and keys of `using` blocks"),
        );
        true
    }

    /// The error for a closure that does not take the `given` arguments that
    /// it is called with.
    fn closure_count(&self, closure: Node<'r>, given: usize) -> Option<Diagnostic> {
        let params = closure.child(K::Params)?;
        let params_of = |n: &Node<'r>| n.kind() == K::ClosureParam;
        let takes = params.children().filter(params_of).count();
        (takes != given).then(|| {
            Diagnostic::new(
                codes::WRONG_COUNT,
                format!(
                    "this closure takes {takes} argument{}, and {given} {} given",
                    if takes == 1 { "" } else { "s" },
                    if given == 1 { "is" } else { "are" }
                ),
                params.span(),
                format!("it is called with {given}"),
            )
        })
    }

    /// Whether no closure has this type. The checker gives a closure no
    /// type of its own, so that such a type is compared with one here.
    fn never_a_closure(&self, t: Ty) -> bool {
        matches!(
            self.kind(self.shallow(t)),
            Kind::Int(_)
                | Kind::Float(_)
                | Kind::Bool
                | Kind::Char
                | Kind::Str
                | Kind::Tuple(_)
                | Kind::Array(..)
                | Kind::Slice(_)
                | Kind::Adt(..)
        )
    }

    /// Compares the value of a `let` with the closure type written there.
    fn closure_annotation(&mut self, form: Node<'r>, value: Node<'r>, ty: Ty) {
        let params = form.children().filter(|c| c.kind() == K::Param).count();
        let wrong = match value.kind() {
            K::ClosureExpr => self.closure_count(value, params),
            _ => self.never_a_closure(ty).then(|| {
                let found = self.show(ty);
                Diagnostic::new(
                    codes::MISMATCH,
                    format!("expected a closure, found `{found}`"),
                    value.span(),
                    format!("this is `{found}`"),
                )
            }),
        };
        if let Some(d) = wrong {
            let written = "annotated as a closure type".to_string();
            let d = self.point(d, self.file, form.span(), written);
            self.report(d);
        }
    }

    fn projections_resolved(&mut self, t: Ty) -> Ty {
        if self.tys.settled(t) {
            return t;
        }
        let t = self.shallow(t);
        fn contains(cx: &Fcx<'_, '_>, t: Ty) -> bool {
            let store = &cx.tys;
            if store.settled(t) {
                return false;
            }
            match cx.kind(t) {
                Kind::Associated(..) => true,
                Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => {
                    (0..store.len(l)).any(|i| contains(cx, store.at(l, i)))
                }
                Kind::Array(t, _) | Kind::Slice(t) | Kind::Lent(t, _) | Kind::Entry(t, _) => {
                    contains(cx, t)
                }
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
        // Resolve the inputs before selecting an implementation. For example,
        // ModelOf<P::Out> uses the slice model when P::Out reduces to [T].
        let t = match self.kind(t) {
            Kind::Associated(id, member, l, own)
                if (0..self.tys.len(l)).any(|i| contains(self, self.tys.at(l, i))) =>
            {
                let args: Vec<Ty> = (0..self.tys.len(l)).map(|i| self.tys.at(l, i)).collect();
                let args: Vec<Ty> = args
                    .into_iter()
                    .map(|a| self.projections_resolved(a))
                    .collect();
                let l = self.tys.mk_list(&args);
                self.tys.mk(Kind::Associated(id, member, l, own))
            }
            _ => t,
        };
        let t = self.zonk(t);
        if let Some(result) = self.normalizations.get(&t) {
            return *result;
        }
        let written = t;
        // what a bound in scope fixes, `T: Tr<N = U>`, first
        let t = self.equalities_applied(t);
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
                let (reader, sigs) = (&self.cx.reader, self.cx.sigs);
                let t =
                    crate::queries::normalize_by_others(reader, sigs, &mut self.tys, &self.f, t)
                        .unwrap_or(t);
                let result = crate::projection::direct(sigs, &mut self.tys, self.f.owner, t);
                self.normalizations.insert(written, result);
                result
            }
        }
    }

    /// `t` with each projection a bound in scope fixes, `T: Tr<N = U>`,
    /// replaced by what it is fixed to.
    fn equalities_applied(&mut self, t: Ty) -> Ty {
        let t = self.shallow(t);
        let fixes = |s: &Self, p: Ty| crate::projection::equality_fixes(&s.tys, p, t);
        if let Some(e) = self.f.equalities.iter().find(|e| fixes(self, e.projection)) {
            let value = e.value;
            return self.equalities_applied(value);
        }
        // what an opaque type's bound fixes (`gen.some.opaque`)
        if let Kind::Associated(_, _, l, _) = self.tys.kind(t)
            && let Some(&receiver) = self.tys.list(l).first()
            && let Kind::Opaque(..) = self.kind(receiver)
        {
            let receiver = self.zonk(receiver);
            let (_, equalities) = self.opaque_bound(receiver);
            let zonked = self.zonk(t);
            if let Some(e) = equalities.iter().find(|e| e.projection == zonked) {
                let value = e.value;
                return self.equalities_applied(value);
            }
        }
        let each = |s: &mut Self, l: List| {
            let parts: Vec<Ty> = s.tys.list(l).to_vec();
            let parts: Vec<Ty> = parts.into_iter().map(|p| s.equalities_applied(p)).collect();
            s.tys.mk_list(&parts)
        };
        let k = match self.tys.kind(t) {
            Kind::Associated(i, m, l, own) => {
                Kind::Associated(i, m, each(self, l), each(self, own))
            }
            Kind::Tuple(l) => Kind::Tuple(each(self, l)),
            Kind::Adt(i, l) => Kind::Adt(i, each(self, l)),
            Kind::Std(s, l) => Kind::Std(s, each(self, l)),
            Kind::Array(e, n) => {
                let e = self.equalities_applied(e);
                Kind::Array(e, self.equalities_applied(n))
            }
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
            Kind::Entry(e, m) => Kind::Entry(self.equalities_applied(e), m),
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
            // so do those inside one
            (Kind::Unknown | Kind::Error, _) => {
                self.forget(b, a);
                true
            }
            (_, Kind::Unknown | Kind::Error) => {
                self.forget(a, b);
                true
            }
            (Kind::Var(i), Kind::Var(j)) => {
                let (vi, vj) = (self.vars[i as usize].kind, self.vars[j as usize].kind);
                let kind = match (vi, vj) {
                    (VarKind::Any, k) | (k, VarKind::Any) => k,
                    (VarKind::Evidence, k) | (k, VarKind::Evidence) => k,
                    (k, l) if k == l => k,
                    _ => return false,
                };
                let numeral = match (vi, vj) {
                    (VarKind::Any | VarKind::Evidence, _) => self.vars[j as usize].numeral,
                    (_, VarKind::Any | VarKind::Evidence) => self.vars[i as usize].numeral,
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
            (Kind::Array(x, n), Kind::Array(y, m)) => self.unify(x, y) && self.unify(n, m),
            (Kind::Slice(x), Kind::Slice(y)) => self.unify(x, y),
            // a proposition is outside a proof type's identity: the kernel
            // decides whether two are the same
            (Kind::Proof, Kind::Proof) => true,
            // a local as an opaque index and as any other is the one local
            (Kind::LocalIndex(x, _), Kind::LocalTerm(y))
            | (Kind::LocalTerm(x), Kind::LocalIndex(y, _)) => x == y,
            // so is a logical argument that is no name: Core compares it
            // with the other argument when it checks the program
            (Kind::ArgTerm(_) | Kind::FieldOf(..), _)
            | (_, Kind::ArgTerm(_) | Kind::FieldOf(..)) => true,
            (Kind::Arrow(x, y), Kind::Arrow(z, w)) => self.unify(x, z) && self.unify(y, w),
            (Kind::Adt(i, x), Kind::Adt(j, y)) if i == j => self.unify_lists(x, y),
            (Kind::Std(s, x), Kind::Std(t, y)) if s == t => self.unify_lists(x, y),
            // trait value types: binders by position, bounds in their order
            (Kind::Any(x, a), Kind::Any(y, b)) => self.unify_lists(x, y) && self.unify(a, b),
            (Kind::Hidden(x, f), Kind::Hidden(y, g)) if f == g => self.unify_lists(x, y),
            // the same binder of the same function at the same arguments
            // (`gen.some.identity`)
            (Kind::Opaque(f, k, x), Kind::Opaque(g, j, y)) if f == g && k == j => {
                self.unify_lists(x, y)
            }
            (Kind::Trait(i, x), Kind::Trait(j, y)) if i == j => self.unify_lists(x, y),
            (Kind::HiddenValue(x), Kind::HiddenValue(y)) => self.unify(x, y),
            (Kind::Equal(x, y), Kind::Equal(z, w)) => self.unify(x, z) && self.unify(y, w),
            // `fn.pointer.extern`: nothing converts between the two
            (Kind::FnPtr(x, a, e), Kind::FnPtr(y, b, f)) if e == f => {
                self.unify_lists(x, y) && self.unify(a, b)
            }
            (Kind::Lent(x, m), Kind::Lent(y, n)) | (Kind::Entry(x, m), Kind::Entry(y, n))
                if m == n =>
            {
                self.unify(x, y)
            }
            (Kind::Associated(i, m, ..), Kind::Associated(j, n, ..)) if i == j && m == n => {
                // Outputs are not injective: never infer a receiver or trait
                // argument by unifying two associated results backwards.
                let (a, b) = (self.zonk(a), self.zonk(b));
                let (Kind::Associated(_, _, x, p), Kind::Associated(_, _, y, q)) =
                    (self.kind(a), self.kind(b))
                else {
                    return false;
                };
                // its own index arguments are part of its identity
                // (`gen.assoc`); one this stage does not know agrees
                x == y
                    && self.tys.len(p) == self.tys.len(q)
                    && (0..self.tys.len(p)).all(|k| {
                        let (u, v) = (self.tys.at(p, k), self.tys.at(q, k));
                        u == v
                            || matches!(self.kind(u), Kind::Unknown | Kind::Error)
                            || matches!(self.kind(v), Kind::Unknown | Kind::Error)
                    })
            }
            _ => false,
        }
    }

    /// Match the head of an implementation already selected for `goal` with
    /// it. A head on a model, `ModelOf<Option<?T>>`, fixes its parameters by
    /// the type it is the model of: selection matched it that way, though
    /// [`Self::unify`] infers nothing from an associated type.
    fn unify_head(&mut self, head: Ty, goal: Ty) -> bool {
        let (head, goal) = (self.resolved_type(head), self.resolved_type(goal));
        match (self.tys.kind(head), self.tys.kind(goal)) {
            (Kind::Associated(i, _, x, _), Kind::Associated(j, _, y, _))
                if i == j && self.cx.sigs.model_trait == Some(i) =>
            {
                self.unify_lists(x, y)
            }
            _ => self.unify(head, goal),
        }
    }

    /// Binds the variables in `t` to `unknown`, a type of which nothing is
    /// known.
    fn forget(&mut self, t: Ty, unknown: Ty) {
        let t = self.shallow(t);
        let (parts, rest) = match self.tys.kind(t) {
            Kind::Var(i) => {
                self.vars[i as usize].bound = Some(unknown);
                return;
            }
            Kind::Tuple(l)
            | Kind::Adt(_, l)
            | Kind::Std(_, l)
            | Kind::Associated(_, _, l, _)
            | Kind::Hidden(l, _)
            | Kind::Trait(_, l) => (Some(l), vec![]),
            Kind::Slice(e) | Kind::HiddenValue(e) | Kind::Lent(e, _) => (None, vec![e]),
            Kind::Array(a, b) | Kind::Arrow(a, b) | Kind::Equal(a, b) => (None, vec![a, b]),
            Kind::Any(l, b) | Kind::FnPtr(l, b, _) => (Some(l), vec![b]),
            _ => return,
        };
        let listed = parts.map_or(vec![], |l| self.tys.list(l).to_vec());
        for part in listed.into_iter().chain(rest) {
            self.forget(part, unknown);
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

    fn show_bound(&mut self, bound: &TraitApplication) -> String {
        let args: Vec<String> = bound.arguments.iter().map(|t| self.show(*t)).collect();
        crate::show_bound(&self.cx.reader, bound.interface, &args)
    }

    /// The callee of a call through a closure parameter: what the program
    /// calls, and where its type is written. Expansion has made the
    /// parameter's type generic, and the call one of an interface's method.
    fn closure_callee(&self, receiver: Option<(Ty, Node<'r>)>) -> Option<(&'r str, Span)> {
        let (ty, callee) = receiver?;
        let Kind::Param(i) = self.kind(ty) else {
            return None;
        };
        let generic = self.f.generics.get(i as usize)?;
        Invented::spelled(&generic.name).then(|| {
            let name = callee.text(self.cx.reader.text(self.file));
            (name, self.cx.reader.node(self.file, generic.decl).span())
        })
    }

    /// How many of a call's arguments expansion has added. One that stands
    /// first in its list is shown where the `(` is, or before that.
    fn added_arguments(&self, call: Node<'r>, args: &[Node<'r>]) -> usize {
        let list = self.text.map().zip(call.child(K::Args));
        let first = list.zip(args.first()).is_some_and(|((map, list), arg)| {
            map.shown(arg.span()).start <= map.shown(list.span()).start
        });
        let pairs = args.windows(2);
        let later = pairs.filter(|p| crate::is_added(self.text, p[0], p[1]));
        usize::from(first) + later.count()
    }

    fn show_zonked(&self, t: Ty) -> String {
        self.show_at(t, 0)
    }

    fn show_quantified(&self, carrier: &str, l: List, b: Ty, level: u32) -> String {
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
            "{carrier}<|{}| -> {}>",
            binders.join(", "),
            self.show_at(b, level + 1)
        )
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
            Kind::Array(e, n) => {
                format!("[{}; {}]", self.show_at(e, level), self.show_at(n, level))
            }
            Kind::Slice(e) => format!("[{}]", self.show_at(e, level)),
            Kind::Adt(id, l) => {
                let name = &self.cx.reader.item(id).name;
                if name == "GeneratedEnum" && self.cx.reader.is_lang(id, "macros.generated_enum") {
                    return "Enum".to_owned();
                }
                if name == "GeneratedStruct" && self.cx.reader.is_lang(id, "macros.record") {
                    return "Struct".to_owned();
                }
                if name == "Impl"
                    && self.cx.reader.is_lang(id, "macros.impl")
                    && let [subject, interface] = self.tys.list(l)
                    && matches!(self.tys.kind(*interface), Kind::Trait(..))
                {
                    return format!(
                        "Impl<{}: {}>",
                        self.show_at(*subject, level),
                        self.show_at(*interface, level)
                    );
                }
                if name == "Some"
                    && self.cx.reader.is_lang(id, "macros.some")
                    && let [scope] = self.tys.list(l)
                    && let Kind::Any(binders, body) = self.tys.kind(*scope)
                {
                    // A field witness has one hidden binder. Its printed
                    // name must stay distinct from the subject parameter.
                    let mut depth = level;
                    while self
                        .f
                        .generics
                        .iter()
                        .any(|g| g.name == binder_name(depth, 0))
                    {
                        depth += 1;
                    }
                    return self.show_quantified(name, binders, body, depth);
                }
                let args = list(self, l);
                if args.is_empty() {
                    name.clone()
                } else {
                    format!("{name}<{}>", args.join(", "))
                }
            }
            Kind::Std(s, l) if list(self, l).is_empty() => s.name().to_string(),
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
                    _ => self.show_at(r, level),
                };
                let ext = if ext { "extern " } else { "" };
                let shown = list(self, l);
                crate::ty::pointer_text(ext, &self.tys, l, &shown, r, &ret)
            }
            Kind::Lent(t, m) => {
                let amp = if m { "&mut " } else { "&" };
                format!("{amp}{}", self.show_at(t, level))
            }
            Kind::Entry(t, _) => self.show_at(t, level),
            Kind::Associated(id, member, l, own) => {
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
                let own = list(self, own);
                let own = if own.is_empty() {
                    String::new()
                } else {
                    format!("<{}>", own.join(", "))
                };
                format!("<{} as {trait_name}>::{member}{own}", parts[0])
            }
            Kind::Param(i) => self
                .f
                .generics
                .get(i as usize)
                .map_or_else(|| "_".to_string(), |g| g.name.clone()),
            // the name `using<k>` gave the key, if it gave one
            Kind::ScopedIndex(..) | Kind::ScopeKey(_) => self
                .key_name(t)
                .unwrap_or_else(|| "the key of a `using` block".into()),
            Kind::KeyPart(key, i) => match self.kind(key) {
                _ if let Some(name) = self.key_name(t) => name,
                // a block's key with no name has parts with none
                Kind::ScopeKey(_) if !self.named_scope_keys.values().any(|&k| k == key) => {
                    "the key of a `using` block".into()
                }
                _ => format!("{}.{i}", self.show_at(key, level)),
            },
            Kind::LocalIndex(decl, _) => self
                .locals
                .get(&decl)
                .map_or_else(|| "a logical index".into(), |local| local.name.clone()),
            Kind::Numeral(n) => n.to_string(),
            Kind::Constant(id) => self.cx.reader.item(id).name.clone(),
            Kind::LocalTerm(decl) => self
                .locals
                .get(&decl)
                .map_or_else(|| "a logical value".into(), |local| local.name.clone()),
            Kind::ValueParam(_) => "a parameter".into(),
            Kind::FieldParam(_) => "a field".into(),
            Kind::Component(..) => "a tuple component".into(),
            Kind::ArgTerm(n) => {
                let text = self.cx.reader.text(self.file);
                self.cx.reader.node(self.file, n).text(text).to_string()
            }
            Kind::FieldOf(base, field, _) => {
                let text = self.cx.reader.text(self.file);
                let base_text = self.cx.reader.node(self.file, base).text(text).to_string();
                let name =
                    self.exprs.iter().rev().find(|(n, _)| *n == base).and_then(
                        |&(_, t)| match self.kind(t) {
                            Kind::Adt(id, _) => self.cx.sigs.adts[&id]
                                .fields
                                .get(field as usize)
                                .map(|f| f.name.clone()),
                            Kind::Tuple(_) => Some(field.to_string()),
                            _ => None,
                        },
                    );
                match name {
                    Some(name) => format!("{base_text}.{name}"),
                    None => format!("a field of {base_text}"),
                }
            }
            Kind::Never => "!".to_string(),
            Kind::Var(i) => match self.vars[i as usize].kind {
                VarKind::Int => "{integer}".to_string(),
                VarKind::Float => "{float}".to_string(),
                VarKind::Any | VarKind::Evidence => "_".to_string(),
            },
            Kind::Unknown | Kind::Error => "_".to_string(),
            // an opaque type, by its binder and the function that hides it
            // (`gen.some.opaque`)
            Kind::Opaque(f, k, l) => {
                let sig = &self.cx.sigs.fns[f.0 as usize];
                let binder = sig.opaques.get(k as usize).map_or("S", |o| o.name.as_str());
                let binder = if sig.opaques.iter().filter(|o| o.name == binder).count() > 1 {
                    format!("{binder} #{}", k + 1)
                } else {
                    binder.to_owned()
                };
                let args = list(self, l);
                // the parameters the binders of the function's own `Some`
                // parameters make are not written
                let written = args.len().min(written_generics(sig));
                if written == 0 {
                    format!("{binder} of {}", sig.name)
                } else {
                    format!("{binder} of {}<{}>", sig.name, args[..written].join(", "))
                }
            }
            Kind::Any(l, b) | Kind::Some(l, b) => {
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
                let head = if matches!(self.tys.kind(t), Kind::Some(..)) {
                    "Some"
                } else {
                    "Any"
                };
                format!(
                    "{head}<|{}| -> {}>",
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
                            && let Kind::Associated(tr, member, ..) = self.tys.kind(projection)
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
                if flags & HIDDEN_LOCAL != 0 {
                    parts.push("?Send".into());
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
        f.source()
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
            Kind::Slice(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => self.contains_ty(e, part),
            Kind::Array(a, b) | Kind::Arrow(a, b) => {
                self.contains_ty(a, part) || self.contains_ty(b, part)
            }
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
        } else if want == got && {
            let keys = |ty| {
                let mut pending = vec![ty];
                let mut keys = std::collections::BTreeSet::new();
                while let Some(t) = pending.pop() {
                    let kind = self.kind(self.shallow(t));
                    if let Kind::ScopedIndex(k, _) | Kind::ScopeKey(k) = kind {
                        keys.insert(k);
                    }
                    pending.extend(kind.parts(|l| self.tys.list(l)));
                }
                keys
            };
            keys(exp.ty) != keys(found)
        } {
            format!("`{want}` and the value here carry keys from different `using` blocks")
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
        if let (Kind::Proof, Kind::Adt(id, _)) = (kw, kg)
            && ["proof.proof", "proof.fact"]
                .iter()
                .any(|lang| self.cx.reader.is_lang(id, lang))
        {
            d = d
                .note(format!("`{got}` describes a proof and is none"))
                .help("only `prove!(..) by` makes a proof of what a strategy finds");
        }
        if let (Kind::Int(to), Kind::Int(from)) = (kw, kg) {
            d = self.int_help(d, n, from, to);
        }
        // `types.static.form`
        if matches!(kw, Kind::Std(Std::Static, _)) && !matches!(kg, Kind::Std(Std::Static, _)) {
            d = d.note(format!(
                "a `{want}` stands for a value in the compiled program: write a constant expression or the name of a `static` here"
            ));
        }
        if let Some(help) = self.suggest_steps(n, found, exp.ty) {
            d = d.help(help);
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
                | K::DerefExpr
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
        let ety = ety.map(|t| self.value_in_logic(t));
        let found = self.resolved_type(found);
        // A generated field is the singleton leaf of a field sequence.
        // Only a join widens it implicitly. A parameter or return of
        // type Field must still reject a sequence, even of length one.
        if self.computing_code
            && ety.is_some_and(|ty| self.fragment_list(ty, "macros.field"))
            && matches!(self.kind(self.shallow(found)),Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.field"))
            && let Some(parent) = n.parent()
            && matches!(parent.kind(), K::AssignExpr | K::BinExpr)
            && (parent.child(K::PlusEq).is_some() || parent.child(K::Plus).is_some())
            && exprs(parent)
                .last()
                .is_some_and(|rhs| rhs.index() == n.index())
        {
            return;
        }
        let found = self.value_in_logic(found);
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
        let by_model = ety.is_some_and(|ety| self.by_model(found, ety));
        if let Some(ety) = ety
            && by_model
            && !self.logic
        {
            self.read_as_model(n, found, ety);
        }
        if let (Some(exp), Some(ety)) = (exp, ety)
            && self.shallow(found) != self.common.never
            && !(self.computing_code && self.forget_index(found, ety))
            && !by_model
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
        // what is written decides what is captured: a plain name is the
        // model, also where a snapshot is expected
        // (`logic.capture.written`)
        else if let Some(ety) = ety
            && self.logic
            && matches!(self.kind(ety), Kind::Std(Std::Snap, _))
            && !matches!(
                self.kind(found),
                Kind::Std(Std::Snap, _) | Kind::Error | Kind::Var(_) | Kind::Unknown
            )
            && (matches!(n.kind(), K::ModelExpr | K::FinalExpr) || self.is_place(n))
            && !by_model
            && !self.unify(found, ety)
            && !self.own_model(found, ety)
        {
            self.report(
                Diagnostic::new(
                    codes::MISMATCH,
                    "a name here is the model, and this takes a snapshot",
                    n.span(),
                    "read as its model",
                )
                .help("write `snap!(..)` around it for the snapshot"),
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
            if !f.logic
                && let (Some(_), Some(of)) = (f.written_receiver, f.self_ty)
            {
                self.receiver_leads(span, self_ty, of);
            }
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
        for (i, p) in f.params.iter().enumerate() {
            let span = self.cx.reader.node(self.file, p.decl).span();
            // its type with earlier parameters as their locals
            let ty = self.f.params[i].ty;
            self.locals.insert(
                p.decl,
                Local {
                    name: p.name.clone(),
                    ty,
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
            let (mode, ty) = if let Some(proof) = entry.proof_annotation() {
                // a fact the function needs states its proposition for the
                // logic calls it is passed to (`logic.call.infer.proposition`)
                self.stated.insert(name.index(), proof.index());
                (Mode::Val, self.mk(Kind::Proof))
            } else if let Some(need) = f.contract_tys.iter().find(|e| e.node == entry.index()) {
                // any other typed entry is a parameter of its type
                // (`fn.contract.entries`)
                (need.mode, need.ty)
            } else {
                continue;
            };
            self.locals.insert(
                name.index(),
                Local {
                    name: name.text(self.text).to_owned(),
                    ty,
                    mutable: mode == Mode::Mut || entry.child(K::Mut).is_some(),
                    mode,
                    span: name.span(),
                    deferred: false,
                    origin: if entry.proof_annotation().is_none() && ty != self.common.unit {
                        Origin::ContractPermission
                    } else {
                        Origin::Need
                    },
                },
            );
        }
    }

    /// A result is a value or a place, or a tuple all of one of them
    /// (`fn.accessor.one`).
    fn result_modes(&mut self, decl: Node<'r>) {
        let Some(result) = decl.child(K::Ret) else {
            return;
        };
        let parts: Vec<Node<'r>> = match (result.child(K::NamedRet), result.child(K::TupleType)) {
            (Some(named), _) => named
                .children()
                .filter(|c| c.kind() == K::Param)
                .filter_map(|p| p.children().find(|c| is_type_node(c.kind())))
                .collect(),
            (None, Some(tuple)) => tuple.children().filter(|c| !c.is_token()).collect(),
            (None, None) => return,
        };
        let places = parts.iter().filter(|p| p.kind() == K::RefType).count();
        if places == 0 || places == parts.len() {
            return;
        }
        let Some(place) = parts.iter().find(|p| p.kind() == K::RefType) else {
            return;
        };
        self.report(
            Diagnostic::new(
                codes::BORROW_AS_VALUE,
                "a function returns values or places, not both",
                place.span(),
                "a place, beside a value",
            )
            .help("return the value from a second function, or the part by value"),
        );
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
            // each named result has its part of the signature's result type;
            // each part, named or not, keeps its position
            // (`types.tuple.dependent`)
            let names: Vec<Option<Node<'r>>> = named
                .children()
                .filter(|c| c.kind() == K::Param)
                .map(|p| p.child(K::Ident))
                .collect();
            let ret = self.ret;
            let parts: Vec<Ty> = match self.tys.kind(ret) {
                Kind::Tuple(l) if names.len() != 1 => self.tys.list(l).to_vec(),
                _ => vec![ret],
            };
            // a result the signature leaves out of its type is not known here
            let whole = parts.len() == names.len();
            for (k, name) in names.into_iter().enumerate() {
                let Some(name) = name else {
                    continue;
                };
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
        // The resolver limits each named output to later guarantees
        // (fn.contract.scope). Give those references their proof type,
        // just as for named input proofs.
        for entry in crate::items::contract_entries(decl, K::Gives) {
            if entry.proof_annotation().is_some()
                && let Some(name) = entry.child(K::Ident)
            {
                let ty = self.mk(Kind::Proof);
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
        // the named components of tuple types in the signature
        // (`types.tuple.dependent`)
        for part in decl
            .children()
            .filter(|c| matches!(c.kind(), K::Params | K::Ret))
        {
            self.bind_components(part);
        }
        for p in propositions {
            self.proposition(p);
        }
    }

    /// The named components of the tuple types written in `ty`, as locals
    /// of the propositions after them (`types.tuple.dependent`).
    fn bind_components(&mut self, ty: Node<'r>) {
        let ty = ty.unparenthesized_type();
        if ty.kind() == K::TupleType {
            for p in ty.children().filter(|c| !c.is_token()) {
                if p.kind() != K::Param {
                    self.bind_components(p);
                    continue;
                }
                let Some(t) = p.children().find(|c| crate::items::is_type_node(c.kind())) else {
                    continue;
                };
                self.bind_components(t);
                let Some(name) = p.child(K::Ident) else {
                    continue;
                };
                let lowered = self.type_lowerer().ty(t);
                self.locals.insert(
                    name.index(),
                    Local {
                        name: name.text(self.text).to_owned(),
                        ty: lowered,
                        mutable: false,
                        mode: Mode::Val,
                        span: name.span(),
                        deferred: false,
                        origin: Origin::Result,
                    },
                );
            }
            return;
        }
        for c in ty.children().filter(|c| !c.is_token()) {
            self.bind_components(c);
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
        if n.kind() == K::Block {
            // a logical argument written as a term: logical code, of the
            // type the argument's declaration gives it, which lowering checks
            if !self.is_const_argument(n) {
                self.logical(|s| s.check(n, None));
            }
            return;
        }
        let (reader, file) = (&self.cx.reader, self.file);
        if let Some(terms) = index_terms(n, &|tok| reader.def(file, tok)) {
            self.index_terms(n, &terms);
            return;
        }
        if value_indexed(n, &|tok| reader.def(file, tok)) {
            self.value_indices(n);
            return;
        }
        // `@Name(e, ..)`: a declared `prop` applied to its arguments
        if let Some(path) = n.child(K::PathType)
            && value_indexed(path, &|tok| reader.def(file, tok))
        {
            self.value_indices(path);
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

    /// Whether `n`, a type's argument in braces, is for a const parameter
    /// (`types.param.const`). Lowering reads its number, so it is no code.
    fn is_const_argument(&self, n: Node<'r>) -> bool {
        let Some(args) = n.parent() else {
            return false;
        };
        let at = args
            .children()
            .filter(|c| !c.is_token())
            .position(|c| c.index() == n.index());
        let name = args.parent().and_then(|segment| segment.child(K::Ident));
        let (Some(at), Some(name)) = (at, name) else {
            return false;
        };
        let Some(Def::Item(id)) = self.cx.reader.def(self.file, name.index()) else {
            return false;
        };
        let declared = self.cx.sigs.adts.get(&id).map(|a| &a.generics);
        declared
            .and_then(|generics| generics.get(at))
            .is_some_and(|g| g.kind == GenericKind::Const)
    }

    fn bind_indices(&mut self, indices: &[crate::items::LogicalIndex]) {
        for index in indices {
            self.locals.insert(
                index.decl,
                Local {
                    name: index.name.clone(),
                    ty: index.ty,
                    mutable: false,
                    mode: Mode::Val,
                    span: self.cx.reader.node(self.file, index.decl).span(),
                    deferred: false,
                    origin: Origin::Param,
                },
            );
        }
    }

    /// `Share<C>(asset, stake)`: `asset` is logical code of type
    /// `Asset<C>` and `stake` of type `C` (`perm.deed`).
    fn value_indices(&mut self, path: Node<'r>) {
        // `@Dead(k)`: a declared proposition's arguments are logical code,
        // each of its parameter's type (`logic.prop.decl`)
        let def = last_segment(path).and_then(|name| self.cx.reader.def(self.file, name.index()));
        if let Some((prop, _)) = self.prop_of(def) {
            let args: Vec<Node<'r>> = path
                .child(K::ValueArgs)
                .into_iter()
                .flat_map(|a| a.children())
                .filter(|c| !c.is_token())
                .collect();
            self.apply_prop(path, path, prop, &args);
            return;
        }
        // the type's own errors are reported where it is lowered
        let mut scratch = Vec::new();
        let ty = {
            let mut lower = self.type_lowerer();
            lower.diags = &mut scratch;
            lower.ty(path)
        };
        if let Kind::Adt(id, args) = self.kind(ty)
            && let Some(adt) = self.cx.sigs.adts.get(&id)
            && !adt.indices.is_empty()
            && let Some(values) = path.child(K::ValueArgs)
        {
            let args = self.tys.list(args).to_vec();
            for (term, index) in values
                .children()
                .filter(|c| !c.is_token())
                .zip(&adt.indices)
            {
                let exp = Exp {
                    ty: self.tys.subst(index.ty, &args),
                    why: self.why(
                        path.span(),
                        Reason::Said("the index must have the type declared by the permission"),
                    ),
                };
                self.logical(|s| s.check(term, Some(&exp)));
            }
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
                Kind::Associated(interface, member, ..) => {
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
        self.bind_components(ty);
        let mut found = Vec::new();
        let (reader, file) = (&self.cx.reader, self.file);
        proposition_at(ty, &|tok| reader.def(file, tok), &mut found);
        for p in found {
            self.proposition(p);
        }
    }

    /// Whether `n` is a path naming a logical constant (`const.logical`).
    fn names_logical_const(&self, n: Node<'r>) -> bool {
        n.kind() == K::PathExpr
            && last_segment(n)
                .and_then(|tok| self.cx.reader.def(self.file, tok.index()))
                .is_some_and(|d| {
                    matches!(d, Def::Item(id)
                        if self.cx.sigs.fn_of_item.get(&id)
                            .is_some_and(|f| self.cx.sigs.fns[f.0 as usize].logic)
                            && self.cx.reader.item(id).kind == ItemKind::Const)
                })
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
        // Register the exact target before checking its call. Nested
        // arguments are ordinary logical expressions, even in an opening.
        // a logical constant is a call with no arguments (`const.logical`)
        let call = matches!(c.kind(), K::CallExpr | K::MethodCall) || self.names_logical_const(c);
        let opening = self.unfolds.len();
        if call {
            self.unfolds.push((c.index(), c.span()));
        }
        let t = self.logical(|s| s.check(c, exp));
        if !call
            && self.computing_code
            && c.kind() == K::BinExpr
            && self.operator(c).0 == "=="
            && crate::items::quoted_interface(&self.cx.reader, self.cx.sigs, self.file, c).is_some()
            && let Some(lhs) = first_expr(c)
            && let Some((_, ty)) = self.exprs.iter().rev().find(|(i, _)| *i == lhs.index())
            && matches!(self.kind(self.shallow(*ty)), Kind::Param(0))
        {
            if !self.f.generics[0].requires_derived_model(&self.cx.reader, self.file) {
                self.report(Diagnostic::new(
                    codes::MACRO_STAGE,
                    "opening the subject's model requires `DerivedModel`",
                    n.span(),
                    "add this bound to the subject",
                ));
            }
            return t;
        }
        if !call {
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
        if let Some(fid) = callee {
            let sig = &self.cx.sigs.fns[fid.0 as usize];
            // a trait member's body is its implementation's, chosen by the
            // access rules (`logic.unfold.lookup`)
            let has_body = sig.logic
                && (sig.trait_owner.is_some()
                    || self
                        .cx
                        .reader
                        .node(sig.file, sig.node)
                        .child(K::Block)
                        .is_some()
                    || self.cx.reader.node(sig.file, sig.node).kind() == K::ConstItem);
            if !has_body {
                // No body means no later access check. Any openings
                // inside the arguments are independent of this one.
                self.unfolds.remove(opening);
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

    /// `open` on a fn whose body calls it (`logic.fn.recursive`,
    /// `logic.fn.open`): a call of its own declaration, or, in an
    /// implementation's member, of its trait's member at the
    /// implementation's type.
    fn open_recursion(&mut self, id: FnId, decl: Node<'r>) {
        let sig = self.sig;
        let Some(mark) = decl.child(K::OpenMark) else {
            return;
        };
        // a measure says it is recursive, reported with the declaration
        let measured = decl
            .children()
            .any(|a| proverb_syntax::decreases_measure(a).is_some());
        if measured {
            return;
        }
        let sigs = self.cx.sigs;
        let implemented = sig.owner.and_then(|i| {
            let imp = &sigs.impls[i.0 as usize];
            match &imp.interface {
                Some((Def::Item(tr), _)) => Some((*tr, imp.self_ty)),
                _ => None,
            }
        });
        let calls = self.calls.clone();
        let call = calls.iter().find(|(_, g, args)| {
            if *g == id {
                return true;
            }
            let callee = &sigs.fns[g.0 as usize];
            let Some((tr, self_ty)) = implemented else {
                return false;
            };
            if callee.trait_owner != Some(tr) || callee.owner.is_some() || callee.name != sig.name {
                return false;
            }
            let receiver = callee
                .bounds
                .first()
                .map(|b| self.tys.subst(b.receiver, args));
            let receiver = receiver.map(|r| self.final_type(r));
            let head = receiver.and_then(|r| self.head_of(r));
            head.is_some() && head == self.head_of(self_ty)
        });
        let Some((node, ..)) = call else {
            return;
        };
        let at = self.cx.reader.node(self.file, *node).span();
        let d = crate::members::open_misplaced(
            &sig.name,
            mark.span(),
            "its body calls it, and a recursive body is never seen by proof search",
            crate::members::RECURSIVE_HELP,
        )
        .also(at, "the recursive call");
        self.report(d);
    }

    /// Whether this declaration may open the body `unfold!` names at the
    /// call `node` (`logic.unfold.lookup`, `logic.unfold.helpers`,
    /// `logic.unfold.defaults`, `logic.unfold.generic`): a free logic
    /// function from its module or a descendant; an implementation's
    /// member only from a member of an implementation for the same type
    /// constructor, in the implementation's module or a descendant, and
    /// only where the implementation is known and supplies the member. The
    /// body of an `open` fn may be opened anywhere, a member's where its
    /// implementation is known and supplies it (`logic.fn.open`). `selected`
    /// is the implementation where `fid` is a trait's own declaration of the
    /// member.
    fn unfold_access(
        &mut self,
        fid: FnId,
        selected: Option<ImplId>,
        arguments: &[Ty],
        span: Span,
    ) -> Option<FnId> {
        use crate::logical_access::{Context, Denied, access};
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
        let (imp_id, target) = match (callee.owner, callee.trait_owner) {
            // the body of an `open` fn is part of its interface
            (None, None) | (Some(_), _) if callee.open => return Some(fid),
            (None, None) => {
                // The equation for a shared read is visible when its
                // source is known to be a fixed union. Unknown parameters
                // keep the ordinary free-function access rules.
                if callee.name == "common_bytes"
                    && let Some(item) = world.lang_item("parts.common_bytes")
                    && sigs.fn_of_item.get(&item) == Some(&fid)
                    && let [source] = arguments
                    && let Kind::Adt(id, _) = self.kind(*source)
                    && let adt = &sigs.adts[&id]
                    && adt.kind == AdtKind::Union
                    && adt.fixed_repr.is_some()
                {
                    self.cx.reader.item(id);
                    return Some(fid);
                }
                if access(
                    world,
                    Context {
                        module: here,
                        receiver: None,
                    },
                    Context {
                        module: module_of(callee.file),
                        receiver: None,
                    },
                )
                .is_err()
                {
                    deny(
                        self,
                        format!(
                            "`{}` may be opened only in the module that declares it and the modules inside it",
                            callee.name
                        ),
                        "state the fact you need as a lemma beside the function, and use the lemma here",
                    );
                    return None;
                }
                return Some(fid);
            }
            (Some(i), _) => (i, fid),
            (None, Some(tr)) => {
                // The first bound is the trait receiver. Coherence permits
                // multiple disjoint implementations for the same constructor.
                // Use this call's selection, including ordinary arguments.
                let Some(id) = selected else {
                    deny(
                        self,
                        "the call is resolved through a bound, so no implementation's body is known here".into(),
                        "open the body where the implementation is known, or use the trait's declared contract",
                    );
                    return None;
                };
                let imp = &sigs.impls[id.0 as usize];
                if !matches!(&imp.interface, Some((Def::Item(t), _)) if *t == tr) {
                    return None;
                }
                let Some(target) = imp.supplies(sigs, &callee.name) else {
                    deny(
                        self,
                        format!(
                            "the implementation takes the trait's default for `{}`, which has no implementation's context",
                            callee.name
                        ),
                        "supply the member in the implementation to open it",
                    );
                    return None;
                };
                if callee.open {
                    return Some(target);
                }
                (id, target)
            }
        };
        let imp = &sigs.impls[imp_id.0 as usize];
        // The definitions in bytes.value and transmute.zeroed are fixed by the
        // language. They may be opened where all the fields are visible.
        // A bound still supplies no body, and other members keep their
        // ordinary implementation access rules.
        if let Some((Def::Item(tr), _)) = &imp.interface
            && matches!(
                (
                    crate::bytes::Class::of(&self.cx.reader, *tr),
                    callee.name.as_str()
                ),
                (Some(crate::bytes::Class::Into), "bytes")
                    | (Some(crate::bytes::Class::Try), "valid" | "reads")
                    | (Some(crate::bytes::Class::Zero), "zero")
            )
        {
            if let Kind::Adt(id, _) = sigs.interner.global_kind(imp.self_ty) {
                let adt = &sigs.adts[&id];
                if !(0..adt.fields.len()).all(|i| self.field_visible(adt, i)) {
                    deny(
                        self,
                        "opening this byte definition would reveal a private field".into(),
                        "open it where all fields are visible, or use the public byte laws",
                    );
                    return None;
                }
            }
            return Some(target);
        }
        let imp_head = self.head_of(imp.self_ty);
        let mine = self.f.owner.map(|o| &sigs.impls[o.0 as usize]);
        let caller = Context {
            module: here,
            receiver: mine.and_then(|m| self.head_of(m.self_ty)),
        };
        // An unknown implementation head is never a free function.
        let verdict = imp_head.ok_or(Denied::Receiver).and_then(|receiver| {
            access(
                world,
                caller,
                Context {
                    module: module_of(imp.file),
                    receiver: Some(receiver),
                },
            )
        });
        if verdict == Err(Denied::Receiver) {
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
            return None;
        }
        if verdict == Err(Denied::Module) {
            deny(
                self,
                "an implementation's member may be opened only in the implementation's module and the modules inside it".into(),
                "state the fact you need as a lemma in the implementation, and use the lemma here",
            );
            return None;
        }
        Some(target)
    }

    /// A type's outermost constructor, as `logic.unfold.context` compares
    /// them: a struct, enum or union, the structural model of one, or a
    /// built-in type; none for a parameter or another projection.
    fn head_of(&mut self, t: Ty) -> Option<crate::logical_access::Constructor> {
        let t = self.shallow(t);
        crate::logical_access::Constructor::of(self.cx.sigs, &self.tys, t)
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
    /// fallback for unresolved models must not conflate distinct logical
    /// parameters or structural models of different declarations.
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
            // the model of a slice or an array where one is compared,
            // `model!(slice) === model!(vec)`
            (Kind::Adt(id, _), Kind::Array(..) | Kind::Slice(_))
                if self.cx.sigs.list_adt == Some(id) =>
            {
                self.model_projection(expected)
                    .is_some_and(|m| self.unify(found, m))
            }
            (Kind::Adt(id, _), _) => self.cx.sigs.adts.get(&id).is_some_and(|a| !a.logical),
            (Kind::Param(i), Kind::Param(j)) => {
                let logical = |p: u32| self.f.generics.get(p as usize).is_some_and(|g| g.logical);
                i == j || !(logical(i) && logical(j))
            }
            // A runtime parameter's abstract model can forget information.
            // A logical parameter's snapshot already reduces to itself.
            (Kind::Associated(tr, _, args, _), Kind::Std(Std::Snap, of))
                if Some(tr) == self.cx.sigs.model_trait
                    && self.tys.len(args) == 1
                    && matches!(self.kind(self.tys.at(args, 0)), Kind::Param(_))
                    && matches!(self.kind(self.tys.at(of, 0)), Kind::Param(_)) =>
            {
                false
            }
            (Kind::Associated(..), Kind::Associated(..)) => {
                match (self.model_view(found), self.model_view(expected)) {
                    (Some((i, _, View::Model)), Some((j, _, View::Model))) => i == j,
                    _ => true,
                }
            }
            (Kind::Array(..) | Kind::Slice(_) | Kind::Param(_) | Kind::Associated(..), _) => true,
            _ => false,
        }
    }

    /// A value where its own model is expected, `x: T` at `<T as Model>::M`,
    /// stands for it (`types.logical.model`).
    fn own_model(&mut self, found: Ty, expected: Ty) -> bool {
        let expected = self.shallow(expected);
        match self.tys.kind(expected) {
            Kind::Associated(id, _, l, _)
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
        let Kind::Associated(tr, _, l, _) = self.tys.kind(t) else {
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
    /// one, with the view; those of `ty` itself if it is that type and
    /// they are known; fresh ones otherwise. An argument has to be checked
    /// against its type in the logic, not only inferred: `r - 1` is an
    /// `Int`, and a `Nat` with a proof where a `Nat` is expected. One with
    /// run-time values is inferred: the logic may hold its model there.
    fn adt_arguments(&mut self, id: ItemId, ty: Option<Ty>) -> (Vec<Ty>, Option<View>) {
        if let Some(ty) = ty
            && let Some((of, l, view)) = self.model_view(ty)
            && of == id
        {
            return (self.tys.list(l).to_vec(), Some(view));
        }
        if let Some(ty) = ty
            && let Kind::Adt(of, l) = self.kind(self.shallow(ty))
            && of == id
        {
            let known = self.tys.list(l).to_vec();
            let args = known
                .into_iter()
                .map(|t| {
                    if self.held_as_itself(t) || self.computing_name(t) {
                        t
                    } else {
                        self.fresh(VarKind::Any)
                    }
                })
                .collect();
            return (args, None);
        }
        let n = self.cx.sigs.adts[&id].generics.len();
        (self.fresh_args(n), None)
    }

    /// [`Self::adt_arguments`] of what `path` builds, where the path names
    /// the arguments `named` itself.
    fn built_arguments(
        &mut self,
        path: Node<'r>,
        id: ItemId,
        named: Option<Vec<Ty>>,
        ty: Option<Ty>,
    ) -> (Vec<Ty>, Option<View>) {
        let (args, model) = self.adt_arguments(id, ty);
        let Some(named) = named else {
            let l = self.tys.mk_list(&args);
            let built = self.mk(Kind::Adt(id, l));
            self.applies(built, path.span());
            return (args, model);
        };
        let Some(view) = model else {
            // one that isn't known here is what it is used as
            let known = |(t, arg)| match self.kind(t) {
                Kind::Unknown => arg,
                _ => t,
            };
            let args: Vec<Ty> = named.into_iter().zip(args).map(known).collect();
            let l = self.tys.mk_list(&args);
            let built = self.mk(Kind::Adt(id, l));
            self.applies(built, path.span());
            return (args, None);
        };
        let l = self.tys.mk_list(&named);
        let same = named.iter().zip(&args).all(|(&t, &arg)| self.unify(t, arg));
        if !same && let Some(ty) = ty {
            let named = self.mk(Kind::Adt(id, l));
            let found = self.part_model(view, named);
            self.mismatch(path, &Exp { ty, why: None }, found);
        }
        (args, model)
    }

    /// The type arguments that a path to a struct or to a variant names:
    /// after the type, as in `Option<u8>::Some`, or at the end, as in
    /// `Some<u8>`. `Self` has those of the type that it stands for.
    fn named_arguments(&mut self, path: Node<'r>, id: ItemId) -> Option<Vec<Ty>> {
        let segments: Vec<_> = path.children().filter(|n| n.kind() == K::PathSeg).collect();
        let written = segments
            .iter()
            .rev()
            .take(2)
            .find_map(|s| s.child(K::GenericArgs));
        let data = match written {
            Some(written) => {
                for term in written.children().filter(|c| c.kind() == K::Block) {
                    self.proposition(term);
                }
                self.type_lowerer()
                    .applied_data(id, Some(written), written.span())
            }
            None => segments
                .iter()
                .any(|s| s.child(K::SelfUpper).is_some())
                .then_some(self.f.self_ty)??,
        };
        self.arguments_of(data, id)
    }

    /// The type arguments of `t` where it is the struct or enum `id`.
    fn arguments_of(&self, t: Ty, id: ItemId) -> Option<Vec<Ty>> {
        match self.kind(t) {
            Kind::Adt(of, l) if of == id => Some(self.tys.list(l).to_vec()),
            _ => None,
        }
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
        let p = crate::projection::model_projection(self.cx.sigs, &mut self.tys, t)?;
        Some(self.resolved_type(p))
    }

    /// Whether the logic holds a value of `t` only as a `t`: a logical type,
    /// or a run-time struct or enum with a structural model whose arguments
    /// are all such types, as `Option<Nat>` is.
    fn held_as_itself(&mut self, t: Ty) -> bool {
        let t = self.shallow(t);
        if self.snap(t) == t {
            return true;
        }
        let Kind::Adt(_, l) = self.tys.kind(t) else {
            return false;
        };
        let args = self.tys.list(l).to_vec();
        !args.is_empty()
            && args.into_iter().all(|a| self.held_as_itself(a))
            && self
                .model_projection(t)
                .is_some_and(|m| self.model_view(m).is_some())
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
                        None,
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
                self.logic_compare(n, l.span(), lt, r, op, span);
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

    /// A call of the member that the operator calls, of the operator trait
    /// that is the language item `item`, on operands of these types, each
    /// its model; `None` when the standard library does not declare the
    /// trait. The member is found by its declared name, as for the other
    /// members of a language-item trait: `PartialEquiv` also declares its
    /// laws (`gen.std.logical.laws`), which no operator calls.
    fn logic_member(&mut self, n: Node<'r>, item: &str, operands: &[Ty]) -> Option<Ty> {
        let sigs = self.cx.sigs;
        let interface = self.cx.reader.std().lang_item(item)?;
        let member = logic_operator_member(item)?;
        let fid = *sigs
            .traits
            .get(&interface)?
            .methods
            .iter()
            .find(|fid| sigs.fns[fid.0 as usize].name == member)?;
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
    fn logic_compare(
        &mut self,
        site: Node<'r>,
        left: Span,
        lt: Ty,
        r: Node<'r>,
        op: &str,
        span: Span,
    ) -> Ty {
        let before = self.diags.len();
        let rt = if self.number(lt).is_some() {
            let rt = self.check(r, None);
            if self.numbers(lt, rt).is_none() {
                let exp = Exp {
                    ty: lt,
                    why: self.why(left, Reason::Said("this side determines the expected type")),
                };
                self.expect(r, rt, Some(&exp));
            }
            rt
        } else {
            let exp = Exp {
                ty: lt,
                why: self.why(left, Reason::Said("this side determines the expected type")),
            };
            self.check(r, Some(&exp))
        };
        // Sameness is intrinsic. Equivalence on a non-scalar
        // logical carrier needs the same evidence as an explicit
        // call to PartialEquiv::equiv (logic.eq.equiv).
        if matches!(op, "==" | "!=")
                    && !self.errors_since(before)
                    && self.number(lt).is_none()
                    // Pointer equality has its own address semantics (gen.std.pointer).
                    && !matches!(self.kind(lt), Kind::Bool | Kind::Std(Std::Ptr, _) | Kind::Unknown | Kind::Error)
                    && !matches!(self.kind(rt), Kind::Unknown | Kind::Error)
        {
            let ty = self.compared_model(lt);
            if self
                .logic_member(site, "logic.partial_equiv", &[ty, ty])
                .is_none()
            {
                self.no_operator(
                    op,
                    span,
                    ty,
                    None,
                    "logical equality requires `std::logical::PartialEquiv`",
                );
            }
        }
        if self.deciding.contains(&site.index()) {
            self.decided.push((site.index(), lt));
        }
        rt
    }

    /// The type that operands of type `t` are compared at in logical code:
    /// that of its model, for a runtime type.
    fn compared_model(&mut self, t: Ty) -> Ty {
        let has_model = match self.kind(t) {
            Kind::Adt(id, _) => self.cx.sigs.adts.get(&id).is_some_and(|a| !a.logical),
            Kind::Array(..) | Kind::Slice(_) | Kind::Str | Kind::Tuple(..) => !self.f.logic,
            _ => false,
        };
        if has_model {
            self.model_projection(t).unwrap_or(t)
        } else {
            t
        }
    }

    fn errors_since(&self, start: usize) -> bool {
        self.diags[start..]
            .iter()
            .any(|(_, d)| !d.code.is_warning())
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
    fn take_call_defaults(&mut self, receiver: Option<Ty>) {
        let mut pending = std::mem::take(&mut self.call_defaults);
        if let Some(receiver) = receiver {
            // Only the receiver has to be known now. Keep the remaining
            // variables open for constraints later in this body.
            let (now, later) = pending
                .into_iter()
                .partition(|c| self.shallow(c.var) == receiver);
            self.call_defaults = later;
            pending = now;
        }
        let mut groups: Vec<(Ty, Vec<usize>)> = Vec::new();
        for (k, c) in pending.iter().enumerate() {
            let t = self.shallow(c.var);
            let Kind::Var(v) = self.kind(t) else { continue };
            // A literal restricts the numeric family but leaves its width
            // open. Prefer a compatible declared default to i32 or f64.
            if self.vars[v as usize].kind != VarKind::Any {
                let Some(default) = c.default else { continue };
                let default = self.final_type(default);
                if !matches!(
                    (self.vars[v as usize].kind, self.kind(default)),
                    (VarKind::Int, Kind::Int(_)) | (VarKind::Float, Kind::Float(_))
                ) {
                    continue;
                }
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
                let default = self.final_type(default);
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
        self.take_call_defaults(None);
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
        for ContractResult {
            call,
            index,
            ty,
            at,
            function,
            param,
        } in std::mem::take(&mut self.contract_results)
        {
            let missing = matches!(self.kind(ty), Kind::Var(_));
            if missing || self.index_escapes(ty, at.start, false) {
                self.report(
                    Diagnostic::new(
                        codes::WRONG_COUNT,
                        format!("the call to `{function}` must supply an explicit argument for {param}"),
                        at,
                        if missing {
                            "neither the arguments nor the use of the result fixes this contract argument"
                        } else {
                            "the lifetime required by the later use is not in scope at this call"
                        },
                    )
                    .help(if missing {
                        format!("write the generic argument {param} at this call")
                    } else {
                        "move the call inside the block that introduces the lifetime".into()
                    }),
                );
                if missing {
                    let error = self.error_ty();
                    self.unify(ty, error);
                }
            } else if self.cx.locals
                && matches!(
                    self.kind(ty),
                    Kind::Param(_) | Kind::ScopedIndex(..) | Kind::LocalTerm(_)
                )
            {
                // Permission search runs after inference. Record only keys
                // that the result fixed in the scope of the original call.
                let fixed = self.call_input_indices.entry(call).or_default();
                if !fixed.contains(&index) {
                    fixed.push(index);
                }
            }
        }
        // A number can be a part of the interface that fixes these.
        for (argument, ty, expected) in std::mem::take(&mut self.closure_places) {
            let expected = Exp {
                ty: expected,
                why: None,
            };
            self.expect(argument, ty, Some(&expected));
        }
        // `_` stands for a proof, or for the proposition expected, as in
        // `assume!(_)` (`logic.hole`); where nothing says that a proof is
        // expected, it stands for nothing (`types.tuple.dependent`)
        for OpenHole { span, ty, prove } in std::mem::take(&mut self.open_holes) {
            let ty = self.zonk(ty);
            // a type in error is reported already; one type checking does
            // not compute, such as a proof function's premise, is checked
            // where the proof is found
            if self.contains_ty(ty, self.common.error) || ty == self.common.unknown {
                continue;
            }
            let d = match self.kind(ty) {
                Kind::Proof => continue,
                _ if prove => {
                    self.nothing_due(span);
                    continue;
                }
                Kind::Prop => continue,
                Kind::Var(_) => Diagnostic::new(
                    codes::HOLE_NOT_PROOF,
                    "nothing says which proof this `_` stands for",
                    span,
                    "no stated type",
                )
                .help(
                    "state the type of the value it is part of, such as \
                     `let r: Option<(x: u32, @(x < 10))> = Some((0, _));`",
                ),
                // a value of another type (`logic.hole`)
                _ => {
                    let shown = self.show(ty);
                    Diagnostic::new(
                        codes::MISMATCH,
                        "a hole can only stand for a proof",
                        span,
                        format!("a `{shown}` is expected here"),
                    )
                    .help("write the value")
                }
            };
            self.report(d);
        }
        // the hidden types of `let`s' and of a result's `Some` types
        // (`gen.some.let`, `gen.some.result`)
        let let_hidden = self.let_hidden();
        let hidden = self
            .hidden_results(&let_hidden)
            .map(|types| HiddenTypes::new(self.tys.view(), &types));
        for (span, elem, len) in std::mem::take(&mut self.repeats) {
            let elem = self.final_type(elem);
            if self.kind(len).number() != Some(1)
                && !matches!(self.kind(elem), Kind::Error | Kind::Unknown | Kind::Var(_))
                && !crate::is_copy(
                    self.tys.view(),
                    self.cx.sigs,
                    crate::Scope::of(&self.f),
                    elem,
                )
            {
                self.report(
                    Diagnostic::new(
                        codes::GENERIC_REQUIREMENT,
                        "a repeated value must be Copy",
                        span,
                        "the element type does not promise Copy",
                    )
                    .help("construct each element separately or require Copy"),
                );
            }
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
            if self.opaque_type(ty) {
                if failed_chains.insert(group) {
                    self.report(Diagnostic::new(
                        codes::NO_OPERATOR,
                        "types cannot be compared",
                        span,
                        "a type is opaque while computing code",
                    ));
                }
                continue;
            }
            let ordered = !matches!(op, "==" | "!=");
            if self.f.const_fn {
                let actual = self.final_type(ty);
                match self.kind(actual) {
                    Kind::Std(Std::Ptr | Std::Static, _) | Kind::FnPtr(..) => {
                        self.non_const(span, "a comparison of addresses")
                    }
                    Kind::Adt(..)
                    | Kind::Tuple(_)
                    | Kind::Param(_)
                    | Kind::Associated(..)
                    | Kind::Array(..)
                    | Kind::Slice(_)
                    | Kind::Str => self.non_const(span, "a comparison through a trait"),
                    _ => {}
                }
            }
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
                // A failed inference (e.g. conflicting defaults) already has a
                // diagnostic. No impl search can establish a bound on its error type.
                let receiver = self.zonk(ty);
                if self.contains_ty(receiver, self.common.error) {
                    continue;
                }
                let what = if matches!(self.kind(self.shallow(ty)), Kind::FnPtr(..)) {
                    "function pointers are not compared"
                } else if ordered {
                    "ordering is defined on numbers and characters, and on types that implement `PartialOrd`"
                } else {
                    "equality is defined on primitive types, and on types that implement `PartialEq`"
                };
                // a chain whose operands do not compare is one error
                if failed_chains.insert(group) {
                    let operand = self.compared(node);
                    self.no_operator(op, span, ty, operand, what);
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
        if let Some(start) = self.definition_calls {
            for &(_, target, _) in &self.calls[start..] {
                if self.cx.sigs.fns[target.0 as usize].vis != Vis::Public {
                    self.exposure.push(Use::Helper(target));
                }
            }
        }
        let mut constructions = self.any_witnesses(&mut implementations);
        self.pointer_entries_fungible();
        // Checking the body of a literal can discover another call with
        // its own literal. Visit those calls before freezing the call table
        // so the driver can lower the inner callback first. A named local
        // can appear at several call sites, so process each node once.
        let mut callbacks = FastMap::default();
        if self.cx.locals {
            let mut i = 0;
            while i < self.calls.len() {
                let (node, function, args) = &self.calls[i];
                i += 1;
                if self.cx.sigs.fns[function.0 as usize].bounds.is_empty()
                    || callbacks.contains_key(node)
                {
                    continue;
                }
                if self.closure_initializers.is_empty()
                    && self
                        .cx
                        .reader
                        .node(self.file, *node)
                        .child(K::Args)
                        .is_none_or(|args| args.child(K::ClosureExpr).is_none())
                {
                    continue;
                }
                let (node, function, mut args) = (*node, *function, args.clone());
                for ty in &mut args {
                    *ty = self.final_type(*ty);
                }
                let inputs = self.callback_inputs(node, function, &args);
                if !inputs.is_empty() {
                    callbacks.insert(node, inputs);
                }
            }
        }
        // the calls in those closures' bodies have their own defaults
        self.take_call_defaults(None);
        let incomplete = self.diags.iter().any(|(_, d)| !d.is_warning());
        let mut calls = std::mem::take(&mut self.calls);
        let mut call_impls: Vec<Option<Vec<CallImpl>>> = Vec::with_capacity(calls.len());
        let mut call_contracts: Vec<Vec<Ty>> = Vec::with_capacity(calls.len());
        for (_, fid, arguments) in &mut calls {
            for t in arguments.iter_mut() {
                *t = self.final_type(*t);
            }
            let callee = &self.cx.sigs.fns[fid.0 as usize];
            // elaboration reads a logical argument, and any argument of a
            // logic call, from the proofs given
            for (g, &t) in callee.generics.iter().zip(arguments.iter()) {
                if callee.logic || g.kind == GenericKind::Logical {
                    let mut open = Vec::new();
                    self.open_parts(t, &mut open);
                    self.open_known.extend(open);
                }
            }
        }
        // a variable's own type says more than a later call that needs it
        self.undetermined_locals();
        self.locals_sized();
        self.body_applications();
        self.ignored_values();
        for (node, fid, arguments) in &mut calls {
            let callee = &self.cx.sigs.fns[fid.0 as usize];
            let mut contract = Vec::new();
            if self.cx.locals {
                let values = self.call_values.get(node).cloned().unwrap_or_default();
                for e in &callee.contract_tys {
                    let t = self.tys.subst(e.ty, arguments);
                    let t = self.tys.subst_values(t, &values);
                    contract.push(self.resolved_type(t));
                }
            }
            call_contracts.push(contract);
            let span = self.cx.reader.node(self.file, *node).span();
            if callee.bounds.is_empty() {
                call_impls.push(Some(Vec::new()));
            } else {
                call_impls.push(None);
            }
            if callee.generics.is_empty() {
                continue;
            }
            let file = self.file;
            let here = |(f, d): &(FileId, Diagnostic)| {
                *f == file
                    && !d.is_warning()
                    && (span.start..span.end).contains(&d.primary.span.start)
            };
            if let Some((_, d)) = self.diags.iter().find(|d| here(d)) {
                // Adding a borrow cannot make an unsized type admissible
                // for a sized parameter. Diagnose the type argument first.
                if d.code == codes::WRONG_MODE
                    && self.unsized_arguments(span, *fid, callee, arguments)
                {
                    self.diags
                        .retain(|d| !here(d) || d.1.code != codes::WRONG_MODE);
                }
                continue;
            }
            // what a call leaves open makes its bounds unknown too
            if self.undetermined_types(span, callee, arguments, incomplete) {
                continue;
            }
            if self.unsized_arguments(span, *fid, callee, arguments) {
                continue;
            }
            let address = self.extern_addresses.contains(node);
            self.closed_arguments(span, callee, arguments, address);
            self.arguments_sized(span, callee, arguments);
            if !callee.logic
                && !(0u32..)
                    .zip(&*arguments)
                    .all(|(i, t)| self.require_size_at(callee, i, *t, span))
            {
                continue;
            }
            for &projection in &callee.projected_copy {
                let ty = self.tys.subst(projection, arguments);
                let ty = self.resolved_type(ty);
                if !self.f.projected_copy.contains(&ty)
                    && let Ok(Some(_)) = crate::queries::associated_value_classes(
                        &self.cx.reader,
                        self.cx.sigs,
                        &self.tys,
                        (self.f.file, &self.f.generics, &self.f.bounds),
                        ty,
                        crate::queries::Asked {
                            copy: true,
                            ..Default::default()
                        },
                    )
                {
                    let shown = self.show(ty);
                    self.report(Diagnostic::new(
                        codes::GENERIC_REQUIREMENT,
                        format!("`{}` requires `{shown}: Copy`", callee.name),
                        span,
                        "this associated type is not known to be Copy",
                    ));
                }
            }
            let required: Vec<_> = callee
                .bounds
                .iter()
                .map(|b| TraitApplication {
                    interface: b.interface,
                    receiver: self.tys.subst(b.receiver, arguments),
                    arguments: b
                        .arguments
                        .iter()
                        .map(|t| {
                            // Compare prerequisites in the caller's equality scope.
                            let instantiated = self.tys.subst(*t, arguments);
                            self.resolved_type(instantiated)
                        })
                        .collect(),
                })
                .collect();
            let keep_evidence = self.cx.locals
                || self.cx.sigs.has_generated_traits()
                || self.unfolds.iter().any(|(site, _)| site == node);
            // A generated method can use the projected prerequisites
            // of its own interface. Never assume its implementation.
            let mut scope = std::borrow::Cow::Borrowed(self.f.as_ref());
            if self.computing_code
                && !required.is_empty()
                && let Some(interface) = crate::items::quoted_interface(
                    &self.cx.reader,
                    self.cx.sigs,
                    self.file,
                    self.cx.reader.node(self.file, *node),
                )
                .or_else(|| {
                    crate::items::fragment_interface(
                        &self.cx.reader,
                        self.file,
                        self.cx.reader.node(self.file, *node),
                        self.cx.reader.node(self.file, self.sig.node),
                    )
                })
                && let Some(header) = self.cx.sigs.traits.get(&interface)
            {
                for required in &header.bounds {
                    if matches!(self.kind(required.receiver), Kind::Associated(..))
                        && required.arguments.is_empty()
                    {
                        scope.to_mut().bounds.push(required.clone());
                    }
                }
            }
            if let [goal] = required.as_slice()
                && callee.trait_owner == Some(goal.interface)
                && self
                    .cx
                    .reader
                    .std()
                    .is_lang(goal.interface, "logic.partial_equiv")
            {
                match crate::founded::relation_evidence(self.cx.sigs, &mut self.tys, &scope, goal) {
                    Err(crate::founded::RelationFailure::Unpublished) => continue,
                    Ok(found) => {
                        if keep_evidence {
                            let mut selected = Vec::new();
                            found.collect_impls(&mut selected);
                            retain_implementations(&mut implementations, selected);
                            *call_impls.last_mut().unwrap() = Some(vec![found]);
                        }
                    }
                    Err(crate::founded::RelationFailure::Missing) => {
                        // Keep operator diagnostics at the comparison, including
                        // a chain link keyed by its first token. An explicit
                        // call still reports the unsatisfied method bound.
                        let site = self.cx.reader.node(self.file, *node);
                        if site.is_token() || site.kind() == K::BinExpr {
                            let (op, at) = if site.is_token() {
                                ("==".to_owned(), site.span())
                            } else {
                                self.operator(site)
                            };
                            let shown = self.show(goal.receiver);
                            self.report(
                            Diagnostic::new(
                                codes::NO_OPERATOR,
                                format!("`{op}` is not defined for `{shown}`"),
                                at,
                                format!("missing `{shown}: PartialEquiv`"),
                            )
                            .help(
                                "supply the logical comparison, or use `===` or `!==` for sameness",
                            ),
                        );
                        } else {
                            self.missing_requirement(
                                span,
                                callee,
                                arguments,
                                &required,
                                crate::queries::RequirementFailure::Bound(0),
                            );
                        }
                    }
                }
                continue;
            }
            let sigs = self.cx.sigs;
            let receiver_requirement = |b: &crate::items::TraitApplication| {
                callee.trait_owner.is_some_and(|owner| owner != b.interface)
                    && matches!(sigs.interner.global_kind(b.receiver), Kind::Param(0))
            };
            let requirements = crate::queries::call_requirements(
                &self.cx.reader,
                self.cx.sigs,
                &self.tys,
                &scope,
                callee,
                arguments,
                &required,
            );
            // The direct evidence fallback must see the same prerequisites
            // as the query. Keep them local to this call in the quotation.
            let outer = match scope {
                std::borrow::Cow::Owned(method) => Some(std::mem::replace(
                    &mut self.f,
                    std::borrow::Cow::Owned(method),
                )),
                std::borrow::Cow::Borrowed(_) => None,
            };
            match requirements {
                Ok(crate::queries::CallEvidence::Missing(missing)) => {
                    self.missing_requirement(span, callee, arguments, &required, missing)
                }
                Ok(crate::queries::CallEvidence::Satisfied(selected, picked))
                    if keep_evidence || self.cx.impl_conditions =>
                {
                    // whether any implementation has equality bounds
                    crate::record::record(crate::record::Dep::Derived(4));
                    let found = self.call_impls(&required, &picked, 0);
                    if found.is_none()
                        && let Some(i) = self.unmet_beneath(&required, &picked)
                    {
                        let missing = crate::queries::RequirementFailure::Bound(i);
                        self.missing_requirement(span, callee, arguments, &required, missing);
                    }
                    if let Some(found) = &found
                        && self.cx.impl_conditions
                    {
                        self.impl_conditions(span, found);
                    }
                    if keep_evidence {
                        retain_implementations(&mut implementations, selected);
                        *call_impls.last_mut().unwrap() = found;
                    }
                }
                // a bound that this function's own bounds do not give, and
                // that no implementation's head could give, is not met,
                // whatever the solver could represent of the others
                Err(_) if let Some(k) = self.unmet_by_heads(&required) => {
                    self.missing_requirement(
                        span,
                        callee,
                        arguments,
                        &required,
                        crate::queries::RequirementFailure::Bound(k),
                    );
                }
                // what the solver cannot represent may still be met
                // directly: by the caller's own requirements, or by the
                // implementation whose head is the requirement itself
                Err(_e)
                    if keep_evidence
                        || callee.bounds.iter().any(receiver_requirement)
                        || !crate::items::projected(self.cx.sigs, callee).is_empty() =>
                {
                    if let Some(picked) = self.direct_evidence(&required, 0) {
                        let found = self.call_impls(&required, &picked, 0);
                        if found.is_none()
                            && let Some(i) = self.unmet_beneath(&required, &picked)
                        {
                            let missing = crate::queries::RequirementFailure::Bound(i);
                            self.missing_requirement(span, callee, arguments, &required, missing);
                        }
                        if let Some(found) = &found
                            && self.cx.impl_conditions
                        {
                            self.impl_conditions(span, found);
                        }
                        if let Some(found) = &found {
                            let mut ids = Vec::new();
                            for c in found {
                                c.collect_impls(&mut ids);
                            }
                            retain_implementations(&mut implementations, ids);
                        }
                        *call_impls.last_mut().unwrap() = found;
                    } else if let Some(i) = callee.bounds.iter().enumerate().position(|(i, b)| {
                        self.direct_evidence(&required[i..=i], 0).is_none()
                            && (matches!(self.tys.kind(b.receiver), Kind::Associated(..))
                                || receiver_requirement(b)
                                || self.unmet(&required[i]))
                    }) {
                        self.missing_requirement(
                            span,
                            callee,
                            arguments,
                            &required,
                            crate::queries::RequirementFailure::Bound(i),
                        );
                    }
                }
                _ => {}
            }
            if let Some(outer) = outer {
                self.f = outer;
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
        // An opening is checked only after the ordinary call's evidence
        // is available, even for clients that do not retain typed bodies.
        for (i, (node, span)) in std::mem::take(&mut self.unfolds).into_iter().enumerate() {
            let Some(((_, fid, arguments), evidence)) = calls
                .iter()
                .zip(&call_impls)
                .rev()
                .find(|((site, ..), _)| *site == node)
            else {
                continue;
            };
            let selected = match evidence.as_deref().and_then(|es| es.first()) {
                Some(CallImpl::Impl { id, .. }) => Some(*id),
                _ => None,
            };
            if let Some(target) = self.unfold_access(*fid, selected, arguments, span)
                && i < self.signature_unfolds
            {
                self.exposure.push(Use::Opening(node, target));
                // Its visibility decides who can name what this shows.
                if let Some(receiver) = implementor(self.cx.sigs, self.sig) {
                    self.cx.reader.item(receiver);
                }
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
        for d in self.decided() {
            if self.f.const_fn {
                self.non_const(
                    self.cx.reader.node(self.file, d.node).span(),
                    "a comparison through a trait",
                );
            }
            let mut selected = Vec::new();
            d.by.collect_impls(&mut selected);
            retain_implementations(&mut implementations, selected);
            calls.push((d.node, d.member, vec![d.ty]));
            call_impls.push(Some(vec![d.by]));
            call_contracts.push(Vec::new());
        }
        for (node, proof, arguments) in self.decided_calls(&calls) {
            if self.f.const_fn {
                let callee = &self.cx.sigs.fns[proof.0 as usize];
                if !callee.const_fn && !callee.logic && !callee.erase {
                    self.const_call(self.cx.reader.node(self.file, node), proof, callee);
                }
            }
            if let Some(impls) = self.member_impls(proof, &arguments) {
                calls.push((node, proof, arguments));
                call_impls.push(Some(impls));
                call_contracts.push(Vec::new());
            }
        }
        let dispatch = if self.cx.module_template
            || !self.cx.sigs.declaring_methods.is_empty()
            || !self.cx.sigs.declaring_helpers().is_empty()
        {
            crate::declaring_calls::Dispatch::collect(
                self.cx.sigs,
                self.sig,
                calls
                    .iter()
                    .zip(&call_impls)
                    .map(|((n, f, _), proof)| (*n, *f, proof.as_deref())),
            )
        } else {
            Default::default()
        };
        let generated_read = crate::declaring_calls::first_read(
            &self.cx.reader.unrecorded().world,
            self.cx.sigs,
            &self.f,
            &self.tys,
            calls
                .iter()
                .map(|(node, f, args)| (*node, *f, args.first().copied())),
        );
        if self.cx.foreign.objects() && !self.f.logic {
            let mut owned: Vec<_> = self
                .locals
                .values()
                .filter(|l| l.mode == Mode::Val && l.origin == Origin::Let)
                .map(|l| (l.span, l.ty))
                .collect();
            owned.sort_by_key(|(span, _)| span.start);
            for (span, ty) in owned {
                let ty = self.final_type(ty);
                self.require_size(ty, span);
            }
        }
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
        let mut scopes = FastMap::default();
        let mut source_projections = FastMap::default();
        let body = self.cx.locals.then(|| {
            // Only after source selection may a bound expose its representation.
            if !let_hidden.is_empty() || !self.cx.sigs.hidden.is_empty() {
                for evidence in call_impls
                    .iter_mut()
                    .flatten()
                    .flatten()
                    .chain(constructions.iter_mut().flat_map(|c| &mut c.impls))
                {
                    self.lower_some_evidence(evidence, &let_hidden);
                }
            }
            let calls: Vec<_> = calls
                .into_iter()
                .zip(call_impls)
                .zip(call_contracts)
                .map(|(((node, function, arguments), impls), contract)| {
                    let mut contract = contract;
                    if let Some(evidence) = impls.as_deref() {
                        for ty in &mut contract {
                            if matches!(self.tys.kind(*ty), Kind::Associated(..)) {
                                let output = crate::projection::call_output(
                                    self.cx.sigs,
                                    &mut self.tys,
                                    *ty,
                                    evidence,
                                    true,
                                );
                                *ty = self.resolved_type(output);
                            }
                        }
                    }
                    let callback_inputs = callbacks.remove(&node).unwrap_or_default();
                    let mut arguments = arguments;
                    for arg in &mut arguments {
                        if matches!(self.kind(*arg), Kind::Associated(..)) {
                            *arg = self.represented_receiver(*arg, &let_hidden);
                        }
                    }
                    let callee = &self.cx.sigs.fns[function.0 as usize];
                    let written = arguments.len();
                    for projection in crate::items::projected(self.cx.sigs, callee) {
                        let input = self.tys.subst(projection, &arguments[..written]);
                        arguments.push(self.resolved_type(input));
                    }
                    (
                        node,
                        BodyCall {
                            callback_inputs,
                            function,
                            arguments,
                            contract,
                            output_names: self.call_output_names.remove(&node).unwrap_or_default(),
                            impls,
                            agreements: self.call_agreements.remove(&node).unwrap_or_default(),
                        },
                    )
                })
                .collect();
            let mut between = FastMap::default();
            for (&n, step) in &self.steps.clone() {
                if step.between().is_empty() {
                    continue;
                }
                let site = deref::step_site(self.cx.reader.node(self.file, n)).index();
                let types = step.between().iter().map(|&t| {
                    let ty = self.final_type(t);
                    self.represented_receiver(ty, &let_hidden)
                });
                between.insert(site, types.collect());
            }
            let (calls, chains) = separate_chains(calls, between);
            let exprs: Vec<(u32, Ty)> = std::mem::take(&mut self.exprs);
            let exprs = exprs
                .into_iter()
                .map(|(n, t)| {
                    let mut ty = self.final_type(t);
                    if matches!(self.tys.kind(ty), Kind::Associated(..)) {
                        source_projections.insert(n, ty);
                        ty = self.represented_receiver(ty, &let_hidden);
                    }
                    if matches!(self.tys.kind(ty), Kind::Associated(..))
                        && let Some(evidence) = calls.get(&n).and_then(|c| c.impls.as_deref())
                    {
                        ty = crate::projection::call_output(
                            self.cx.sigs,
                            &mut self.tys,
                            ty,
                            evidence,
                            false,
                        );
                    }
                    (n, ty)
                })
                .collect();
            let pats: Vec<(u32, Ty)> = std::mem::take(&mut self.pats);
            let pats = pats
                .into_iter()
                .map(|(n, t)| (n, self.final_type(t)))
                .collect();
            let found = std::mem::take(&mut self.scopes);
            scopes = found
                .into_iter()
                .map(|(n, e)| {
                    let e = e.map_types(&mut |t| Some(self.final_type(t)));
                    (n, e.expect("every type has a final form"))
                })
                .collect();
            let mut selected = Vec::new();
            for found in scopes.values().filter_map(|e| e.evidence.as_ref()) {
                found.collect_impls(&mut selected);
            }
            retain_implementations(&mut implementations, selected);
            let all: Vec<(u32, Local)> = self.locals.iter().map(|(d, l)| (*d, l.clone())).collect();
            let locals = all
                .into_iter()
                .map(|(d, l)| {
                    let mut ty = self.final_type(l.ty);
                    if matches!(self.kind(ty), Kind::Associated(..)) {
                        source_projections.insert(d, ty);
                        ty = self.represented_receiver(ty, &let_hidden);
                    }
                    (
                        d,
                        BodyLocal {
                            opaque_linear: l.mode == Mode::Val
                                && self.opaque_linear(
                                    source_projections.get(&d).copied().unwrap_or(ty),
                                ),
                            ty,
                            mode: l.mode,
                            mutable: l.mutable,
                        },
                    )
                })
                .collect();

            (exprs, pats, locals, calls, chains)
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
        let prop_types: FastMap<u32, Vec<Ty>> = std::mem::take(&mut self.prop_types)
            .into_iter()
            .map(|(n, types)| (n, types.iter().map(|t| self.final_type(*t)).collect()))
            .collect();
        let generated_read = generated_read.or_else(|| {
            crate::declaring_calls::evidence_read(
                &self.cx.reader.unrecorded().world,
                self.cx.sigs,
                self.sig,
                &implementations,
                &dispatch,
            )
        });
        FnResult {
            diags: self.diags,
            locals,
            callees,
            generated_read,
            dispatch,
            exposure: self.exposure,
            body: body.map(|(exprs, pats, locals, calls, chains)| Body {
                local: self.tys.into_local(),
                source_projections,
                exprs,
                pats,
                locals,
                calls,
                chains,
                implementations,
                call_input_indices: self.call_input_indices,
                passed_names: self.passed_names,
                builtins: self.builtins,
                names: self.names,
                scopes: std::mem::take(&mut scopes),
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
                models: {
                    let mut models = self.models;
                    models.sort_unstable();
                    models.dedup();
                    models
                },
                to_int: {
                    let mut to_int = self.to_int;
                    to_int.sort_unstable();
                    to_int.dedup();
                    to_int
                },
                handles: {
                    let mut handles = self.handles;
                    handles.sort_unstable();
                    handles.dedup();
                    handles
                },
                prop_types,
                unwritten: {
                    let mut unwritten = self.unwritten;
                    unwritten.sort_unstable();
                    unwritten
                },
                opened,
                let_hidden: let_hidden
                    .into_iter()
                    .map(|(i, ty)| {
                        let g = &self.f.generics[i as usize];
                        (i, ty, g.copy, g.maybe_linear)
                    })
                    .collect(),
                constructions,
            }),
            logical: None,
            hidden,
        }
    }

    /// The source sees only the declared bounds. Core sees the hidden
    /// receiver instead, so supply the witness for that receiver.
    fn lower_some_evidence(&mut self, evidence: &mut CallImpl, lets: &[(u32, Ty)]) {
        let goal = match evidence {
            CallImpl::Bound(goal) => goal,
            CallImpl::Impl { nested, .. } | CallImpl::Builtin { nested, .. } => {
                for e in nested {
                    self.lower_some_evidence(e, lets);
                }
                return;
            }
        };
        let receiver = self.represented_receiver(goal.receiver, lets);
        if receiver == goal.receiver {
            return;
        }
        let concrete = TraitApplication {
            receiver,
            ..goal.clone()
        };
        if let Some(mut found) = self.nested_impls((self.file, &[]), &[], &[concrete], 0)
            && let Some(mut selected) = found.pop()
        {
            self.lower_some_evidence(&mut selected, lets);
            *evidence = selected;
        }
    }

    // A projection can itself be the receiver of a member call. Resolve
    // it with the private evidence only after checking the public bound.
    fn represented_receiver(&mut self, mut receiver: Ty, lets: &[(u32, Ty)]) -> Ty {
        loop {
            match self.kind(receiver) {
                Kind::Opaque(f, k, args) => {
                    let Some(hidden) = self.cx.sigs.hidden_type(f, k) else {
                        return receiver;
                    };
                    let args = self.tys.list(args).to_vec();
                    receiver = self.tys.subst(hidden, &args);
                }
                Kind::Param(i) => {
                    let Some(&(_, ty)) = lets.iter().find(|(p, _)| *p == i) else {
                        break;
                    };
                    receiver = ty;
                }
                Kind::Associated(id, member, parts, own) => {
                    let mut parts = self.tys.list(parts).to_vec();
                    let Some(base) = parts.first_mut() else {
                        break;
                    };
                    let r = self.represented_receiver(*base, lets);
                    if *base == r {
                        break;
                    }
                    *base = r;
                    let args = self.tys.mk_list(&parts);
                    let projection = self.tys.mk(Kind::Associated(id, member, args, own));
                    return self.projections_resolved(projection);
                }
                _ => break,
            }
        }
        receiver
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
            let (id, chosen) = match pick {
                crate::queries::Picked::Bound => {
                    out.push(CallImpl::Bound(TraitApplication {
                        interface: goal.interface,
                        receiver: self.final_type(goal.receiver),
                        arguments: goal.arguments.iter().map(|t| self.final_type(*t)).collect(),
                    }));
                    continue;
                }
                crate::queries::Picked::Impl(id, nested) => (*id, nested.as_deref()),
                crate::queries::Picked::Builtin(met) => {
                    let goal = TraitApplication {
                        interface: goal.interface,
                        receiver: self.final_type(goal.receiver),
                        arguments: goal.arguments.iter().map(|t| self.final_type(*t)).collect(),
                    };
                    if Some(goal.interface) == sigs.drop_trait {
                        out.push(CallImpl::Builtin {
                            goal,
                            nested: vec![],
                        });
                        continue;
                    }
                    let Kind::Tuple(parts) = self.kind(goal.receiver) else {
                        return None;
                    };
                    let parts: Vec<TraitApplication> = self
                        .tys
                        .list(parts)
                        .iter()
                        .map(|&receiver| TraitApplication {
                            interface: goal.interface,
                            receiver,
                            arguments: goal.arguments.clone(),
                        })
                        .collect();
                    let nested = self.call_impls(&parts, met, depth + 1)?;
                    out.push(CallImpl::Builtin { goal, nested });
                    continue;
                }
            };
            let imp = &sigs.impls[id.0 as usize];
            let fresh = self.fresh_args(imp.generics.len());
            let head = imp.application()?;
            let receiver = self.tys.subst(head.receiver, &fresh);
            // a bound written with logical arguments (`T: Tagged<a>`) holds
            // them in place; an implementation's head keeps them apart,
            // outside selection, and they fix its index parameters
            let (types, indices) = split_logical(sigs, goal);
            // A projection says nothing of its arguments in general, but
            // the structural model `ModelOf<S<P..>>` that a head may name
            // does (RFC 0072): match it as selection did.
            for (&part, &at) in std::iter::once((&head.receiver, &goal.receiver))
                .chain(head.arguments.iter().zip(&types))
            {
                if !crate::founded::names_associated(&self.tys, part) {
                    continue;
                }
                let at = self.final_type(at);
                let mut found = vec![None; fresh.len()];
                crate::founded::matches(&self.tys, part, at, &mut found);
                for (&arg, found) in fresh.iter().zip(found) {
                    if let Some(found) = found {
                        self.unify(arg, found);
                    }
                }
            }
            if !self.unify_head(receiver, goal.receiver) || head.arguments.len() != types.len() {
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
            for (parameter, projection) in crate::founded::fixed(&self.tys, imp) {
                let value = self.tys.subst(projection, &fresh);
                let value = self.resolved_type(value);
                self.unify(fresh[parameter as usize], value);
            }
            let mut args: Vec<Ty> = fresh.iter().map(|t| self.final_type(*t)).collect();
            let projected = crate::founded::projected_bounds(&self.tys, imp, &[]);
            let mut own: Vec<TraitApplication> = Vec::with_capacity(imp.bounds.len());
            for (i, b) in imp.bounds.iter().enumerate() {
                let resolve = projected.contains(&i);
                let mut at = |t: Ty| {
                    let t = self.tys.subst(t, &args);
                    if resolve { self.resolved_type(t) } else { t }
                };
                own.push(TraitApplication {
                    interface: b.interface,
                    receiver: at(b.receiver),
                    arguments: b.arguments.iter().map(|&t| at(t)).collect(),
                });
            }
            if !projected.is_empty() {
                for projection in crate::items::impl_projected(sigs, imp) {
                    let value = self.tys.subst(projection, &args[..fresh.len()]);
                    let value = self.resolved_type(value);
                    args.push(value);
                }
            }
            let nested = match chosen {
                Some(chosen) => self.call_impls(&own, chosen, depth + 1)?,
                None => {
                    let args = &args[..fresh.len()];
                    self.nested_impls((imp.file, &imp.generics), args, &own, depth)?
                }
            };
            out.push(CallImpl::Impl { id, args, nested });
        }
        Some(out)
    }

    /// Whether `t` is `ModelOf<T>` for a type parameter `T`.
    fn is_parameter_model(&self, t: Ty) -> bool {
        let Kind::Associated(i, _, args, _) = self.tys.kind(t) else {
            return false;
        };
        self.cx.sigs.model_trait == Some(i)
            && matches!(self.tys.list(args), [a] if matches!(self.tys.kind(*a), Kind::Param(_)))
    }

    /// The first of `required` whose implementation, as `picked`, has a
    /// bound that nothing meets.
    fn unmet_beneath(
        &mut self,
        required: &[TraitApplication],
        picked: &[crate::queries::Picked],
    ) -> Option<usize> {
        (0..required.len().min(picked.len())).find(|&i| {
            self.unmet = false;
            self.call_impls(&required[i..=i], &picked[i..=i], 0)
                .is_none()
                && self.unmet
        })
    }

    /// What meets each requirement `own` of an implementation whose
    /// parameters are `generics`, at the arguments `args`.
    fn nested_impls(
        &mut self,
        generics: (FileId, &[Generic]),
        args: &[Ty],
        own: &[TraitApplication],
        depth: usize,
    ) -> Option<Vec<CallImpl>> {
        if own.is_empty() {
            return Some(Vec::new());
        }
        match crate::queries::parameter_requirements(
            &self.cx.reader,
            self.cx.sigs,
            &self.tys,
            &self.f,
            generics,
            args,
            own,
        ) {
            Ok(crate::queries::CallEvidence::Satisfied(_, picked)) => {
                self.call_impls(own, &picked, depth + 1)
            }
            Err(_) => match self.direct_evidence(own, depth + 1) {
                Some(picked) => self.call_impls(own, &picked, depth + 1),
                None => {
                    // only a bound of the caller can say something of a
                    // type parameter's associated type
                    self.unmet = (0..own.len()).any(|i| {
                        self.is_parameter_model(own[i].receiver)
                            && self.direct_evidence(&own[i..=i], depth + 1).is_none()
                    });
                    None
                }
            },
            Ok(crate::queries::CallEvidence::Missing(_)) => {
                self.unmet = true;
                None
            }
        }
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
            // Model needs no explicit implementation (types.logical.model).
            if assumed.contains(&goal) || sigs.met_by_every(goal.interface) {
                picked.push(crate::queries::Picked::Bound);
                continue;
            }
            // `Typed` by the type's structure, its parameters by what is
            // assumed (`logic.typeid`)
            if Some(goal.interface) == sigs.typed_trait {
                let parts = sigs.typed_parts(&self.tys, goal.receiver)?;
                let met = parts.into_iter().all(|t| {
                    assumed.contains(&TraitApplication {
                        interface: goal.interface,
                        receiver: t,
                        arguments: vec![],
                    })
                });
                if !met {
                    return None;
                }
                picked.push(crate::queries::Picked::Bound);
                continue;
            }
            // the implementations of the goal's trait alone (RFC 0056):
            // a body reads that trait's set, not every implementation
            // Both exact equality and founded::matches use the receiver
            // as it stands. A parameter or projection cannot match the
            // head of an implementation for a struct or enum.
            let all = sigs.impls_of_trait.get(&goal.interface)?;
            let candidates = || all.matching(self.tys.kind(goal.receiver));
            let mut heads = candidates().filter(|&i| {
                sigs.impls.get(i.0 as usize).is_some_and(|imp| {
                    (imp.generics.is_empty() || self.f.owner == Some(i))
                        && imp.application().as_ref() == Some(&goal)
                })
            });
            let i = match (heads.next(), heads.next()) {
                (Some(i), None) => i,
                (None, _) => self.match_generic_head(candidates(), &goal)?.0,
                _ => return None,
            };
            picked.push(crate::queries::Picked::Impl(i, None));
        }
        Some(picked)
    }

    /// Whether nothing meets this requirement here, whatever else its call
    /// requires. Some of its arguments may not be known.
    fn unmet(&mut self, goal: &TraitApplication) -> bool {
        use crate::queries::CallEvidence;
        let alone = crate::queries::parameter_requirements(
            &self.cx.reader,
            self.cx.sigs,
            &self.tys,
            &self.f,
            (self.file, &[]),
            &[],
            std::slice::from_ref(goal),
        );
        match alone {
            Ok(CallEvidence::Missing(_)) => true,
            Ok(CallEvidence::Satisfied(..)) => false,
            // The compiler provides implementations of traits without
            // arguments only.
            Err(_) => {
                !goal.arguments.is_empty()
                    && !crate::coherence::may_implement(
                        self.cx.sigs,
                        &self.tys,
                        goal.interface,
                        goal.receiver,
                    )
                    && !(self.assumed_requirements().iter())
                        .any(|b| (b.interface, b.receiver) == (goal.interface, goal.receiver))
            }
        }
    }

    /// The one generic implementation whose head is `goal` at some
    /// arguments, each of its type parameters fixed by the match: its
    /// logical parameters (`impl<key: Asset<R>> Tr for Right<R>(key)`)
    /// are left to the indices, outside selection (`gen.impl.coherence`).
    /// Used where the solver cannot represent the receiver, as a record
    /// holding a permission.
    fn match_generic_head(
        &self,
        candidates: impl Iterator<Item = ImplId>,
        goal: &TraitApplication,
    ) -> Option<(ImplId, Vec<Option<Ty>>)> {
        let (ordinary, _) = split_logical(self.cx.sigs, goal);
        let mut found = candidates.filter_map(|i| {
            let imp = self.cx.sigs.impls.get(i.0 as usize)?;
            let head = imp.application()?;
            if imp.generics.is_empty() || head.arguments.len() != ordinary.len() {
                return None;
            }
            let mut subst = vec![None; imp.generics.len()];
            let fixed = crate::founded::fixed(&self.tys, imp);
            (crate::founded::matches(&self.tys, head.receiver, goal.receiver, &mut subst)
                && head
                    .arguments
                    .iter()
                    .zip(&ordinary)
                    .all(|(&p, &a)| crate::founded::matches(&self.tys, p, a, &mut subst))
                && imp
                    .generics
                    .iter()
                    .zip(&subst)
                    .enumerate()
                    .all(|(i, (g, s))| {
                        s.is_some()
                            || g.kind != GenericKind::Type
                            || fixed.iter().any(|&(p, _)| p as usize == i)
                    }))
            .then_some((i, subst))
        });
        let one = found.next()?;
        found.next().is_none().then_some(one)
    }

    /// During expression checking the call witness is still pending.
    /// Project a bare type parameter only for a unique unconditional
    /// head. The call must still resolve and supply its evidence.
    fn head_output(&self, result: Ty) -> Option<Ty> {
        let Kind::Associated(interface, token, parts, _) = self.kind(result) else {
            return None;
        };
        let sigs = self.cx.sigs;
        let item = sigs
            .traits
            .get(&interface)?
            .associated
            .iter()
            .find(|a| a.token == token && !a.indexed)?;
        let (&receiver, args) = self.tys.list(parts).split_first()?;
        let goal = TraitApplication {
            interface,
            receiver,
            arguments: args.to_vec(),
        };
        let candidates = sigs
            .impls_of_trait
            .get(&interface)?
            .matching(self.tys.kind(receiver));
        let (id, subst) = self.match_generic_head(candidates, &goal)?;
        let imp = &sigs.impls[id.0 as usize];
        if !imp.bounds.is_empty() || !imp.equalities.is_empty() {
            return None;
        }
        let Kind::Param(k) = self.kind(imp.associated_value(&item.name)?) else {
            return None;
        };
        subst.get(k as usize).copied().flatten()
    }

    /// The first requirement that this function's bounds do not give and
    /// that no implementation's head can match. For a type parameter of
    /// this function only a head with a bare type parameter as receiver
    /// could apply, as a parameter is no other type here. Only parameters
    /// and structural models are looked at.
    fn unmet_by_heads(&mut self, required: &[TraitApplication]) -> Option<usize> {
        let assumed = self.assumed_requirements();
        let sigs = self.cx.sigs;
        required.iter().position(|goal| {
            let goal = TraitApplication {
                interface: goal.interface,
                receiver: self.final_type(goal.receiver),
                arguments: goal.arguments.iter().map(|t| self.final_type(*t)).collect(),
            };
            if assumed.contains(&goal) {
                return false;
            }
            let implemented = sigs.impls_of_trait.get(&goal.interface);
            if matches!(self.tys.kind(goal.receiver), Kind::Param(_)) {
                return !(implemented.into_iter()).flat_map(|i| i.iter()).any(|&i| {
                    sigs.impls.get(i.0 as usize).is_some_and(|imp| {
                        imp.application()
                            .is_none_or(|h| matches!(self.tys.kind(h.receiver), Kind::Param(_)))
                    })
                });
            }
            // the structural model of a struct or enum is a type of its own
            // too (`core.check.impl.founded`)
            if !std::iter::once(&goal.receiver)
                .chain(&goal.arguments)
                .any(|&t| crate::projection::structural_source(sigs, &self.tys, t).is_some())
                || sigs.met_by_every(goal.interface)
                || Some(goal.interface) == sigs.typed_trait
                || implemented.is_none_or(|all| all.is_empty())
            {
                return false;
            }
            let (ordinary, _) = split_logical(sigs, &goal);
            let actual = std::iter::once(goal.receiver).chain(ordinary);
            crate::coherence::candidates(sigs, &self.tys, goal.interface, actual).0 == 0
        })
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

    /// What each implementation a call uses asks beyond its bounds holds at
    /// the arguments it is used at: what its bounds fix,
    /// `impl<I: Tr<N = U>> ..`, and that a `Closed` parameter's is closed.
    fn impl_conditions(&mut self, span: Span, found: &[CallImpl]) {
        for c in found {
            let (id, args, nested) = match c {
                CallImpl::Bound(_) => continue,
                CallImpl::Builtin { nested, .. } => {
                    self.impl_conditions(span, nested);
                    continue;
                }
                CallImpl::Impl { id, args, nested } => (id, args, nested),
            };
            self.impl_conditions(span, nested);
            let imp = &self.cx.sigs.impls[id.0 as usize];
            for (g, &a) in imp.generics.iter().zip(args) {
                if g.closed {
                    let implemented = self.tys.subst(imp.self_ty, args);
                    let requirer = format!("the implementation for `{}`", self.show(implemented));
                    self.closed_argument(span, &requirer, (imp.file, g), a);
                }
            }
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

    /// What `goal` needs is not found within the limits of a search.
    fn endless_requirement(&mut self, goal: &TraitApplication, span: Span) {
        let goal = format!(
            "`{}: {}`",
            self.show(goal.receiver),
            self.cx.reader.resolved().world.item(goal.interface).name
        );
        self.report(crate::founded::endless(&goal, span));
    }

    fn missing_requirement(
        &mut self,
        span: Span,
        callee: &FnSig,
        arguments: &[Ty],
        required: &[TraitApplication],
        failure: crate::queries::RequirementFailure,
    ) {
        use crate::queries::{Class, RequirementFailure as F};
        let lacks = match failure {
            F::Class(i, Class::Send) => self.why_local(arguments[i]),
            _ => None,
        };
        let (message, label, note, help, declaration) = match failure {
            F::Class(i, class) => {
                let class = class.name();
                let ty = self.show(arguments[i]);
                let p = &callee.generics[i];
                let default = class == "Send" || class == "Discard" && p.bound_nodes.is_empty();
                let decl = self.cx.reader.node(callee.file, callee.node);
                let why = if default
                    && !crate::items::asked_in_where(&self.cx.reader, callee.file, decl, p, class)
                {
                    format!("`{}` requires `{class}` by default", p.name)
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
            F::Endless(i) => {
                self.endless_requirement(&required[i], span);
                return;
            }
            F::Bound(i) => {
                let b = &required[i];
                let ty = self.show(b.receiver);
                let bound = self.show_bound(b);
                // Expansion has made a closure parameter's type generic.
                let closure = match self.tys.kind(callee.bounds[i].receiver) {
                    Kind::Param(g) => {
                        (callee.generics.get(g as usize)).filter(|g| Invented::spelled(&g.name))
                    }
                    _ => None,
                };
                let (help, declaration) = match closure {
                    Some(g) => (
                        "pass a closure",
                        self.cx.reader.node(callee.file, g.decl).span(),
                    ),
                    None => (
                        "provide an applicable implementation, or declare the required bound on the caller's type parameter",
                        callee.name_span,
                    ),
                };
                (
                    format!(
                        "`{ty}` does not satisfy `{bound}` required by `{}`",
                        callee.name
                    ),
                    format!("missing `{ty}: {bound}`"),
                    match crate::founded::missing_premise(
                        &self.cx.reader,
                        self.cx.sigs,
                        &mut self.tys,
                        &self.f,
                        b,
                    ) {
                        Some(p) => format!("the implementation of `{bound}` requires `{p}`"),
                        None => format!("the signature requires `{ty}: {bound}`"),
                    },
                    help.into(),
                    declaration,
                )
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
        self.report(d.noted(lacks));
    }

    /// Why `t` lacks `Send` (`types.class.send`), for a note.
    fn why_local(&mut self, t: Ty) -> Option<String> {
        let t = self.zonk(t);
        let (cx, f) = (self.cx, &self.f);
        let show = |s: &Types<'_>, t| crate::show_in(&cx.reader, s, &f.generics, t);
        crate::send::why(
            &cx.reader,
            cx.sigs,
            &mut self.tys,
            Some(f),
            &f.generics,
            t,
            show,
        )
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
        // `let P::Arm(w) @ h = e;` is a match whose arm is the rest; without
        // witnesses it only names proofs (`logic.prop.match.let`)
        if n.children().any(|c| {
            c.kind() == K::LetStmt
                && c.children()
                    .any(|p| is_pattern(p.kind()) && self.takes_witness(p))
        }) {
            let tail = n.children().filter(|c| !c.is_token()).last();
            self.proof_gives_value(tail.map_or(n.span(), |c| c.span()), t);
        }
        if self.reject_escaping_index(t, n.span().start, body, n.span()) {
            t = self.error_ty();
        }

        if self.keeps(n) {
            self.exprs.push((n.index(), t));
        }
        t
    }

    fn index_escapes(&self, ty: Ty, destination: u32, returning: bool) -> bool {
        if self.lending_blocks.is_empty() {
            return false;
        }
        // A result opaque mentions its arguments, a local opaque the
        // names in its initializer (gen.some.opaque). Follow both, even
        // inside the bounds or the payload of an Any (gen.any.keys).
        let mut pending = vec![ty];
        let mut seen = std::collections::HashSet::new();
        let mut escaped = false;
        while let Some(t) = pending.pop() {
            let t = self.shallow(t);
            if !seen.insert(t) {
                continue;
            }
            let kind = self.kind(t);
            match kind {
                Kind::ScopedIndex(key, _) | Kind::ScopeKey(key) => {
                    if self.lending_blocks.get(&key).is_some_and(|span| {
                        returning || destination <= span.start || destination >= span.end
                    }) {
                        escaped = true;
                        break;
                    }
                }
                Kind::Param(i) => pending.extend(self.local_witness(i)),
                Kind::ArgTerm(n) | Kind::FieldOf(n, ..) => {
                    let mut nodes = vec![self.cx.reader.node(self.file, n)];
                    while let Some(n) = nodes.pop() {
                        if let Some(Def::Local(local)) = self.cx.reader.def(self.file, n.index())
                            && let Some(&key) = self.named_scope_keys.get(&local.decl)
                        {
                            pending.push(key);
                        }
                        nodes.extend(n.children());
                    }
                }
                _ => {}
            }
            pending.extend(kind.parts(|l| self.tys.list(l)));
        }
        escaped
    }

    fn reject_escaping_index(
        &mut self,
        ty: Ty,
        destination: u32,
        returning: bool,
        at: Span,
    ) -> bool {
        if !self.index_escapes(ty, destination, returning) {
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
        // the first statement that cannot finish, and whether a
        // statement after it was reported (`ops.reachable`)
        let mut terminator: Option<Span> = None;
        let mut reported = false;
        let last_index = stmts.len().saturating_sub(1);
        for (i, s) in stmts.iter().enumerate() {
            if let Some(end) = terminator
                && !reported
                && runs(*s)
            {
                reported = true;
                self.unreachable_statement(*s, end);
            }
            if tail.is_some_and(|t| t.index() == s.index()) {
                break;
            }
            let t = self.statement(*s, i == last_index);
            if matches!(self.kind(t), Kind::Never) {
                diverges = true;
                terminator.get_or_insert(s.span());
            }
        }
        match tail.and_then(|s| s.children().find(|c| is_expr(c.kind()))) {
            Some(e) => {
                let e = if is_entries_after_value(e) && generated_arm_block(n) {
                    let Some(value) = self.arm_operand(e) else {
                        return self.error_ty();
                    };
                    value
                } else {
                    e
                };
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
                        // this error says what to do about its value
                        let ignored = last.children().find(|c| is_expr(c.kind()));
                        self.ignored
                            .retain(|(span, _)| Some(*span) != ignored.map(|e| e.span()));
                    }
                    self.report(d);
                }
                unit
            }
        }
    }

    /// `ops.reachable`: a statement after one that cannot finish.
    fn unreachable_statement(&mut self, s: Node<'r>, end: Span) {
        let d = Diagnostic::new(
            codes::UNREACHABLE_STATEMENT,
            "this statement is never reached",
            s.span(),
            "control never gets here",
        )
        .also(end, "this never finishes")
        .help("remove the statements after it");
        self.report(d);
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
                let found = self.check(e, None);
                let is_value = last && s.child(K::Semi).is_none();
                if !is_value && !self.logic && !self.f.logic {
                    self.ignored.push((e.span(), found));
                }
                found
            }
            // a declaration inside a block: not this stage's
            _ => self.unit(),
        }
    }

    /// A closure of the logic is a value of type `A -> B` or a proof, and
    /// neither has calls that could supply what a `needs` lists
    /// (`fn.closure.needs`).
    fn no_needs(&mut self, n: Node<'r>) {
        let Some(needs) = n.child(K::Needs) else {
            return;
        };
        self.report(
            Diagnostic::new(
                codes::MISMATCH,
                "a closure in logic has no `needs`",
                needs.span(),
                "no call supplies this",
            )
            .help("only a closure that runs may have `needs`; here, list what the proof uses as parameters"),
        );
    }

    /// `|x, h| ..` where a proof is expected: a proof of a `forall` or an
    /// implication (`logic.prop.forall`). Which proposition it proves is
    /// the logical checker's to find, from where the proof stands; a
    /// parameter not written with its type takes the one its uses give.
    fn proof_closure(&mut self, n: Node<'r>) -> Ty {
        self.no_needs(n);
        let outer = self.hypotheses.len();
        for p in n
            .child(K::Params)
            .into_iter()
            .flat_map(|ps| ps.children())
            .filter(|c| c.kind() == K::ClosureParam)
        {
            let ty = match p.children().find(|c| crate::items::is_type_node(c.kind())) {
                Some(t) => self.lower(t),
                None => {
                    let ty = self.fresh(VarKind::Any);
                    self.hypotheses.push(ty);
                    ty
                }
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
        self.hypotheses.truncate(outer);
        proof
    }

    /// `|x: A, ..| e` in logic: a function of the logic, typed
    /// `A -> .. -> B`. What is expected gives the types not written.
    fn logic_closure(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        self.no_needs(n);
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

    /// The head of a `using` block (`ops.using`, `ops.using.head`): each
    /// place it names, which must be a scope, and what entering it binds:
    /// the key to `<K>` and what is inside to the pattern.
    fn using_head(&mut self, statement: Node<'r>, head: Node<'r>) {
        // only the outer parentheses make a tuple of places
        let components = match head.kind() {
            K::TupleExpr if exprs(head).len() >= 2 => exprs(head),
            _ => vec![head],
        };
        let mut keys = Vec::with_capacity(components.len());
        let mut insides = Vec::with_capacity(components.len());
        let mut names = Vec::with_capacity(components.len());
        // the scopes that share a `Period` have one key, in the place of
        // the first (`ops.using.period.key`)
        let mut periods = Vec::new();
        for &c in &components {
            let id = if components.len() == 1 { statement } else { c }.index();
            let before = periods.len();
            let (key, inside, shares) = self.scope_component(id, c, &mut periods);
            insides.push(inside);
            if shares && periods.len() == before {
                continue;
            }
            // as an index, a key of a type that is not opaque is the
            // block's; `key` is then its type
            names.push(match self.kind(key) {
                Kind::ScopedIndex(..) => key,
                _ => self.mk(Kind::ScopeKey(id)),
            });
            keys.push(key);
        }
        let shared = keys.len() < components.len();
        let named = keys.len();
        let mut one = |parts: Vec<Ty>| match *parts {
            [part] => part,
            _ => {
                let parts = self.tys.mk_list(&parts);
                self.tys.mk(Kind::Tuple(parts))
            }
        };
        let (key, inside) = (one(keys), one(insides));
        if let Some(block) = statement.child(K::Block).map(|b| b.span()) {
            for &c in &components {
                let id = if components.len() == 1 { statement } else { c };
                self.lending_blocks.insert(id.index(), block);
            }
        }
        // `using<k>`, `using<(j, k)>`: the key's names (`ops.using.key`)
        if let Some(pattern) = statement
            .child(K::UsingKey)
            .and_then(|k| k.children().find(|c| is_pattern(c.kind())))
        {
            let written = match pattern.kind() {
                K::TuplePat => pattern.children().filter(|c| is_pattern(c.kind())).count(),
                _ => named,
            };
            if shared && written > named {
                self.report(
                    Diagnostic::new(
                        codes::MISMATCH,
                        "the places that this `using` lends share one lifetime",
                        pattern.span(),
                        "a name for each place",
                    )
                    .help("write one name for all of them, as in `using<k>`"),
                );
                let ty = self.unknown();
                self.pattern(pattern, ty, Mode::Val);
            } else {
                self.scope_key_names(pattern, &names);
                let ty = self.key_type(key);
                self.pattern(pattern, ty, Mode::Val);
            }
        }
        if let Some(pattern) = statement.children().find(|c| is_pattern(c.kind())) {
            self.pattern(pattern, inside, Mode::Val);
        }
    }

    /// One place of a `using` head: the scope's key type, what it binds
    /// inside, and whether it is entered for a key that `periods` lists: the
    /// `Period` types of the head, each with the node that names its key.
    /// The scope itself is named by the node `id`, the block's statement
    /// where it is the only one and otherwise the component.
    fn scope_component(
        &mut self,
        id: u32,
        c: Node<'r>,
        periods: &mut Vec<(Ty, u32)>,
    ) -> (Ty, Ty, bool) {
        // `&p` and `&mut p` enter the place `p` (`ops.using`)
        let written = (c.kind() == K::RefExpr).then(|| c.child(K::Mut).is_some());
        let c = match c.kind() {
            K::RefExpr => {
                let Some(place) = first_expr(c) else {
                    return (self.error_ty(), self.error_ty(), false);
                };
                place
            }
            _ => c,
        };
        let ty = self.check_place(c, None, written == Some(true));
        if written == Some(true) {
            self.require_mutable(c, "entered by `using &mut`");
        }
        self.absorb(ty);
        self.settle_numbers(ty);
        let ty = self.zonk(ty);
        // `&S` and `&mut S` name the place they refer to (`ops.using`)
        let shared =
            matches!(self.kind(ty), Kind::Adt(id, _) if Some(id) == self.cx.shared_reference);
        let receiver = match self.kind(ty) {
            Kind::Adt(id, l)
                if Some(id) == self.cx.shared_reference
                    || Some(id) == self.cx.mutable_reference =>
            {
                self.tys.list(l)[1]
            }
            _ => {
                if let Some(value) = self.temporary_root(c) {
                    self.report(Diagnostic::new(
                        codes::NOT_A_PLACE,
                        "the head of a `using` block must name a place",
                        value.span(),
                        "this expression does not name a place",
                    ));
                    return (self.error_ty(), self.error_ty(), false);
                }
                ty
            }
        };
        if matches!(self.kind(receiver), Kind::Unknown | Kind::Error) {
            return (self.unknown(), self.unknown(), false);
        }
        // `Scope` and `During` are entered by `&`, `ScopeMut` and `DuringMut`
        // by `&mut`; of a type that is both, a written `&mut` picks the
        // second (`ops.using.exclusive`)
        let modes = if written == Some(true) {
            [true, false]
        } else {
            [false, true]
        };
        let mut found = Ok(None);
        let kinds = modes
            .into_iter()
            .flat_map(|exclusive| [false, true].map(|during| ScopeKind { during, exclusive }));
        for kind in kinds {
            found = self.scope_entry(receiver, id, kind, periods);
            if !matches!(found, Ok(None)) {
                break;
            }
        }
        let mut entry = match found {
            Ok(Some(entry)) => entry,
            Ok(None) => {
                let shown = self.show(receiver);
                self.report(
                    Diagnostic::new(
                        codes::GENERIC_REQUIREMENT,
                        format!("`{shown}` is not a scope"),
                        c.span(),
                        "a `using` block enters a scope",
                    )
                    .help(
                        "implement `std::lifetime::Scope` for it, or `ScopeMut` if entering it needs the place exclusively",
                    ),
                );
                return (self.error_ty(), self.error_ty(), false);
            }
            Err(_) => return (self.unknown(), self.unknown(), false),
        };
        if entry.exclusive {
            if shared || written == Some(false) {
                self.report(
                    Diagnostic::new(
                        codes::NOT_MUTABLE,
                        "this scope is entered by `&mut`, and its place is held by `&`",
                        c.span(),
                        "entered by `using` here",
                    )
                    .help("name a place held by `&mut`"),
                );
            } else {
                self.require_mutable(c, "entered by `using`");
            }
        }
        // a key of an opaque logical type is the block's own index
        // (`ops.using.key`); another stays the projection it is
        entry.key = match self.kind(entry.key) {
            Kind::Adt(item, l)
                if self.tys.list(l).is_empty()
                    && crate::items::opaque_type(&self.cx.reader, item) =>
            {
                self.mk(Kind::ScopedIndex(entry.at, item))
            }
            _ => entry.key,
        };
        let bound = (entry.key, entry.inside, entry.during);
        self.scopes.push((id, entry));
        bound
    }

    /// The entry of `receiver` as a scope of `kind`, with what makes it one. A tuple of scopes entered
    /// during one `Period` is entered part by part (`ops.using.period.one`).
    fn scope_entry(
        &mut self,
        receiver: Ty,
        id: u32,
        kind: ScopeKind,
        periods: &mut Vec<(Ty, u32)>,
    ) -> Result<Option<ScopeEntry>, String> {
        let parts = match self.kind(receiver) {
            Kind::Tuple(l) if kind.during && self.tys.list(l).len() > 1 => {
                self.tys.list(l).to_vec()
            }
            _ => {
                let entry = crate::queries::scope_entry(
                    &self.cx.reader,
                    self.cx.sigs,
                    &mut self.tys,
                    &self.f,
                    receiver,
                    kind,
                    |key| match periods.iter().find(|(period, _)| *period == key) {
                        Some(&(_, first)) if kind.during => first,
                        _ => {
                            if kind.during {
                                periods.push((key, id));
                            }
                            id
                        }
                    },
                )?;
                return Ok(entry.map(|entry| ScopeEntry {
                    evidence: self.scope_evidence(kind.item(), receiver),
                    period: (kind.during)
                        .then(|| self.scope_evidence("period", entry.key))
                        .flatten(),
                    ..entry
                }));
            }
        };
        let known = periods.len();
        let mut entries = Vec::with_capacity(parts.len());
        for part in parts {
            let entry = self.scope_entry(part, id, kind, periods)?;
            let same = |entry: &ScopeEntry| {
                (entries.first()).is_none_or(|first: &ScopeEntry| first.key == entry.key)
            };
            match entry.filter(same) {
                Some(entry) => entries.push(entry),
                None => {
                    periods.truncate(known);
                    return Ok(None);
                }
            }
        }
        let insides: Vec<Ty> = entries.iter().map(|e| e.inside).collect();
        let nested: Option<Vec<CallImpl>> = entries.iter_mut().map(|e| e.evidence.take()).collect();
        let insides = self.tys.mk_list(&insides);
        let interface = (self.cx.reader.resolved().world).lang_item(kind.item());
        let evidence = interface
            .zip(nested)
            .map(|(interface, nested)| CallImpl::Builtin {
                goal: TraitApplication {
                    interface,
                    receiver,
                    arguments: Vec::new(),
                },
                nested,
            });
        Ok(entries.into_iter().next().map(|first| ScopeEntry {
            inside: self.tys.mk(Kind::Tuple(insides)),
            evidence,
            ..first
        }))
    }

    /// What makes `receiver` implement the language item `item`.
    fn scope_evidence(&mut self, item: &str, receiver: Ty) -> Option<CallImpl> {
        let goal = TraitApplication {
            interface: self.cx.reader.std().lang_item(item)?,
            receiver,
            arguments: Vec::new(),
        };
        self.nested_impls((self.f.file, &[]), &[], &[goal], 0)?
            .pop()
    }

    /// The type of a value that is the key `key`: of an opaque key, which
    /// stands for itself in types, the logical type it is of.
    fn key_type(&mut self, key: Ty) -> Ty {
        match self.kind(key) {
            Kind::ScopedIndex(_, item) => {
                let none = self.tys.mk_list(&[]);
                self.mk(Kind::Adt(item, none))
            }
            Kind::Tuple(l) => {
                let parts: Vec<Ty> = self.tys.list(l).to_vec();
                let parts: Vec<Ty> = parts.into_iter().map(|k| self.key_type(k)).collect();
                let l = self.tys.mk_list(&parts);
                self.mk(Kind::Tuple(l))
            }
            _ => key,
        }
    }

    /// The first name `<K>` gives the key, or the part of one, `key`.
    fn key_name(&self, key: Ty) -> Option<String> {
        let (&token, _) = (self.named_scope_keys.iter())
            .filter(|&(_, k)| *k == key)
            .min_by_key(|&(token, _)| *token)?;
        let node = self.cx.reader.node(self.file, token);
        Some(node.text(self.text).to_string())
    }

    /// The names `<K>` gives the keys, for the types written in the block.
    fn scope_key_names(&mut self, pattern: Node<'r>, keys: &[Ty]) {
        match (pattern.kind(), keys) {
            (K::IdentPat, &[key]) => {
                if let Some(token) = pattern.child(K::Ident) {
                    self.named_scope_keys.insert(token.index(), key);
                }
            }
            (K::ParenPat, _) => {
                for p in pattern.children().filter(|c| is_pattern(c.kind())) {
                    self.scope_key_names(p, keys);
                }
            }
            (K::TuplePat, _) => {
                let subs: Vec<_> = (pattern.children())
                    .filter(|c| is_pattern(c.kind()))
                    .collect();
                // of one scope, the parts of its key
                let parts: Vec<Ty> = match *keys {
                    [key] => (0..subs.len() as u32)
                        .map(|i| self.mk(Kind::KeyPart(key, i)))
                        .collect(),
                    _ => keys.to_vec(),
                };
                for (p, key) in subs.into_iter().zip(parts) {
                    self.scope_key_names(p, &[key]);
                }
            }
            _ => {}
        }
    }

    fn let_stmt(&mut self, s: Node<'r>) -> Ty {
        let pat = s.children().find(|c| is_pattern(c.kind()));
        let annot = s.children().find(|c| crate::items::is_type_node(c.kind()));
        let init = s
            .children()
            .skip_while(|c| c.kind() != K::Eq)
            .find(|c| is_expr(c.kind()));
        // Preserve contextual callback types through simple local moves.
        if let Some(id) = s.child(K::IdentPat).and_then(|p| p.child(K::Ident))
            && let Some(value) = init
        {
            let literal = match value.kind() {
                K::ClosureExpr => Some(value),
                K::PathExpr if annot.is_none() && !self.closure_initializers.is_empty() => {
                    last_segment(value).and_then(|name| {
                        let Def::Local(local) = self.cx.reader.def(self.file, name.index())? else {
                            return None;
                        };
                        self.closure_initializers.get(&local.decl).copied()
                    })
                }
                _ => None,
            };
            if let Some(c) = literal {
                self.closure_initializers.insert(id.index(), c);
            }
        }
        // a `Some` in the stated type hides the value (`gen.some.let`): the
        // initializer is checked with each binder a variable, and the
        // local has each binder's opaque type
        let mut hidden_as = None;
        let annotated = annot.map(|t| {
            let ty = if self.computing_code {
                let at = self.f.node;
                self.changeable_in_tuple(t);
                self.type_lowerer().signature_ty(t, at)
            } else if self.logic {
                self.lower(t)
            } else {
                self.lower_at(t, SomeAt::Value)
            };
            // the local's name tells two `let` opaque types apart
            let local = pat
                .filter(|p| p.kind() == K::IdentPat)
                .and_then(|p| p.child(K::Ident))
                .map(|n| n.text(self.text).to_string());
            let ty = match self.let_some(ty, t, local.as_deref()) {
                Some((checked, bound)) => {
                    hidden_as = Some(bound);
                    checked
                }
                None => ty,
            };
            (ty, t.span())
        });
        if let Some(t) = annot {
            self.propositions(t);
        }
        if let (Some(proof), Some(name)) = (
            s.proof_annotation(),
            pat.filter(|p| p.kind() == K::IdentPat)
                .and_then(|p| p.child(K::Ident)),
        ) {
            self.stated.insert(name.index(), proof.index());
        }
        // `let x = &p;` names a place
        let (ty, mode, diverges) = if let Some(init) = init
            && init.kind() == K::RefExpr
        {
            let mutable = init.child(K::Mut).is_some();
            let place = first_expr(init);
            let ty = match place {
                Some(p) => {
                    let t = self.check_place(p, None, mutable);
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
                    } else if mutable {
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
            // Unsuffixed text in an untyped computation local defaults
            // to Name. A written type still supplies the context, and
            // locals inside a quoted runtime body retain ordinary str.
            let exp = exp.or_else(|| {
                if !self.computing_code
                    || init?.kind() != K::Lit
                    || !init?
                        .child(K::Str)
                        .is_some_and(|s| text_literal(s.text(self.text)))
                {
                    return None;
                }
                let stage = std::iter::successors(s.parent(), |p| p.parent())
                    .find(|p| matches!(p.kind(), K::TemplateExpr | K::Splice));
                if stage.is_some_and(|n| n.kind() == K::TemplateExpr) {
                    return None;
                }
                let id = self.cx.reader.std().lang_item("macros.name")?;
                let empty = self.tys.mk_list(&[]);
                Some(Exp {
                    ty: self.mk(Kind::Adt(id, empty)),
                    why: None,
                })
            });
            if s.child(K::PermBinds).is_some() {
                self.named_value = init.map(Node::span);
            }
            let ty = match init {
                // The expected Snap supplies the constructor's field views.
                // Check the literal in logic, including its proof fields.
                Some(e)
                    if e.kind() == K::StructExpr
                        && exp.as_ref().is_some_and(|a| {
                            matches!(self.model_view(a.ty), Some((_, _, View::Snap)))
                        }) =>
                {
                    self.logical(|this| this.check(e, exp.as_ref()))
                }
                Some(e) => self.check(e, exp.as_ref()),
                None => exp
                    .as_ref()
                    .map(|e| e.ty)
                    .unwrap_or_else(|| self.fresh(VarKind::Any)),
            };
            // An annotation fixes the local's type, but cannot make a diverging
            // initializer finish. Preserve that control fact before coercion.
            let diverges = init.is_some() && matches!(self.kind(ty), Kind::Never);
            if let Some(form) = annot.filter(|a| a.kind() == K::ClosureType)
                && let Some(value) = init
            {
                self.closure_annotation(form, value, ty);
            }
            let ty = exp.as_ref().map_or(ty, |e| e.ty);
            // a pattern that takes apart a place reached through a local
            // held by `&` or `&mut` matches it in that mode, as `match`
            // does (`ops.pat.modes`); a plain name still takes the value
            let mode = match pat {
                Some(p) if p.kind() != K::IdentPat => self.held_mode(init, Mode::Val),
                _ => Mode::Val,
            };
            (ty, mode, diverges)
        };
        // A name bound to a text literal or a slice already names a
        // place. A transparent wrapper needs an explicit borrow.
        if mode == Mode::Val
            && let k @ Kind::Adt(..) = self.kind(ty)
            && crate::unsized_kind(self.cx.sigs, k)
        {
            let name = self.show(ty);
            self.report(crate::unsized_value(
                &name,
                annot.or(pat).unwrap_or(s).span(),
            ));
        }
        let ty = hidden_as.unwrap_or(ty);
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
            let of = std::mem::replace(&mut self.matched, init);
            self.pattern(p, ty, mode);
            self.matched = of;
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
            self.bind_given_outputs(list, init);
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

    /// What the outermost form of `e` is called, if it is no operation: a
    /// `let` with `#` has nothing to name there, whatever a call inside it
    /// gives (`fn.contract.explicit`, `values.place.fresh.known`).
    fn no_operation(e: Node<'r>) -> Option<&'static str> {
        Some(match e.kind() {
            K::FieldExpr => "a field read",
            K::PathExpr => "a name",
            K::Lit => "a literal",
            K::TupleExpr => "a tuple",
            K::ArrayExpr | K::RepeatExpr => "an array",
            K::StructExpr => "a struct value",
            _ => return None,
        })
    }

    fn bind_given_outputs(&mut self, list: Node<'r>, init: Node<'r>) {
        let call = outermost_call(init);
        if matches!(
            call.kind(),
            K::Block | K::IfExpr | K::MatchExpr | K::UsingExpr
        ) {
            return self.bind_passed_on(list, call);
        }
        if let Some(gives) = self.given_by_pointer(call) {
            let name = first_expr(call).map_or("", |f| f.text(self.text));
            return self.bind_pointer_outputs(list, name, &gives);
        }
        let Some((target, types)) = self
            .calls
            .iter()
            .rev()
            .find(|call_info| call_info.0 == call.index())
            .map(|(_, target, types)| (*target, types.clone()))
        else {
            if let Some(form) = Self::no_operation(call) {
                let names = match list.child(K::NamedPerms) {
                    Some(named) => named
                        .children()
                        .filter(|n| n.kind() == K::PermEntry)
                        .count(),
                    None => list
                        .children()
                        .filter(|n| matches!(n.kind(), K::Ident | K::Underscore))
                        .count(),
                };
                self.extra_output_names(list, form, names, 0);
            }
            return;
        };
        let sigs = self.cx.sigs;
        let function = &sigs.fns[target.0 as usize];
        let declaration = self.cx.reader.node(function.file, function.node);
        let text = self.cx.reader.text(function.file);
        let labels = crate::items::contract_entries(declaration, K::Gives)
            .map(|entry| entry.child(K::Ident).map(|name| name.text(text)))
            .collect::<Vec<_>>();
        let bindings = if let Some(named) = list.child(K::NamedPerms) {
            let Some(slots) =
                self.entry_labels(named, &labels, "function", "gives", codes::NO_ENTRY)
            else {
                return;
            };
            slots
                .into_iter()
                .map(|entry| {
                    entry?
                        .children()
                        .filter(|node| node.kind() == K::Ident)
                        .nth(1)
                })
                .collect::<Vec<_>>()
        } else {
            let names = list
                .children()
                .filter(|node| matches!(node.kind(), K::Ident | K::Underscore))
                .map(|node| (node.kind() == K::Ident).then_some(node))
                .collect::<Vec<_>>();
            if names.len() > labels.len() {
                let owner = match call.kind() {
                    K::TryExpr => "`?`".to_owned(),
                    _ => format!("`{}`", function.name),
                };
                self.extra_output_names(list, &owner, names.len(), labels.len());
            }
            names
        };
        // Keep declaration positions, including skipped proofs. A value
        // return has only immediate postconditions. Accessors may also
        // have release-time obligations, which cannot be named here.
        let locals = crate::items::contract_entries(declaration, K::Gives)
            .enumerate()
            .filter_map(|(position, entry)| {
                let name = bindings.get(position).copied().flatten()?;
                let ty = if entry.child(K::ProofType).is_some() && function.ret_mode == Mode::Val {
                    None
                } else {
                    let (_, output) = function
                        .permission_outputs()
                        .find(|(_, e)| e.position == position)?;
                    Some(self.tys.subst(output.ty, &types))
                };
                Some((position, name, ty))
            })
            .collect::<Vec<_>>();
        // a result the entry's type names is what the binding calls it
        // (`fn.result.logical`)
        let names = self.bound_results(list, crate::items::result_names(declaration).len());
        for (position, name, ty) in locals {
            let ty = ty.map(|ty| self.tys.open_tuple(&[ty], &names)[0]);
            self.call_output_names
                .entry(call.index())
                .or_default()
                .push((position, name.index()));
            let Some(ty) = ty else {
                let proof = self.mk(Kind::Proof);
                self.bind(name, proof, false, Mode::Val);
                continue;
            };
            self.bind(name, ty, false, Mode::Val);
            if let Some(local) = self.locals.get_mut(&name.index()) {
                local.origin = Origin::ContractPermission;
            }
        }
    }

    /// Note each `v # (..)` that returns from the function where `e` does.
    fn push_return_tails(&mut self, e: Node<'r>) {
        each_last(e, &mut |v| {
            if is_entries_after_value(v) {
                self.return_tails.push(v.index());
            }
        });
    }

    /// `let y # (a, b) = form;` where `form` is a block or has branches: the
    /// names stand for the entries it hands on, in the order in which the
    /// first path that reaches its end gives them (`fn.contract.tail`).
    fn bind_passed_on(&mut self, list: Node<'r>, form: Node<'r>) {
        let owner = match form.kind() {
            K::Block => "this block",
            K::IfExpr => "this `if`",
            K::MatchExpr => "this `match`",
            _ => "this `using`",
        };
        let mut stays = None;
        let entries = self.passed_on(form, &mut stays);
        let labels: Vec<_> = entries.iter().map(|e| e.label).collect();
        let names: Vec<Option<Node<'r>>> = match list.child(K::NamedPerms) {
            Some(named) => {
                let Some(slots) =
                    self.entry_labels(named, &labels, owner, "gives", codes::NO_ENTRY)
                else {
                    return;
                };
                slots
                    .into_iter()
                    .map(|entry| {
                        let names = entry?.children().filter(|n| n.kind() == K::Ident);
                        names.into_iter().nth(1)
                    })
                    .collect()
            }
            None => list
                .children()
                .filter(|n| matches!(n.kind(), K::Ident | K::Underscore))
                .map(|n| (n.kind() == K::Ident).then_some(n))
                .collect(),
        };
        if names.len() > entries.len() {
            if let Some(why) = stays {
                self.report(why.diagnostic(list));
            } else {
                self.extra_output_names(list, owner, names.len(), entries.len());
            }
            return;
        }
        for (entry, name) in entries.into_iter().zip(names) {
            let Some(name) = name else { continue };
            let Some(ty) = entry.ty else {
                let proof = self.mk(Kind::Proof);
                self.bind(name, proof, false, Mode::Val);
                // with one way through the form, the call itself names it
                if !entry.merged {
                    let names = self.call_output_names.entry(entry.call).or_default();
                    names.push((entry.position, name.index()));
                    continue;
                }
                self.passed_names.push(PassedName {
                    form: form.index(),
                    call: entry.call,
                    position: entry.position,
                    token: name.index(),
                });
                continue;
            };
            self.bind(name, ty, false, Mode::Val);
            if let Some(local) = self.locals.get_mut(&name.index()) {
                local.origin = Origin::ContractPermission;
            }
            self.passed_names.push(PassedName {
                form: form.index(),
                call: entry.call,
                position: entry.position,
                token: name.index(),
            });
        }
    }

    /// The entries that `e` leaves in scope where it stands: what a call
    /// gives, and what the last expression of a block or of each branch
    /// does. Proofs and other entries leave the branches apart, each list
    /// where every branch that reaches its end gives the same one
    /// (`fn.contract.tail.branches`); `stays` tells
    /// why one did not leave.
    fn passed_on(&mut self, e: Node<'r>, stays: &mut Option<Stays<'r>>) -> Vec<Passed<'r>> {
        let e = outermost_call(e);
        let branches: Vec<Node<'r>> = match e.kind() {
            K::Block => {
                let last = e.children().filter(|c| !c.is_token()).last();
                let tail = match last {
                    Some(s) if s.kind() == K::ExprStmt => {
                        let semi = s.children().any(|c| c.kind() == K::Semi);
                        first_expr(s).filter(|_| !semi)
                    }
                    s => s.filter(|s| is_expr(s.kind())),
                };
                let Some(tail) = tail else {
                    return Vec::new();
                };
                return self.leaving(e, tail, stays);
            }
            K::UsingExpr => {
                return match exprs(e).get(1) {
                    Some(&body) => self.leaving(e, body, stays),
                    None => Vec::new(),
                };
            }
            K::IfExpr => match e.children().filter(|c| !c.is_token()).collect::<Vec<_>>()[..] {
                [_, then, els] => vec![then, els],
                _ => return Vec::new(),
            },
            K::MatchExpr => e
                .children()
                .filter(|c| c.kind() == K::MatchArm)
                .filter_map(|arm| arm.children().filter(|c| is_expr(c.kind())).last())
                .collect(),
            _ => return self.given_by_call(e, stays),
        };
        let mut lists = Vec::with_capacity(branches.len());
        for b in branches {
            let at = b.index();
            let ends = !self
                .exprs
                .iter()
                .rev()
                .find(|(n, _)| *n == at)
                .is_some_and(|&(_, t)| matches!(self.kind(t), Kind::Never));
            if ends {
                lists.push(self.passed_on(b, stays));
            }
        }
        let mut lists = lists.into_iter();
        let Some(mut first) = lists.next() else {
            return Vec::new();
        };
        for p in &mut first {
            p.merged = true;
        }
        for other in lists {
            for proofs in [true, false] {
                let of = |list: &[Passed<'r>]| -> Vec<Passed<'r>> {
                    let part = list.iter().filter(|p| p.ty.is_none() == proofs);
                    part.copied().collect()
                };
                let (ours, theirs) = (of(&first), of(&other));
                let same = ours.len() == theirs.len()
                    && ours.iter().zip(&theirs).all(|(a, b)| match (a.ty, b.ty) {
                        (Some(s), Some(t)) => self.resolved_type(s) == self.resolved_type(t),
                        // elaboration compares what they prove
                        _ => true,
                    });
                if !same {
                    *stays = Some(Stays::Differ);
                    first.retain(|p| p.ty.is_none() != proofs);
                }
            }
        }
        first
    }

    /// What `last`, the last expression of the block or `using` at `form`,
    /// leaves outside it: not a proof about a local that ends there.
    fn leaving(
        &mut self,
        form: Node<'r>,
        last: Node<'r>,
        stays: &mut Option<Stays<'r>>,
    ) -> Vec<Passed<'r>> {
        let mut list = self.passed_on(last, stays);
        list.retain(|p| {
            let ended = (p.ty.is_none())
                .then(|| self.mentions_local_of(form, p))
                .flatten();
            if let Some(name) = ended {
                *stays = Some(Stays::Mentions(name));
            }
            ended.is_none()
        });
        list
    }

    /// The local declared inside `form` that the proof `p` is about: the
    /// argument of its call for a parameter that the proof mentions.
    fn mentions_local_of(&self, form: Node<'r>, p: &Passed<'r>) -> Option<&'r str> {
        let call = self.cx.reader.node(self.file, p.call);
        let (_, target, _) = self.calls.iter().rev().find(|c| c.0 == p.call)?;
        let function = &self.cx.sigs.fns[target.0 as usize];
        let entry = self.cx.reader.node(FileId(p.entry.0), p.entry.1);
        let mut arguments: Vec<Node<'r>> = Vec::new();
        if call.kind() == K::MethodCall {
            arguments.extend(first_expr(call));
        }
        if let Some(list) = call.child(K::Args) {
            arguments.extend(exprs(list));
        }
        let mut about: Vec<u32> = Vec::new();
        let mut inside = vec![entry];
        while let Some(n) = inside.pop() {
            if let Some(Def::Local(l)) = self.cx.reader.def(function.file, n.index()) {
                about.push(l.decl);
            }
            inside.extend(n.children());
        }
        let text = self.cx.reader.text(self.file);
        (function.params.iter().zip(arguments))
            .filter(|(param, _)| about.contains(&param.decl))
            .find_map(|(_, mut argument)| {
                while matches!(argument.kind(), K::RefExpr | K::ParenExpr | K::FieldExpr)
                    || self.same_place(argument)
                {
                    argument = first_expr(argument)?;
                }
                let name = last_segment(argument)?;
                let Some(Def::Local(l)) = self.cx.reader.def(self.file, name.index()) else {
                    return None;
                };
                let declared = self.cx.reader.node(self.file, l.decl).span();
                let form = form.span();
                (form.start <= declared.start && declared.end <= form.end).then(|| name.text(text))
            })
    }

    /// The entries the call `e` gives when it returns.
    fn given_by_call(&mut self, e: Node<'r>, stays: &mut Option<Stays<'r>>) -> Vec<Passed<'r>> {
        if let Some(gives) = self.given_by_pointer(e) {
            let passed = |(position, ty): (usize, Ty)| {
                let ty = Some(ty).filter(|&t| self.tys.kind(t) != Kind::Proof);
                Passed {
                    call: e.index(),
                    position,
                    entry: (self.file.0, e.index()),
                    label: None,
                    merged: false,
                    ty,
                }
            };
            return gives.into_iter().enumerate().map(passed).collect();
        }
        let found = self.calls.iter().rev().find(|c| c.0 == e.index());
        let Some((target, types)) = found.map(|(_, f, types)| (*f, types.clone())) else {
            return Vec::new();
        };
        let sigs = self.cx.sigs;
        let function = &sigs.fns[target.0 as usize];
        let declaration = self.cx.reader.node(function.file, function.node);
        let text = self.cx.reader.text(function.file);
        let entries: Vec<_> = crate::items::contract_entries(declaration, K::Gives)
            .enumerate()
            .collect();
        let mut out = Vec::new();
        for (position, entry) in entries {
            // an accessor's entries come with the place, whose access ends
            // inside the form
            if function.ret_mode != Mode::Val {
                *stays = Some(Stays::Place);
                break;
            }
            let ty = if entry.child(K::ProofType).is_some() {
                None
            } else {
                let mut outputs = function.permission_outputs();
                let Some((_, output)) = outputs.find(|(_, o)| o.position == position) else {
                    continue;
                };
                if output.mode != Mode::Val {
                    *stays = Some(Stays::Place);
                    continue;
                }
                Some(self.tys.subst(output.ty, &types))
            };
            out.push(Passed {
                call: e.index(),
                position,
                entry: (function.file.0, entry.index()),
                label: entry.child(K::Ident).map(|name| name.text(text)),
                merged: false,
                ty,
            });
        }
        out
    }

    /// The `count` named results of the call that the binding around `list`
    /// takes as logical type arguments: the names the pattern that takes the result binds them
    /// to, and each other one left to inference.
    fn bound_results(&mut self, list: Node<'r>, count: usize) -> Vec<Ty> {
        let pattern = list
            .parent()
            .and_then(|binding| binding.children().find(|c| is_pattern(c.kind())));
        let parts: Vec<Node<'r>> = match pattern {
            Some(p) if p.kind() == K::TuplePat && count > 1 => {
                p.children().filter(|c| is_pattern(c.kind())).collect()
            }
            Some(p) => vec![p],
            None => Vec::new(),
        };
        (0..count)
            .map(|i| match parts.get(i) {
                Some(p) if parts.len() == count => self.named_part(*p),
                _ => self.fresh(VarKind::Any),
            })
            .collect()
    }

    /// `let y # (a, b) = f(x);` with more names than `f`, the `owner`, gives
    /// entries: a `let` names only what the outermost operation on its right
    /// gives (`fn.contract.explicit`), one proof for a `?` (`ops.try.fact`).
    fn extra_output_names(&mut self, list: Node<'r>, owner: &str, names: usize, given: usize) {
        let given = match given {
            0 => "no proof or permission".to_owned(),
            1 => "1 entry".to_owned(),
            n => format!("{n} entries"),
        };
        self.report(
            Diagnostic::new(
                codes::WRONG_COUNT,
                format!("{owner} gives {given}, and this `let` names {names}"),
                list.span(),
                format!("{owner} gives {given}"),
            )
            .help("a `let` names what the last operation on its right gives; bind an inner call's result in a `let` of its own to name what that call gives"),
        );
    }

    fn lower(&mut self, t: Node<'r>) -> Ty {
        self.lower_at(t, SomeAt::No)
    }

    fn lower_at(&mut self, t: Node<'r>, position: SomeAt) -> Ty {
        self.changeable_in_tuple(t);
        let mut lower = self.type_lowerer();
        lower.some = position;
        let ty = lower.ty(t);
        self.applies(ty, t.span());
        ty
    }

    /// A tuple type written in a body whose components name one another
    /// may name only values that stay as they are: not a `mut` local nor
    /// a place held by `&mut` (`types.tuple.dependent`, P0268).
    fn changeable_in_tuple(&mut self, t: Node<'r>) {
        fn names<'r>(n: Node<'r>, out: &mut Vec<Node<'r>>) {
            for c in n.children() {
                if c.kind() == K::Ident {
                    out.push(c);
                } else if !c.is_token() {
                    names(c, out);
                }
            }
        }
        fn tuples<'r>(n: Node<'r>, out: &mut Vec<Node<'r>>) {
            if n.kind() == K::TupleType && n.child(K::Param).is_some() {
                out.push(n);
                return;
            }
            for c in n.children().filter(|c| !c.is_token()) {
                tuples(c, out);
            }
        }
        let mut found = Vec::new();
        tuples(t, &mut found);
        for tuple in found {
            let mut idents = Vec::new();
            names(tuple, &mut idents);
            let changeable = idents.into_iter().find_map(|name| {
                let Some(Def::Local(l)) = self.cx.reader.def(self.file, name.index()) else {
                    return None;
                };
                let local = self.locals.get(&l.decl)?;
                (local.mutable || local.mode == Mode::Mut).then(|| (name, local.clone()))
            });
            let Some((name, local)) = changeable else {
                continue;
            };
            let how = if local.mode == Mode::Mut {
                "is held by `&mut` here"
            } else {
                "is declared `mut` here"
            };
            let shown = &local.name;
            self.report(
                Diagnostic::new(
                    codes::TUPLE_NAMES_CHANGEABLE,
                    format!("this tuple type names `{shown}`, which may change"),
                    name.span(),
                    format!("`{shown}` may change"),
                )
                .also(local.span, format!("`{shown}` {how}"))
                .help(format!(
                    "bind its value to a local that is not `mut` first, \
                     `let value = {shown};`, and name that local"
                )),
            );
        }
    }

    fn type_lowerer(&mut self) -> Lower<'_, 'r, Types<'r>> {
        let self_ty = self.f.self_ty;
        Lower {
            heads: &self.cx.sigs.short_heads,
            reader: &self.cx.reader,
            target: self.cx.sigs.target,
            interner: &mut self.tys,
            file: self.file,
            generics: &self.f.generics,
            scoped_indices: Some(&self.named_scope_keys),
            value_params: Vec::new(),
            body_locals: true,
            field_params: Vec::new(),
            components: Vec::new(),
            own_indices: Vec::new(),
            keep_own_indices: false,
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
            some: SomeAt::No,
        }
    }

    // ---- places ----------------------------------------------------------

    /// The local a place expression is rooted in.
    fn root(&self, e: Node<'r>) -> Option<(u32, &Local)> {
        let base = self.place_base(e);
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

    /// The fields a place selects from its root, outermost last; an index or
    /// a step selects an unknown part, so the path stops before it.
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
                    if self.steps.contains_key(&e.index()) {
                        path.clear();
                    }
                }
                K::DerefExpr if self.same_place(e) => {}
                K::IndexExpr | K::DerefExpr => path.clear(),
                K::MethodCall if self.is_element(e) => path.clear(),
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

    fn is_element(&self, n: Node<'r>) -> bool {
        matches!(self.builtins.get(&n.index()), Some((BuiltinOp::Element, _)))
    }

    fn place_base(&self, mut base: Node<'r>) -> Node<'r> {
        while self.leads_through(base)
            && let Some(inner) = first_expr(base)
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

    /// The value a checked expression is reached through, if it is one no
    /// place holds: `f(x)` in `f(x).lend()`, or the expression itself.
    fn temporary_root(&self, e: Node<'r>) -> Option<Node<'r>> {
        match e.kind() {
            K::ParenExpr
            | K::WithPerms
            | K::ByExpr
            | K::FieldExpr
            | K::IndexExpr
            | K::DerefExpr => self.temporary_root(first_expr(e)?),
            _ if !self.is_place(e) => Some(e),
            K::MethodCall => self.temporary_root(first_expr(e)?),
            _ => None,
        }
    }

    /// Whether an expression is a place (`values.place`). A call is one if
    /// what it calls may be an accessor: one that returns by `&` or `&mut`,
    /// or one this stage knows nothing of. What a method call selects is
    /// known once the expression is checked.
    fn is_place(&self, e: Node<'r>) -> bool {
        // a step yields a place, also from a value (`ops.deref`)
        if e.kind() != K::MethodCall && self.steps.contains_key(&e.index()) {
            return true;
        }
        match e.kind() {
            K::Lit => e.child(K::Str).is_some_and(|token| {
                let text = token.text(self.text);
                text_literal(text)
            }),
            K::PathExpr => true,
            K::Splice => self.text_splice(e) || self.variable_splice(e),
            // a part of a value is a value (`values.place.fresh`)
            K::FieldExpr | K::IndexExpr | K::DerefExpr => {
                first_expr(e).is_some_and(|i| self.is_place(i))
            }
            // `e # (p)` is `e`, given what it needs
            K::ParenExpr | K::WithPerms => first_expr(e).is_some_and(|i| self.is_place(i)),
            // `(xs[i] by h)` is the place `xs[i]` (`ops.by.place`); after
            // another place, `by` is reported as owing nothing
            K::ByExpr => first_expr(e).is_some_and(|i| self.is_place(i)),
            K::CallExpr => {
                self.called(e).is_none_or(|f| f.ret_mode != Mode::Val)
                    && self.selected_mode(e) != Some(Mode::Val)
            }
            K::MethodCall => self.selected_mode(e) != Some(Mode::Val),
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

    /// The name `n` of the static `id`, of type `ty`, if it is a shared
    /// static (`static.shared`): a call that lends it and needs `&Globals`.
    /// A proposition has no value of it to name.
    fn shared_static(&mut self, n: Node<'r>, id: ItemId, ty: Ty) {
        let (cx, scope) = (self.cx, &self.f);
        if !crate::statics::is_shared(&cx.reader, cx.sigs, scope, id) {
            return;
        }
        if self.logic {
            let name = cx.reader.item(id).name.clone();
            self.report(
                Diagnostic::new(
                    codes::RUNTIME_CALL_IN_LOGIC,
                    format!("a proposition cannot name the shared static `{name}`"),
                    n.span(),
                    "what lies in its cells may change between two uses of the name",
                )
                .help(format!(
                    "lend it once with `let shared = &{name};`, and name `shared`"
                )),
            );
        } else if let Some(lends) = crate::statics::lends(&cx.reader, cx.sigs) {
            self.calls.push((n.index(), lends, vec![ty]));
        }
    }

    /// Where a shared static starts with a literal of another type,
    /// `static N: Atomic<u64> = 0;`, says how to make the value
    /// (`static.shared`).
    fn advise_new(&mut self, ty: Ty, init: Node<'r>) {
        let Kind::Adt(id, _) = self.tys.kind(ty) else {
            return;
        };
        let wrong = |d: &Diagnostic| d.code == codes::MISMATCH && d.primary.span == init.span();
        if init.kind() != K::Lit || !self.diags.iter().any(|(_, d)| wrong(d)) {
            return;
        }
        let sigs = self.cx.sigs;
        let new = sigs.impls_of.get(&id).into_iter().flatten().any(|i| {
            let imp = &sigs.impls[i.0 as usize];
            imp.interface.is_none()
                && imp.methods.iter().any(|m| {
                    let f = &sigs.fns[m.0 as usize];
                    f.name == "new" && f.receiver.is_none() && f.params.len() == 1
                })
        });
        if new {
            let help = format!(
                "write `{}::new({})`",
                sigs.adts[&id].name,
                init.text(self.text)
            );
            for (_, d) in self.diags.iter_mut().filter(|(_, d)| wrong(d)) {
                *d = d.clone().help(help.clone());
            }
        }
    }

    /// `static.shared.class`: what a shared static of type `ty` holds may go
    /// to every thread, and nobody gets a root permission out of it.
    fn shared_class(&mut self, ty: Ty, name: Span) {
        let shown = self.show(ty);
        let generics = self.f.generics.clone();
        if crate::send::may_lack(self.cx.sigs, &mut self.tys, &generics, ty) {
            let d = Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!("the type of a shared static must have `Send`, and `{shown}` lacks it"),
                name,
                "every thread can use this static",
            );
            let d = match self.why_local(ty) {
                Some(why) => d.note(why),
                None => d,
            };
            self.report(d);
            return;
        }
        let root = crate::statics::reached_root(&self.cx.reader, self.cx.sigs, &self.f, ty);
        if let Some(root) = root {
            let root = &self.cx.sigs.adts[&root].name;
            let d = Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!("a shared static may not lead to the permission `{root}`"),
                name,
                format!("a value of type `{shown}` can hold one"),
            )
            .note(format!(
                "a function that lists only `&Globals` could take `{root}` from it"
            ));
            self.report(d);
        }
    }

    /// `static.read`: a `static` is never written, so no place in one is
    /// assigned or borrowed by `&mut`. Neither is the handle that a
    /// `static mut` names (`static.mut.handle`).
    fn written_static(&mut self, base: Node<'r>, doing: &str) -> bool {
        if base.kind() != K::PathExpr {
            return false;
        }
        let names = segments(base);
        let Some(last) = names.last() else {
            return false;
        };
        let Some(Def::Item(id)) = self.cx.reader.def(self.file, last.index()) else {
            return false;
        };
        let item = self.cx.reader.item(id);
        if item.kind != ItemKind::Static {
            return false;
        }
        let decl = self.cx.reader.node(item.file, item.node);
        let name = last.text(self.text);
        let (kind, why, help) = if decl.child(K::Mut).is_some() {
            (
                "a static mut",
                "only the cell that `acquire` returns can change its value",
                format!(
                    "take the cell with `{name}.acquire()`, and change the value through `get_mut`"
                ),
            )
        } else if crate::statics::is_shared(&self.cx.reader, self.cx.sigs, &self.f, id) {
            (
                "a shared static",
                "every thread may be using it",
                "borrow it by `&`; only what lies in its cells can change, through their own methods"
                    .to_string(),
            )
        } else {
            (
                "a static",
                "a static is never written",
                "borrow it by `&`, or declare it `static mut` and write it through the cell that `acquire` returns".to_string(),
            )
        };
        self.report(
            Diagnostic::new(
                codes::STATIC_WRITTEN,
                format!("`{name}` is {kind}, so it cannot be {doing}"),
                base.span(),
                why,
            )
            .help(help),
        );
        true
    }

    /// Check the entire path so an exclusive loan or a write through
    /// a nested projection cannot change a protected field.
    fn written_projection(&mut self, place: Node<'r>, doing: &str) -> bool {
        if self.protected_fields.is_empty() {
            return false;
        }
        let mut e = place;
        loop {
            let selected = self.protected_fields.iter().find(|(n, _)| *n == e.index());
            if let Some((_, field)) = selected.copied() {
                match field {
                    ProtectedField::Reference(id) => {
                        let adt = &self.cx.sigs.adts[&id];
                        if adt.foreign_object {
                            let field = e.child(K::Ident).map_or("", |f| f.text(self.text));
                            self.report(
                                crate::objects::only_foreign(
                                    format!("only foreign code changes `{field}`"),
                                    place.span(),
                                    "a logical field",
                                    &adt.name,
                                )
                                .help("call a foreign function that changes the object"),
                            );
                            return true;
                        }
                        return self.require_projection(id, place.span(), Some(doing));
                    }
                    ProtectedField::Metadata(description) => {
                        self.report(Diagnostic::new(
                            codes::NOT_MUTABLE,
                            format!("{description} cannot be {doing}"),
                            e.span(),
                            "this projection is read-only",
                        ));
                        return true;
                    }
                }
            }
            match first_expr(e) {
                Some(inner) => e = inner,
                None => return false,
            }
        }
    }

    fn is_reference(&self, id: ItemId) -> bool {
        let reader = self.cx.reader;
        reader.is_lang(id, "ref") || reader.is_lang(id, "ref_mut")
    }

    /// `mod.std.trusted.checked`: what makes a reference valid is its lifetime, and
    /// only the lifetime rules vouch for that. So outside the lending rules,
    /// which have no body, trusted projections with checked bodies build
    /// a `Ref` or a `RefMut`, and no other function that runs builds or
    /// changes one. Privacy keeps the fields inside `std::lifetime`; this
    /// holds within it and its descendants. Reports and returns true when
    /// `id` is a reference here.
    fn require_projection(&mut self, id: ItemId, at: Span, changed: Option<&str>) -> bool {
        let reader = self.cx.reader;
        if self.cx.sigs.adts[&id].foreign_object {
            return false;
        }
        if !self.is_reference(id) {
            return false;
        }
        // where the fields are not visible, that is the error to report
        let adt = &self.cx.sigs.adts[&id];
        if !adt.fields.iter().all(|f| self.visible(f.vis, adt.file)) {
            return false;
        }
        let decl = reader.node(self.sig.file, self.sig.node);
        let world = reader.std();
        if decl.child(K::TrustedNote).is_some()
            && world.in_std(world.file(self.sig.file).module)
            && let Some(item) = proverb_resolve::lang_attr(decl, reader.text(self.sig.file))
            && proverb_typed::PROJECTIONS.contains(&item.as_str())
        {
            // Inherent methods are not module items. Only the method
            // returning the same kind of reference can extend its loan.
            let allowed = match item.as_str() {
                "lifetime.view_shared" | "lifetime.cut_shared" => {
                    self.sig.receiver.is_some() && reader.is_lang(id, "ref")
                }
                "lifetime.view_exclusive" | "lifetime.cut_exclusive" => {
                    self.sig.receiver.is_some() && reader.is_lang(id, "ref_mut")
                }
                _ => world.lang_item(&item).is_some_and(|f| {
                    let f = world.item(f);
                    (f.file, f.node) == (self.sig.file, self.sig.node)
                }),
            };
            if allowed {
                return false;
            }
        }
        let name = self.cx.sigs.adts[&id].name.clone();
        self.report(
            Diagnostic::new(
                proverb_resolve::codes::TRUSTED_DECLARATION,
                match changed {
                    Some(doing) => format!("a field of a `{name}` cannot be {doing}"),
                    None => format!("this function cannot build a `{name}`"),
                },
                at,
                "nothing here shows how long this reference is valid",
            )
            .note("only the trusted projections `project_ref`, `project_mut`, `split_mut` and checked views make a reference from its fields")
            .help("select the part with a `Part`, `PartMut` or `Split`, and call one of them"),
        );
        true
    }

    /// `foreign.object.foreign`: a value stands here, so its size is known.
    /// Reports and returns false for a foreign object.
    fn require_size(&mut self, t: Ty, at: Span) -> bool {
        if !self.cx.foreign.objects() || self.logic {
            return true;
        }
        let t = self.resolved_type(t);
        let Some(id) = crate::objects::held(self.cx.sigs, &self.tys, t, false) else {
            return true;
        };
        let name = &self.cx.sigs.adts[&id].name;
        self.report(crate::objects::unsized_value(name, at));
        false
    }

    /// [`Self::require_size`] of `t`, the type argument for the parameter
    /// `param` of `callee`: that of a `Foreign` may be a foreign object.
    fn require_size_at(&mut self, callee: &FnSig, param: u32, t: Ty, at: Span) -> bool {
        let own = callee
            .self_ty
            .is_some_and(|s| crate::objects::may_stand_for(self.cx.sigs, s, param));
        own || self.require_size(t, at)
    }

    /// `values.local`: a place that is assigned or borrowed by `&mut` is
    /// rooted in a local declared `mut`, or in a parameter or alias held
    /// by `&mut`.
    fn require_mutable(&mut self, e: Node<'r>, doing: &str) {
        self.require_mutable_through(None, e, doing);
    }

    /// `own`: the call of a method that takes `&mut self` and leaves out a
    /// step before its receiver `e` (`ops.deref.dot`).
    fn require_mutable_through(&mut self, own: Option<Node<'r>>, e: Node<'r>, doing: &str) {
        let mut place = e;
        while (matches!(place.kind(), K::ParenExpr | K::WithPerms | K::ByExpr)
            || self.same_place(place))
            && let Some(inner) = first_expr(place)
        {
            place = inner;
        }
        if (place.kind() == K::Lit && place.child(K::Str).is_some() && self.is_place(place))
            || self.text_splice(place)
        {
            self.report(Diagnostic::new(
                codes::NOT_MUTABLE,
                "cannot mutably borrow an immutable text literal",
                place.span(),
                "this literal can only be borrowed by &",
            ));
            return;
        }
        let base = self.place_base(place);
        if self.written_static(base, doing) || self.written_projection(place, doing) {
            return;
        }
        let steps: Vec<_> = own.into_iter().chain(self.steps_to(place)).collect();
        if !self.change_steps(&steps, base, doing) {
            return;
        }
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
            (Mode::Shr, Origin::Param | Origin::Need | Origin::ContractPermission) => d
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
        if self.f.const_fn && !self.logic {
            self.const_expression(n);
        }
        let result = self.result;
        // Return evidence wraps the result. Check the enclosed places
        // individually, including each component of a tuple.
        let giving = result && n.kind() == K::WithPerms && self.return_tails.contains(&n.index());
        let outer_place = self.mutable_place;
        if result && self.f.ret_mode == Mode::Mut && matches!(n.kind(), K::IndexExpr | K::DerefExpr)
        {
            self.mutable_place = Some(n.index());
        }
        let t = match exp.and_then(|exp| self.handle(n, exp)) {
            Some(handle) => handle,
            None => self.check_inner(n, exp),
        };
        self.mutable_place = outer_place;
        let t = self.resolved_type(t);
        let mut t = self.value_in_logic(t);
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
            && !giving
            && self.f.ret_mode != Mode::Val
            && matches!(
                n.kind(),
                K::PathExpr
                    | K::CallExpr
                    | K::MethodCall
                    | K::FieldExpr
                    | K::IndexExpr
                    | K::WithPerms
                    | K::Splice
                    | K::Lit
                    | K::StructExpr
                    | K::ArrayExpr
                    | K::RepeatExpr
                    | K::BinExpr
                    | K::ChainExpr
                    | K::PrefixExpr
                    | K::CastExpr
                    | K::DerefExpr
            )
            && !matches!(self.kind(t), Kind::Error | Kind::Never)
        {
            self.check_yielded_place(n, self.f.ret_mode == Mode::Mut);
        }
        if self.keeps(n) {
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
            self.payload_expected = exp
                .map(|e| self.shallow(e.ty))
                .filter(|t| self.expects_payload(*t));
            self.any_expected = exp
                .map(|e| self.shallow(e.ty))
                .filter(|t| matches!(self.kind(*t), Kind::Any(..)));
        }
        if matches!(n.kind(), K::CallExpr | K::StructExpr | K::PathExpr) {
            self.model_expected = match exp {
                Some(e)
                    if n.kind() == K::StructExpr
                        && crate::items::subject_initializer(
                            &self.cx.reader,
                            self.file,
                            n,
                            self.sig,
                        )
                        .is_some() =>
                {
                    Some(e.ty)
                }
                // A literal in a variant payload needs its expected Name
                // before ordinary string inference fixes it to str.
                Some(e)
                    if self.computing_code
                        && n.kind() == K::CallExpr
                        && matches!(self.kind(self.shallow(e.ty)), Kind::Adt(_, args)
                        if self.tys.list(args).iter().any(|&t| self.computing_name(t))) =>
                {
                    Some(e.ty)
                }
                Some(e)
                    if self.logic
                        && (self.model_view(e.ty).is_some()
                            || matches!(self.kind(self.shallow(e.ty)), Kind::Adt(..))) =>
                {
                    Some(e.ty)
                }
                _ => None,
            };
        }
        if n.kind() == K::ClosureExpr && !self.logic {
            self.captured_types(n);
            // a closure of the logic has none (`no_needs`)
            let logical = exp.is_some_and(|e| {
                matches!(self.kind(self.shallow(e.ty)), Kind::Proof | Kind::Arrow(..))
            });
            // its entries may mention the names of the method's parameters,
            // which `closure_generics` gives their meaning
            if !logical && n.child(K::Generics).is_none() {
                self.closure_needs(n);
            }
        }
        match n.kind() {
            K::WithPerms
                if let Some(at) = self.return_tails.iter().position(|&t| t == n.index()) =>
            {
                // `v # (p)` returning `v`: the entries of the function's
                // `gives` (`fn.contract.return`)
                self.return_tails.swap_remove(at);
                let t = match first_expr(n) {
                    Some(e) => {
                        self.result = result;
                        self.check(e, exp)
                    }
                    None => self.unknown(),
                };
                self.return_entries(n);
                t
            }
            K::Block => {
                self.result = result;
                self.block(n, exp, false)
            }
            K::ParenExpr if exprs(n).len() == 1 => {
                self.result = result;
                self.check_place(exprs(n)[0], exp, self.mutable_place == Some(n.index()))
            }
            K::TemplateExpr => self.template(n, exp),
            K::Splice => self.splice(n, exp, false),
            K::BangExpr => {
                let t = self.macro_use(n);
                self.expect(n, t, exp);
                t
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
                self.using_head(n, head);
                self.result = result;
                self.block(body, exp, false)
            }
            K::WithPerms
                if let Some(at) = self.return_tails.iter().position(|&t| t == n.index()) =>
            {
                // `v # (p)` returning `v`: the entries of the function's
                // `gives` (`fn.contract.return`)
                self.return_tails.swap_remove(at);
                let t = match first_expr(n) {
                    Some(e) => self.check(e, exp),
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
                    Some(e) => self.check(e, exp),
                    None => self.unknown(),
                };
                self.exit_entries(n, gives, "`else` block");
                t
            }
            K::IfExpr => self.if_expr(n, exp, result),
            K::LetExpr => self.let_link(n, exp),
            K::MatchExpr => self.match_expr(n, exp, result),
            K::OffsetExpr => self.field_offset(n),
            K::MatchesExpr => {
                let t = self.matches_form(n);
                self.expect(n, t, exp);
                t
            }
            // what each `break` gives is checked against what is expected
            K::LoopExpr => self.loop_body(n, LoopKind::Loop, exp),
            K::WhileExpr => self.while_expr(n, exp),
            K::ForExpr => self.for_expr(n, exp),
            K::TryExpr => self.try_expr(n, exp),
            K::TryBlockExpr => self.try_block(n, exp),
            // name resolution reports the block as not supported yet
            K::AsmExpr => self.error_ty(),
            K::RefExpr if result && self.f.ret_mode != Mode::Val => {
                self.returned_borrow(n, exp, self.f.ret_mode)
            }
            // Pass a product expectation down before checking its parts.
            // A proof hole has no type without its own component's type.
            // Only an accessor result yields places (fn.accessor.one).
            K::TupleExpr => {
                let parts = exprs(n);
                // a named result written as a later one's logical type
                // argument is the part given for it here
                // (`types.tuple.dependent`)
                let dependent;
                let mut stated = None;
                let exp = match exp {
                    Some(e) if Self::mentions(&self.tys, e.ty, Named::Component) => {
                        stated = Some(e.ty);
                        let values: Vec<Ty> =
                            parts.iter().map(|&p| self.value_argument(p)).collect();
                        dependent = Exp {
                            ty: self.tys.subst_components(e.ty, &values),
                            why: e.why.clone(),
                        };
                        Some(&dependent)
                    }
                    e => e,
                };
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
                let places = result
                    && !self.f.ret_places.is_empty()
                    && self.f.ret_places.len() == parts.len();
                let mut tys = Vec::with_capacity(parts.len());
                for (i, (part, e)) in parts.into_iter().zip(&expected).enumerate() {
                    tys.push(if places {
                        self.yielded_component(part, e.as_ref(), self.f.ret_places[i])
                    } else {
                        let found = self.check(part, e.as_ref());
                        match e {
                            // a part read as its model is one
                            Some(e) if !self.logic && self.reads_as_model(found, e.ty) => e.ty,
                            _ => found,
                        }
                    });
                }
                let l = self.tys.mk_list(&tys);
                let t = self.mk(Kind::Tuple(l));
                self.expect(n, t, exp);
                // the tuple has the dependent type it was checked against,
                // whose later parts name the earlier ones, not the locals of
                // the body that gave them (`types.tuple.dependent`)
                stated.unwrap_or(t)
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
            // `[a; n]` in the same way
            K::RepeatExpr
                if let Some(e) = exp
                    && let Kind::Array(ty, _) = self.kind(self.shallow(e.ty)) =>
            {
                let why = e.why.clone();
                let t = self.repeated(n, Some(&Exp { ty, why }));
                self.expect(n, t, Some(e));
                t
            }
            K::PathExpr
                if let Some(exp) = exp
                    && let expected = self.kind(self.shallow(exp.ty))
                    && (matches!(expected, Kind::FnPtr(..) | Kind::Arrow(..))
                        || self.asks_for_evidence(exp.ty))
                    && let Some(last) = last_segment(n)
                    && let Some(Def::Item(id)) = self.cx.reader.def(self.file, last.index())
                    && let Some(&fid) = self.cx.sigs.fn_of_item.get(&id) =>
            {
                // A macro has a call signature for checking `!`. It
                // never supplies an address, a logical function or evidence.
                if self.cx.reader.item(id).name == "concat"
                    && self.cx.reader.std().lang_item("macros.concat") == Some(id)
                {
                    return self.runtime_concat(last);
                }
                if self.cx.sigs.is_template(fid.0 as usize) {
                    return self.macro_value(last);
                }
                match expected {
                    Kind::FnPtr(..) => self.function_pointer(n, exp, fid),
                    _ => self.logical_function_item(n, exp, fid),
                }
            }
            K::Lit => {
                if let Some(exp) = exp
                    && self.computing_name(exp.ty)
                    && n.child(K::Str)
                        .is_some_and(|s| text_literal(s.text(self.text)))
                {
                    return exp.ty;
                }
                let t = self.lit(n);
                self.expect(n, t, exp);
                t
            }
            K::ClosureExpr
                if self.logic
                    && let Some(e) = exp
                    && self.asks_for_evidence(e.ty) =>
            {
                self.evidence_closure(n, e)
            }
            // a closure where a proof is expected proves a `forall` or an
            // implication, one parameter per binder (`logic.prop.forall`)
            K::ClosureExpr if exp.is_some_and(|e| self.kind(e.ty) == Kind::Proof) => {
                self.logical(|s| s.proof_closure(n))
            }
            // An expected logical arrow also introduces an erased lambda
            // inside a runtime function. Keep callback pointers separate.
            K::ClosureExpr
                if self.logic
                    || exp.is_some_and(|e| {
                        matches!(self.kind(self.shallow(e.ty)), Kind::Arrow(..))
                    }) =>
            {
                self.logical(|s| s.logic_closure(n, exp))
            }
            // Expose the expected pointer signature to provisional closure
            // lowering. Only an ordinary function item can survive elaboration.
            K::ClosureExpr
                if let Some(e) = exp
                    && let Kind::FnPtr(list, ..) = self.kind(self.shallow(e.ty)) =>
            {
                let given = self.pointer_contract(list).params.len();
                if let Some(mut d) = self.closure_count(n, given) {
                    if let Some(why) = &e.why {
                        let text = why.reason.text(&self.show(e.ty));
                        d = self.point(d, why.file, why.span, text);
                    }
                    self.report(d);
                }
                self.closure_as_pointer(n, list, e.ty);
                e.ty
            }
            // Only a closure type, a trait with one method or a function
            // pointer says how a closure is called (`fn.capture.call`).
            K::ClosureExpr
                if let Some(e) = exp
                    && self.never_a_closure(e.ty) =>
            {
                let want = self.show(e.ty);
                let mut d = Diagnostic::new(
                    codes::MISMATCH,
                    format!("expected `{want}`, found a closure"),
                    n.span(),
                    "this is a closure",
                );
                if let Some(why) = &e.why {
                    d = self.point(d, why.file, why.span, why.reason.text(&want));
                }
                self.report(d);
                self.error_ty()
            }
            K::QuantExpr => {
                let prop = self.mk(Kind::Prop);
                self.logical(|s| {
                    for p in n
                        .child(K::Params)
                        .into_iter()
                        .flat_map(|ps| ps.children())
                        .filter(|c| c.kind() == K::ClosureParam)
                    {
                        // Type the domain before binding the name. A proof
                        // domain may refer to earlier quantified variables.
                        if let Some(pt) = p.proof_annotation() {
                            s.propositions(pt);
                        }
                        let ty = match p.children().find(|c| crate::items::is_type_node(c.kind())) {
                            Some(t) => s.lower(t),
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
            // any other hole: what is expected, or a type inference may fix
            // later, as a tuple's proof component in `Some((0, _))`. Nothing
            // is inferred at a join, so a hole that inference does not make
            // a proof is reported when the function is done
            // (`types.tuple.dependent`)
            K::Hole => {
                let ty = match exp {
                    Some(e) => e.ty,
                    None => self.fresh(VarKind::Any),
                };
                self.open_holes.push(OpenHole {
                    span: n.span(),
                    ty,
                    prove: false,
                });
                ty
            }
            // `unfold!(f(args))`: a logical term of `f`'s result type, one
            // layer of `f`'s body at `args` (`logic.unfold.application`)
            K::UnfoldExpr => self.unfold(n, exp),
            // `decide!(p)` and `classical!(p)` (`logic.decide`,
            // `logic.classical`): the `bool` that is `true` exactly when a
            // proposition holds, in logical code
            K::DecideExpr | K::ClassicalExpr => {
                let (form, decides) = match n.kind() {
                    K::DecideExpr => ("`decide!`", "`decide!` decides a proposition"),
                    _ => ("`classical!`", "`classical!` splits on a proposition"),
                };
                if !self.logic {
                    self.report(
                        Diagnostic::new(
                            codes::LOGICAL_IN_RUNTIME,
                            format!("{form} is logical code"),
                            n.span(),
                            "this decides a proposition, which run-time code cannot",
                        )
                        .help(format!(
                            "a run-time condition is already a `bool`: write it without {form}"
                        )),
                    );
                }
                let prop = self.mk(Kind::Prop);
                if let Some(&p) = exprs(n).first() {
                    if n.kind() == K::DecideExpr {
                        self.deciding(p);
                    }
                    self.logical(|s| {
                        let exp = Exp {
                            ty: prop,
                            why: s.why(p.span(), Reason::Said(decides)),
                        };
                        s.check(p, Some(&exp));
                    });
                }
                let b = self.bool();
                self.expect(n, b, exp);
                b
            }
            K::NamesExpr => {
                let t = self.names_form(n);
                self.expect(n, t, exp);
                t
            }
            K::ProveExpr if strategy::proves_due(n) => self.due_proof(n, exp),
            K::ProveExpr | K::AssumeExpr => {
                let prop = self.mk(Kind::Prop);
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
                        if let Some(&by) = parts.get(1) {
                            s.evidence(by);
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
            // an operator where a number or a proposition of the logic is
            // expected is the logic's, on the models of what it reads
            K::BinExpr | K::PrefixExpr
                if !self.logic
                    && exp.is_some_and(|e| {
                        let expected = self.resolved_type(e.ty);
                        self.logic_number(expected) || self.kind(expected) == Kind::Prop
                    }) =>
            {
                let t = self.logical(|s| s.check_inner(n, exp));
                if let Some(e) = exp
                    && self.kind(t) == Kind::Nat
                {
                    let expected = self.resolved_type(e.ty);
                    self.read_as_model(n, t, expected);
                }
                t
            }
            _ => {
                let t = self.infer(n, exp);
                self.expect(n, t, exp);
                t
            }
        }
    }

    fn check_yielded_place(&mut self, place: Node<'r>, mutable: bool) {
        // A projection of an owned call result still points into the temporary.
        // Resolve the call before consulting the selected declaration's mode.
        let base = self.place_base(place);
        if self.steps_to(place).is_empty() && !self.is_place(base) {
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
        let t = self.check_place(part, exp, mode == Mode::Mut);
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
        // A shared accessor in the library may yield text as its bytes.
        // Keep the source place typed as str so Core checks the conversion,
        // the original borrow and its snapshot at the return.
        let bytes = exp.filter(|e| {
            mode == Mode::Shr
                && written == Mode::Shr
                && matches!(self.kind(self.shallow(e.ty)),
                    Kind::Slice(elem) if self.kind(self.shallow(elem)) == Kind::Int(IntTy::U8))
                && self
                    .cx
                    .reader
                    .std()
                    .in_std(self.cx.reader.module(self.file))
        });
        let t = if let Some(bytes) = bytes {
            let found = self.check_place(place, None, false);
            if self.kind(self.shallow(found)) == Kind::Str {
                bytes.ty
            } else {
                self.expect(place, found, exp);
                found
            }
        } else {
            self.check_place(place, exp, written == Mode::Mut)
        };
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

    fn infer(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        match n.kind() {
            K::Lit => self.lit(n),
            // a bare name written as an index term, `A::Bound<p>`
            K::PathExpr | K::PathType => self.path_value(n),
            // An exit snapshot is in scope only in the function's
            // postcondition (fn.contract.final): its `gives` block, or a
            // proof in its result. A loop's own gives block cannot
            // introduce a function exit value.
            K::FinalExpr => {
                let Some(e) = first_expr(n) else {
                    return self.unknown();
                };
                let ty = self.check(e, None);
                let decl = self.cx.reader.node(self.sig.file, self.sig.node);
                let at_exit = decl
                    .child(K::Gives)
                    .into_iter()
                    .chain(result_proofs(decl))
                    .any(|stated| {
                        stated.span().start <= n.span().start && n.span().end <= stated.span().end
                    });
                let local = last_segment(e)
                    .and_then(|seg| self.cx.reader.def(self.file, seg.index()))
                    .and_then(|def| match def {
                        Def::Local(l) => self.locals.get(&l.decl),
                        _ => None,
                    });
                if !at_exit
                    || local.is_some_and(|l| {
                        matches!(l.origin, Origin::Param | Origin::Receiver) && l.mode != Mode::Mut
                    })
                {
                    self.report(Diagnostic::new(
                        codes::WRONG_MODE,
                        "`final!` requires an exclusive borrow in a function postcondition",
                        n.span(),
                        "only available in `gives`, or in a proof the function returns, for an exclusive borrow",
                    ));
                }
                ty
            }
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
            // In logic a place already denotes its model. Check the
            // explicit form's argument in exactly the same context,
            // including the scope of an exit snapshot (logic.capture).
            K::ModelExpr => {
                let Some(e) = first_expr(n) else {
                    return self.unknown();
                };
                let ty = self.check(e, None);
                if e.kind() != K::FinalExpr && !self.is_place(e) {
                    self.report(Diagnostic::new(
                        codes::NOT_A_PLACE,
                        "`model!` captures a place",
                        e.span(),
                        "this expression is not a place",
                    ));
                }
                // A declared model may change the carrier, as with
                // Ref<k, Ref<j, u32>>. Resolve it before this operand
                // sets the expected type of the other side of `===`.
                if matches!(self.kind(ty), Kind::Adt(..)) && self.model_pending(ty) {
                    self.model_operand = Some((n.index(), ty));
                    self.model_projection(ty).unwrap_or(ty)
                } else {
                    ty
                }
            }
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
            K::RepeatExpr => self.repeated(n, None),
            K::CallExpr => self.call(n, exp),
            K::MethodCall => self.method_call(n, exp),
            K::FieldExpr => self.field(n),
            K::IndexExpr => self.index(n),
            K::DerefExpr => self.deref(n),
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
                        // an error, so the code after it is not also
                        // reported unreachable
                        return self.error_ty();
                    }
                    Some(_) => {
                        let prev = self.loops.last().and_then(|l| l.value.clone());
                        let start = self.loops.last().map_or(0, |l| l.start);
                        let ty = match (value, &prev) {
                            (Some(v), _) => {
                                let ty = self.check(v, prev.as_ref());
                                if self.reject_escaping_index(ty, start, false, v.span()) {
                                    self.error_ty()
                                } else {
                                    ty
                                }
                            }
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
                    return self.error_ty();
                }
                self.never()
            }
            // `abort!()` calls std's `abort`, whose `needs` is the
            // caller's `&Abort` (`ops.abort`)
            K::AbortExpr => {
                self.calls_abort(n);
                self.never()
            }
            // `assert!(c)` is `if c {} else { abort!() }`, so what follows
            // knows what the condition came to (`builtin.assert`)
            K::AssertExpr if !self.logic && exprs(n).len() == 1 => {
                let why = Reason::Said("the condition of `assert!` is a `bool`");
                let cexp = Exp {
                    ty: self.bool(),
                    why: self.why(n.span(), why),
                };
                self.check(exprs(n)[0], Some(&cexp));
                self.calls_abort(n);
                self.unit()
            }
            K::ReturnExpr => {
                let f = self.sig;
                let exp = Exp {
                    ty: self.ret,
                    why: f.ret_span.map(|span| Why {
                        file: self.file,
                        span,
                        reason: Reason::Returns,
                    }),
                };
                match first_expr(n) {
                    Some(v) => {
                        self.result = true;
                        self.push_return_tails(v);
                        self.check(v, Some(&exp));
                    }
                    None => {
                        let unit = self.unit();
                        if !self.unify(unit, self.ret) {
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
            K::TryExpr => self.try_expr(n, None),
            K::TryBlockExpr => self.try_block(n, None),
            K::WitnessExpr => self.build_proof(n),
            K::WithPerms => {
                // the runtime part is the first expression; the rest is logic
                if let Some(e) = first_expr(n) {
                    let was = self.contract_call.replace((e.index(), n));
                    let t = self.check(e, None);
                    self.contract_call = was;
                    if let Some((_, target, types)) = self.calls.last().filter(|c| c.0 == e.index())
                    {
                        let signature = &self.cx.sigs.fns[target.0 as usize];
                        let types = types.clone();
                        let values = self.call_values.get(&e.index()).cloned();
                        self.check_contract_arguments(
                            n,
                            *target,
                            &types,
                            values.as_deref().unwrap_or_default(),
                        );
                        if !signature.needs.is_empty() {
                            self.record_input_indices(e, signature, &types);
                        }
                    } else if let Some(needs) = self.needs_of_pointer(e) {
                        let name = first_expr(e).map_or("", |f| f.text(self.text));
                        self.check_pointer_entries(n, name, &needs);
                    }
                    return t;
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

    /// The `Output` and `Residual` of a carrier type under `std::ops::Try`
    /// (`ops.try.trait`): `Err` where nothing more is to be said, as for a
    /// missing library.
    fn try_parts(&mut self, carrier: Ty) -> Result<Option<(Ty, Ty)>, ()> {
        let carrier = self.zonk(carrier);
        crate::queries::try_parts(
            &self.cx.reader,
            self.cx.sigs,
            &mut self.tys,
            &self.f,
            carrier,
        )
        .map_err(|_| ())
    }

    /// Whether nothing more is to be said of a type: not known here, or an
    /// error already reported.
    fn unsaid(&mut self, t: Ty) -> bool {
        let t = self.shallow(t);
        matches!(self.kind(t), Kind::Unknown | Kind::Error)
    }

    /// Whether the type of `n`, and the call it is, are kept.
    fn keeps(&self, n: Node<'r>) -> bool {
        self.cx.locals
            || (self.named_value.as_ref())
                .is_some_and(|v| v.start <= n.span().start && n.span().end <= v.end)
    }

    /// The call of `Try`'s member `name` at `carrier` that `key` makes,
    /// kept for elaboration (`ops.try`, `ops.try.block`), and what it
    /// returns.
    fn try_call(&mut self, key: Node<'r>, name: &str, carrier: Ty) -> Option<Ty> {
        if !self.keeps(key) {
            return None;
        }
        let id = self.cx.reader.std().lang_item("try")?;
        let tr = self.cx.sigs.traits.get(&id)?;
        let &fid = tr
            .methods
            .iter()
            .find(|f| self.cx.sigs.fns[f.0 as usize].name == name)?;
        self.calls.push((key.index(), fid, vec![carrier]));
        let ret = self.cx.sigs.fns[fid.0 as usize].ret;
        Some(self.tys.subst(ret, &[carrier]))
    }

    /// `e?`: the operand's output; its residual goes to the innermost try
    /// block's carrier, or else to the function's result, which must take
    /// the same residual (`ops.try`, `ops.try.residual`, `ops.try.control`).
    fn try_expr(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let Some(operand) = first_expr(n) else {
            return self.unknown();
        };
        let t = self.check(operand, None);
        self.absorb(t);
        self.settle_numbers(t);
        let t = self.zonk(t);
        if self.unsaid(t) {
            return self.unknown();
        }
        let Ok(parts) = self.try_parts(t) else {
            return self.unknown();
        };
        let Some((out, res)) = parts else {
            let shown = self.show(t);
            self.report(
                Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    format!(
                        "`{shown}` does not implement `std::ops::Try`, so `?` cannot take it apart"
                    ),
                    operand.span(),
                    "not a carrier `?` takes apart",
                )
                .help("match on the value, or convert it to an `Option` or a `Result` first"),
            );
            return self.error_ty();
        };
        // what `branch` returns, `Branch<Output, Residual>`, kept by the
        // `?` for elaboration
        if let (Some(branch), Some(q)) = (self.try_call(n, "branch", t), n.child(K::Question)) {
            self.exprs.push((q.index(), branch));
        }
        let (dest, inner) = match self.try_targets.last() {
            Some(&d) => (d, true),
            None => (self.sig.ret, false),
        };
        // A failure propagated out of this method cannot carry its
        // proof. A nested try block keeps the return inside the method.
        if !inner
            && self.cx.module_template
            && needs_evidence(self.cx.reader.node(self.file, self.sig.node))
        {
            self.report(missing_evidence(n));
        }
        if !self.unsaid(dest) {
            match self.try_parts(dest) {
                Ok(None) => {
                    let shown = self.show(dest);
                    let to = if inner { "try block" } else { "function" };
                    self.report(
                        Diagnostic::new(
                            codes::GENERIC_REQUIREMENT,
                            format!(
                                "`?` passes its failure to the enclosing {to}, whose `{shown}` does not implement `std::ops::Try`"
                            ),
                            n.span(),
                            "the failure has nowhere to go",
                        )
                        .help("make the result an `Option` or a `Result`, or handle the failure with `match`"),
                    );
                }
                Ok(Some((_, dest_res))) => {
                    if self.unify(res, dest_res) {
                        // kept by the `?`, the TryExpr keeping `branch`
                        if let Some(q) = n.child(K::Question) {
                            self.try_call(q, "from_residual", dest);
                        }
                    } else {
                        let (got, want) = (self.show(res), self.show(dest_res));
                        self.report(
                            Diagnostic::new(
                                codes::MISMATCH,
                                format!(
                                    "`?` passes on `{got}`, but the {} it goes to takes `{want}`",
                                    if inner { "try block" } else { "function" }
                                ),
                                n.span(),
                                format!("passes on `{got}`"),
                            )
                            .help("`?` does not convert failures: `match` on this value instead, and turn its failure into one of the right type there"),
                        );
                    }
                }
                Err(()) => {}
            }
        }
        self.expect(n, out, exp);
        out
    }

    /// `try { body }`: of the carrier type expected of it, whose output
    /// the body gives; its `?`s go to it (`ops.try.block`,
    /// `ops.try.target`).
    fn try_block(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let body = n.child(K::Block);
        let carrier = exp.map(|e| e.ty).and_then(|e| {
            let e = self.shallow(e);
            (!matches!(self.kind(e), Kind::Var(_))).then_some(e)
        });
        let Some(carrier) = carrier else {
            self.report(
                Diagnostic::new(
                    codes::TRY_CARRIER,
                    "a try block needs to know what it builds",
                    n.span(),
                    "of a type nothing here says",
                )
                .help("annotate it, as in `let r: Option<u32> = try { .. };`"),
            );
            let error = self.error_ty();
            self.try_body(body, error, None);
            return error;
        };
        if self.unsaid(carrier) {
            self.try_body(body, carrier, None);
            return carrier;
        }
        match self.try_parts(carrier) {
            Ok(Some((out, _))) => {
                self.try_call(n, "from_output", carrier);
                self.try_body(body, carrier, Some(out));
            }
            Ok(None) => {
                let shown = self.show(carrier);
                self.report(
                    Diagnostic::new(
                        codes::GENERIC_REQUIREMENT,
                        format!("a try block builds a `{shown}`, which does not implement `std::ops::Try`"),
                        n.span(),
                        "not a carrier a try block builds",
                    )
                    .help("a try block builds an `Option`, a `Result` or another `std::ops::Try` type"),
                );
                let error = self.error_ty();
                self.try_body(body, error, None);
            }
            Err(()) => {
                let unknown = self.unknown();
                self.try_body(body, unknown, None);
            }
        }
        carrier
    }

    /// A try block's body, with the block as where its `?`s go, giving
    /// `out` when known.
    fn try_body(&mut self, body: Option<Node<'r>>, target: Ty, out: Option<Ty>) {
        self.try_targets.push(target);
        if let Some(b) = body {
            let exp = out.map(|ty| Exp { ty, why: None });
            self.check(b, exp.as_ref());
        }
        self.try_targets.pop();
    }

    /// `for` (`ops.for`).
    fn for_expr(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let elem = first_expr(n).and_then(|head| self.for_head(n, head));
        for p in n.children().filter(|c| is_pattern(c.kind())) {
            let ty = elem.unwrap_or_else(|| self.unknown());
            self.pattern(p, ty, Mode::Val);
            let item = self.resolved_type(ty);
            self.require_kept(p, item, true);
            self.require_irrefutable(p, ty, "`for`");
        }
        if self.computing_code && n.child(K::Dollar).is_some() {
            // Check the statement template once, with the element in
            // scope. Its body has no control target in the evaluator.
            let Some(branch) = n.child(K::TemplateExpr) else {
                return self.error_ty();
            };
            if crate::templates::array_fill(n)
                || branch.child(K::FieldInit).is_some()
                || self
                    .cx
                    .sigs
                    .member_quote(self.file, branch.index())
                    .is_some()
            {
                return self.check(branch, exp);
            }
            let ty = self.statement_code();
            self.check(branch, Some(&Exp { ty, why: None }));
            return ty;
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
            start: n.span().start,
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
        // A method quotation returns its own proofs, independent of
        // the producer's result type and contract.
        let declaration = if self.computing_code {
            std::iter::successors(w.parent(), |n| n.parent())
                .find(|n| matches!(n.kind(), K::FnItem | K::MacroItem))
        } else {
            None
        }
        .unwrap_or_else(|| self.cx.reader.node(f.file, f.node));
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
            match self.entry_labels(list, &labels, "function", "gives", codes::WRONG_COUNT) {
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
                .is_some_and(|e| e.proof_annotation().is_some());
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
        self.entry_labels(list, &labels, "loop", "gives", codes::WRONG_COUNT)
    }

    /// The entries of `# {h: p, ..}` in the order of `labels`, the names of
    /// the `gives` of `owner` (a loop or a function); `None` when a name is
    /// wrong, which is reported.
    fn entry_labels(
        &mut self,
        list: Node<'r>,
        labels: &[Option<&str>],
        owner: &str,
        clause: &str,
        code: proverb_syntax::Code,
    ) -> Option<Vec<Option<Node<'r>>>> {
        use crate::items::ContractLabelError as E;
        match crate::items::contract_labels(list, self.text, labels) {
            Ok(slots) => Some(slots),
            Err(err) => {
                let d = match err {
                    E::Missing(entry) => Diagnostic::new(
                        code,
                        "an entry passed by name needs its name",
                        entry.span(),
                        "no name here",
                    )
                    .help(format!(
                        "write the name the {owner}'s `{clause}` gives it: `h: p`"
                    )),
                    E::Unknown(label) => {
                        let names: Vec<String> =
                            labels.iter().flatten().map(|l| format!("`{l}`")).collect();
                        Diagnostic::new(
                            code,
                            format!(
                                "this {owner} {clause} no entry named `{}`",
                                label.text(self.text)
                            ),
                            label.span(),
                            format!("not a name in the {owner}'s `{clause}`"),
                        )
                        .help(if names.is_empty() {
                            format!("name the entry in the `{clause}` block: `{clause}(h: @P)`")
                        } else {
                            format!("the {owner}'s `{clause}` names {}", names.join(", "))
                        })
                    }
                    E::Repeated(label) => Diagnostic::new(
                        code,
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
                } else if text_literal(text) {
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
        let mut binding = self.cx.reader.def(self.file, last.index());
        if self.computing_code {
            binding = crate::templates::operand(n, binding, |at| self.cx.reader.def(self.file, at));
        }
        if let Some(Def::Local(l)) = binding
            && l.kind == proverb_resolve::LocalKind::SelfValue
            && l.decl == last.index()
        {
            // The same subject can occur in several witness arguments.
            // A Var alone can be an arbitrary output and is not a subject.
            let mut subject = None;
            if self.computing_code && self.field_quote.is_some() {
                for p in &self.sig.params {
                    let ty = match self.kind(p.ty) {
                        Kind::Adt(id, args)
                            if self.cx.reader.is_lang(id, "macros.struct")
                                || self.cx.reader.is_lang(id, "macros.enum")
                                || self.cx.reader.is_lang(id, "macros.decl") =>
                        {
                            self.tys.view().list(args).first().copied()
                        }
                        _ => crate::items::members::field_scope(
                            self.cx.reader.std(),
                            &self.tys.view(),
                            p.ty,
                        )
                        .map(|(s, ..)| s),
                    };
                    if let Some(ty) = ty {
                        if subject.is_some_and(|other| other != ty) {
                            subject = None;
                            break;
                        }
                        subject = Some(ty);
                    }
                }
            }
            let Some(ty) = subject else {
                self.report(*macros::stage(
                    last,
                    "a receiver fragment needs one subject",
                ));
                return self.error_ty();
            };
            self.locals.insert(
                l.decl,
                Local {
                    name: "self".into(),
                    ty,
                    mutable: false,
                    mode: Mode::Shr,
                    span: last.span(),
                    deferred: false,
                    origin: Origin::Receiver,
                },
            );
            return ty;
        }
        match binding {
            Some(Def::Local(l)) => match self.locals.get(&l.decl) {
                Some(loc) => loc.ty,
                None => {
                    // a type parameter is not a value; a constant one is a
                    // value of the type it is declared with
                    // (`types.param.const.value`)
                    let generic = self.f.generics.iter().find(|g| g.decl == l.decl);
                    if generic.is_some_and(|g| g.kind == GenericKind::Type) {
                        self.not_a_value(
                            last,
                            format!("`{name}` is a type parameter, where a value is needed"),
                        );
                        return self.error_ty();
                    }
                    if generic.is_some_and(|g| g.kind == GenericKind::Const) {
                        return match self.const_parameter_type(l.decl) {
                            Some(path) => self.lower(path),
                            None => self.unknown(),
                        };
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
                let item = self.cx.reader.item(id);
                match item.kind {
                    // a logical constant: a call of it (`const.logical`)
                    ItemKind::Const
                        if let Some(&fid) = self.cx.sigs.fn_of_item.get(&id)
                            && self.cx.sigs.fns[fid.0 as usize].logic =>
                    {
                        self.calls.push((n.index(), fid, Vec::new()));
                        self.cx.sigs.fns[fid.0 as usize].ret
                    }
                    ItemKind::Const | ItemKind::Static => {
                        if item.kind == ItemKind::Const
                            && let Some(&fid) = self.cx.sigs.fn_of_item.get(&id)
                        {
                            self.calls.push((n.index(), fid, Vec::new()));
                        }
                        let ty = self.cx.sigs.values.get(&id).copied();
                        let ty = ty.unwrap_or_else(|| self.unknown());
                        self.shared_static(n, id, ty);
                        ty
                    }
                    ItemKind::Macro => self.macro_value(last),
                    ItemKind::Fn
                        if item.name == "concat"
                            && self.cx.reader.std().lang_item("macros.concat") == Some(id) =>
                    {
                        self.runtime_concat(last)
                    }
                    // a function's address (`gen.any.fn-address`): its
                    // type arguments mention no type a destructure introduced
                    ItemKind::Fn => {
                        self.function_address(n);
                        self.unknown()
                    }
                    // a declared proposition with no arguments
                    ItemKind::Prop if self.cx.sigs.props.contains_key(&id) => {
                        self.apply_prop(n, n, id, &[]);
                        self.mk(Kind::Prop)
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
                    let named = self.named_arguments(n, id);
                    let (args, model) = self.built_arguments(n, id, named, expected);
                    if model.is_some()
                        && let Some(t) = expected
                    {
                        return t;
                    }
                    let l = self.tys.mk_list(&args);
                    self.mk(Kind::Adt(id, l))
                }
                None => match self.arm_without_proof(n, Some(Def::Variant(id, i)), &[]) {
                    Some(proof) => proof,
                    None => self.unknown(),
                },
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
                if self.logic
                    && crate::items::pointer_width_path(n, self.text, |i| {
                        self.cx.reader.def(self.file, i.index())
                    })
                {
                    self.mk(Kind::Nat)
                } else {
                    self.associated_constant(n, last)
                }
            }
            Some(Def::Unresolved) | Some(Def::Module(_)) => self.error_ty(),
            None => self.unknown(),
        }
    }

    /// The type of a constant or of a static that is not `static mut` is
    /// `Literal` (`const.item`, `static.class`, P0262).
    // Check the resolved standard trait with the ordinary implementation
    // query. A local trait with the same spelling supplies no evidence.
    fn structural_input(&mut self, receiver: Ty) -> bool {
        let Some(interface) = self.cx.reader.std().std_item("cmp", "Structural") else {
            return false;
        };
        let goal = TraitApplication {
            interface,
            receiver,
            arguments: Vec::new(),
        };
        self.nested_impls((self.f.file, &[]), &[], &[goal], 0)
            .is_some_and(|evidence| evidence.len() == 1)
    }

    fn literal_type(&mut self, ty: Ty, what: &str, name: Span) {
        if crate::literal(&mut self.tys, self.cx.sigs, ty) != Some(false) {
            return;
        }
        let shown = self.show(ty);
        let mut d = Diagnostic::new(
            codes::NOT_LITERAL,
            format!("the type of a {what} must be `Literal`, and `{shown}` is not"),
            name,
            format!("this {what} is of type `{shown}`"),
        );
        if let Kind::Adt(id, _) = self.kind(ty)
            && let Some(adt) = self.cx.sigs.adts.get(&id)
            && !adt.literal
        {
            d = d.help(format!(
                "write `#[derive(Literal)]` on the declaration of `{}`, if each of its parts can be written out",
                adt.name
            ));
        }
        self.report(d);
    }

    /// The type of `Type::NAME`: the type the constant is declared with, at
    /// the type's arguments here.
    fn associated_constant(&mut self, path: Node<'r>, last: Node<'r>) -> Ty {
        let sigs = self.cx.sigs;
        let cx = crate::constants::ConstCx::of_body(&self.cx.reader, sigs);
        let named = cx.member(self.file, path);
        let Some((imp, k)) = named.and_then(|c| crate::items::declared_const(sigs, &c)) else {
            let size = self.size_value(path, last);
            if self.kind(size) != Kind::Unknown {
                return size;
            }
            let of = crate::associated::qualifier(&self.cx.reader, self.file, path);
            let Some(of) = of.filter(|of| !sigs.has_function(*of, last.text(self.text))) else {
                return self.unknown();
            };
            self.report(crate::constants::no_constant(
                &self.cx.reader,
                of,
                self.file,
                path,
            ));
            return self.error_ty();
        };
        let owner = &sigs.impls[imp.0 as usize];
        let constant = &owner.consts[k];
        let decl = self.cx.reader.node(owner.file, constant.node);
        let world = &self.cx.reader.unrecorded().world;
        if !self.visible(world.visibility_of(owner.file, decl), owner.file) {
            self.report(Diagnostic::new(
                codes::MEMBER_NOT_VISIBLE,
                format!("the constant `{}` is not visible here", constant.name),
                last.span(),
                "used outside its visibility",
            ));
        }
        let names = segments(path);
        let written = match names.as_slice() {
            [.., qualifier, _] => match self.cx.reader.def(self.file, qualifier.index()) {
                Some(Def::SelfType) => self.f.self_ty,
                Some(Def::Item(id)) => self.qualifier_type(path, id),
                _ => None,
            },
            _ => None,
        };
        if let Some(actual) = written
            && !self.may_be_of(imp, actual)
        {
            let shown = self.show(actual);
            self.report(Diagnostic::new(
                codes::NO_MEMBER,
                format!("`{shown}` has no constant `{}`", constant.name),
                path.span(),
                "it is declared for other arguments of the type",
            ));
            return self.error_ty();
        }
        match constant.function {
            Some(fid) => self.call_selected_on(path, fid, None, last, &[], None, written),
            None => constant.ty,
        }
    }

    /// `T::measure` where a value is needed: the function itself.
    fn size_value(&mut self, path: Node<'r>, last: Node<'r>) -> Ty {
        let names = segments(path);
        let [.., qualifier, _] = names.as_slice() else {
            return self.unknown();
        };
        let (id, written) = match self.cx.reader.def(self.file, qualifier.index()) {
            Some(Def::SelfType) => match self.f.self_ty.map(|t| (t, self.kind(t))) {
                Some((t, Kind::Adt(id, _))) => (id, Some(t)),
                _ => return self.unknown(),
            },
            Some(Def::Item(id)) if self.cx.sigs.adts.contains_key(&id) => {
                (id, self.qualifier_type(path, id))
            }
            _ => return self.unknown(),
        };
        // what the program declares by that name comes first
        let name = last.text(self.text);
        let sigs = self.cx.sigs;
        let declared = sigs.adt_methods.get(&id).and_then(|m| m.get(name));
        if (declared.into_iter().flatten()).any(|&(_, (f, _))| self.reaches(f)) {
            return self.unknown();
        }
        let adt = &sigs.adts[&id];
        let Some(member) = self.size_member(id, name) else {
            return self.unknown();
        };
        let t = self.owner_or_fresh(id, written);
        let Some((params, ret)) = self.size_signature(t, member) else {
            return self.unknown();
        };
        self.size_visible(last, adt, member);
        self.exprs.push((qualifier.index(), t));
        let op = BuiltinOp::Size(member);
        self.builtins.insert(path.index(), (op, qualifier.index()));
        (params.into_iter().rev()).fold(ret, |to, p| self.mk(Kind::Arrow(p, to)))
    }

    /// The declaration `name` that the compiler gives the type `id`
    /// (`types.logical.size`, `types.snapshot.size`): exactly the equations
    /// it has, so other names stay free. A run-time struct's equation is of a
    /// value, and is `measure_eq`.
    fn size_member(&self, id: ItemId, name: &str) -> Option<SizeMember> {
        let adt = &self.cx.sigs.adts[&id];
        let is_struct = adt.kind == AdtKind::Struct;
        match name {
            "measure_by" => Some(SizeMember::By),
            "measure" => {
                let mut params = 0..adt.generics.len() as u32;
                let counts = params.any(|i| self.holds_param(id, i, &mut vec![]));
                (!counts).then_some(SizeMember::Size)
            }
            "measure_eq" => (is_struct && !adt.logical).then_some(SizeMember::Equation(0)),
            _ => {
                let variant = name.strip_prefix("measure_eq_")?;
                if is_struct {
                    let own = adt.logical && variant == adt.name;
                    return own.then_some(SizeMember::Equation(0));
                }
                let i = adt.variants.iter().position(|v| v.name == variant)?;
                Some(SizeMember::Equation(i as u32))
            }
        }
    }

    /// Whether the function `f` may be named here.
    fn reaches(&self, f: FnId) -> bool {
        let f = &self.cx.sigs.fns[f.0 as usize];
        self.visible(f.vis, f.visibility_file)
    }

    /// Whether the implementation `imp` may be the one of a type `actual`:
    /// whether the two types agree for some arguments.
    fn may_be_of(&mut self, imp: ImplId, actual: Ty) -> bool {
        let actual = self.zonk(actual);
        let own = self.cx.sigs.impls[imp.0 as usize].self_ty;
        crate::coherence::receiver_may_match(self.cx.sigs, &self.tys, own, actual)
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

    /// The const argument written at `n` (`types.arg.const`).
    fn const_argument(&mut self, n: Node<'r>) -> Ty {
        let cx = crate::constants::ConstCx::of_body(&self.cx.reader, self.cx.sigs);
        match crate::count::read(cx, &self.f.generics, self.file, n) {
            Ok(count) => self.mk(count.kind()),
            Err(NoCount::Wrong(d)) => {
                self.report(*d);
                self.error_ty()
            }
            Err(NoCount::Open) => self.unknown(),
        }
    }

    /// The length of `[e; n]` (`types.array.count`): a const argument
    /// written as an expression, which is checked as one first.
    fn repeat_count(&mut self, n: Node<'r>) -> Ty {
        let ty = self.mk(Kind::Int(IntTy::Usize));
        let before = self.diags.len();
        self.check(n, Some(&Exp { ty, why: None }));
        if self.diags.len() == before {
            self.const_argument(n)
        } else {
            self.error_ty()
        }
    }

    /// The type a const parameter is declared with.
    fn const_parameter_type(&self, decl: u32) -> Option<Node<'r>> {
        (0..decl)
            .rev()
            .map(|i| self.cx.reader.node(self.file, i))
            .find(|p| p.kind() == K::ConstParam)?
            .child(K::PathType)
    }

    /// The runtime shape can determine an opaque index in the same
    /// unification pass that determines its ordinary type arguments.
    fn instantiate(&mut self, f: &FnSig) -> Vec<Ty> {
        f.generics
            .iter()
            .map(|g| {
                // a logical parameter's argument is inferred as a type's
                // is (`types.param.index`); one nothing fixes is left to
                // elaboration
                if g.kind != GenericKind::Const || g.counts {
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
        let written = written_call_args(n);
        self.generic_arguments(n, f, written)
    }

    /// The generic arguments of a use of `f` at `n`: those `written`, and
    /// fresh ones, or defaults, for the rest.
    fn generic_arguments(&mut self, n: Node<'r>, f: &FnSig, written: Option<Node<'r>>) -> Vec<Ty> {
        let mut arguments = self.instantiate(f);
        let Some(written) = written else {
            self.call_defaults(n, f, &arguments, None);
            return arguments;
        };
        let offset = f.inherited_generics;
        // No list writes the types of closures, which come last.
        let closures = f.generics.iter().rev();
        let closures = closures.take_while(|g| is_closure_generic(&g.name));
        let own = written_generics(f) - offset - closures.count();
        let given: Vec<_> = written.children().filter(|g| !g.is_token()).collect();
        // the parameters a call leaves out take their defaults
        // (`gen.param.default.call`)
        // a logic call's list may stop early, the rest found from its
        // proof arguments (`logic.call.infer`)
        let missing_default = !f.logic
            && f.generics[offset + given.len().min(own)..offset + own]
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
                // A braced index containing only a name denotes the same
                // opaque argument as the bare name. Leave expressions
                // and blocks with statements for proof checking.
                let name = if given.kind() == K::Block {
                    let mut body = given.children().filter(|c| !c.is_token());
                    body.next()
                        .filter(|s| s.kind() == K::ExprStmt && body.next().is_none())
                        .and_then(|s| {
                            let mut items = s.children();
                            let value = items.next()?;
                            items.next().is_none().then_some(value)
                        })
                        .unwrap_or(given)
                } else {
                    given
                };
                let binding = index_binding(&self.cx.reader, self.file, name);
                // Preserve the local value's declaration for type inference.
                // Elaboration must supply the checked value at the call. A
                // name of a block's key is that key (`ops.using.key`).
                arguments[offset + i] = if let Some(decl) = binding
                    && !self.named_scope_keys.contains_key(&decl)
                    && self.locals.get(&decl).is_some_and(|local| {
                        !local.mutable
                            && !local.deferred
                            && matches!(self.kind(local.ty), Kind::Adt(item, _) if item == expected)
                    }) {
                    self.mk(Kind::LocalTerm(decl))
                } else {
                    self.type_lowerer()
                        .index_argument_with_binding(name, expected, binding)
                };
            } else if f.generics[offset + i].counts {
                for ty in crate::constants::measured(&self.cx.reader, self.file, given) {
                    self.lower(ty);
                }
                arguments[offset + i] = self.const_argument(given);
            } else if f.generics[offset + i].kind == GenericKind::Type {
                arguments[offset + i] = if is_type_node(given.kind()) {
                    if let Some(error) = f.generics[offset + i].logical_argument_error(
                        &self.cx.reader,
                        self.file,
                        given,
                    ) {
                        self.report(error);
                    }
                    self.propositions(given);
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
        // A written logical argument is an input to checking. Use the
        // same logical context as indices on types, after instantiating
        // all the type parameters its expected type can mention.
        for (i, given) in written
            .children()
            .filter(|g| !g.is_token())
            .take(own)
            .enumerate()
        {
            // an opaque index written as a term (`{page.id()}`): a value of
            // the index's type
            if let Some(opaque) = f.generics[offset + i].opaque_index {
                if given.kind() == K::Block {
                    let none = self.tys.mk_list(&[]);
                    let ty = self.mk(Kind::Adt(opaque, none));
                    self.logical(|s| s.check(given, Some(&Exp { ty, why: None })));
                }
                continue;
            }
            if given.kind() != K::Hole
                && let Some(Some(ty)) = f.logical_tys.get(offset + i)
            {
                let ty = self.tys.subst(*ty, &arguments);
                let ty = self.zonk(ty);
                // an associated type of a receiver not known yet (`Self::Key`
                // of a trait member called through `Self`): the argument is
                // typed on its own here, and elaboration and Core check it
                // against the member's parameter at the selected receiver
                let open = matches!(self.kind(ty), Kind::Associated(_, _, l, _)
                    if self.tys.list(l).first().is_some_and(|&r| matches!(self.kind(r), Kind::Var(_))));
                if open {
                    self.logical(|s| s.check(given, None));
                } else {
                    self.logical(|s| s.check(given, Some(&Exp { ty, why: None })));
                }
                // the written argument is what the parameter stands for
                // in the callee's types (`types.param.index`), as a
                // logical argument written in a value position is
                if f.generics[offset + i].kind == GenericKind::Logical {
                    arguments[offset + i] = self.value_argument(given);
                }
            }
        }
        self.call_defaults(n, f, &arguments, Some(written_count));
        arguments
    }

    /// Contract entries and ordinary uses share the same inference variables.
    /// A default applies only after the body has had a chance to fix one.
    fn call_defaults(&mut self, n: Node<'r>, f: &FnSig, arguments: &[Ty], written: Option<usize>) {
        for i in f.inherited_generics + written.unwrap_or(0)..f.generics.len() {
            let p = &f.generics[i];
            if p.kind != GenericKind::Type && !p.counts && p.opaque_index.is_none() {
                continue;
            }
            if p.in_contract
                && written.is_none()
                && !self.determined(f, i)
                && Self::fixes(&self.tys, f.ret, i as u32)
                && !self.contract_input(n, f, i as u32)
            {
                self.contract_results.push(ContractResult {
                    call: n.index(),
                    index: i,
                    ty: arguments[i],
                    at: n.span(),
                    function: f.name.clone(),
                    param: p.name.clone(),
                });
            }
            if p.opaque_index.is_some() || p.default.is_none() {
                continue;
            }
            let default =
                (self.cx.sigs.default_of(f.file, p)).map(|ty| self.tys.subst(ty, arguments));
            self.call_defaults.push(CallDefault {
                var: arguments[i],
                default,
                param: p.name.clone(),
                function: f.name.clone(),
                at: n.span(),
            });
        }
    }

    /// A written permission can determine an argument only through its
    /// own slot. Another named argument or an omitted hole cannot do so.
    fn contract_input(&self, n: Node<'r>, f: &FnSig, i: u32) -> bool {
        let Some((_, wrapper)) = self.contract_call.filter(|(call, _)| *call == n.index()) else {
            return false;
        };
        contract_inputs(wrapper, self.text, f).is_ok_and(|slots| {
            f.needs.iter().zip(slots).any(|(slot, arg)| {
                arg.is_some_and(|a| a.kind() != K::Hole)
                    && slot
                        .permission
                        .is_some_and(|p| Self::fixes(&self.tys, f.contract_tys[p].ty, i))
            })
        })
    }

    /// Whether a type fixes a generic argument by ordinary unification.
    /// A projection cannot be inverted to recover its receiver.
    fn fixes(tys: &Types<'_>, t: Ty, i: u32) -> bool {
        match tys.kind(t) {
            Kind::Param(j) => j == i,
            Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => {
                tys.list(l).iter().any(|&t| Self::fixes(tys, t, i))
            }
            Kind::Slice(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => Self::fixes(tys, e, i),
            Kind::Array(a, b) | Kind::Arrow(a, b) => {
                Self::fixes(tys, a, i) || Self::fixes(tys, b, i)
            }
            Kind::FnPtr(l, r, _) => {
                tys.list(l).iter().any(|&t| Self::fixes(tys, t, i)) || Self::fixes(tys, r, i)
            }
            _ => false,
        }
    }

    /// Whether a parameter occurs in an ordinary parameter's type, outside
    /// any associated type (`fn.contract.determined`).
    fn determined(&self, f: &FnSig, i: usize) -> bool {
        f.params
            .iter()
            .any(|p| Self::fixes(&self.tys, p.ty, i as u32))
            || f.written_receiver
                .is_some_and(|t| Self::fixes(&self.tys, t, i as u32))
    }

    // ---- calls -----------------------------------------------------------

    fn args_of(n: Node<'r>) -> Vec<Node<'r>> {
        n.child(K::Args).map(exprs).unwrap_or_default()
    }

    fn builtin_call(&mut self, call: Node<'r>, operand: Node<'r>, op: BuiltinOp) {
        // Neither a primitive type nor its built-in operations are generic.
        // Inspect only the callee path. A method receiver can itself be a
        // generic expression, e.g. values<T>().len().
        let written = if call.kind() == K::MethodCall {
            written_call_args(call)
        } else {
            first_expr(call).and_then(|path| {
                path.children()
                    .filter(|s| s.kind() == K::PathSeg)
                    .find_map(|s| s.child(K::GenericArgs))
            })
        };
        if let Some(written) = written {
            self.report(Diagnostic::new(
                codes::WRONG_COUNT,
                "this operation takes no generic arguments",
                written.span(),
                "remove these generic arguments",
            ));
        }
        self.builtins.insert(call.index(), (op, operand.index()));
    }

    /// A logical argument of a call that only a bound fixes, as `a` in
    /// `via<a: Loc, P: Place<T, a>>(self, c: &P)`: when the bound's
    /// receiver is a type with exactly one implementation of the trait,
    /// the argument is that implementation's (`types.param.index`).
    /// Selection ignores logical arguments (`gen.impl.coherence`), so the
    /// implementation is the one the call would use.
    fn logical_arguments_from_impls(&mut self, f: &FnSig, targs: &[Ty]) {
        for b in &f.bounds {
            let Some(tr) = self.cx.sigs.traits.get(&b.interface) else {
                continue;
            };
            let logical: Vec<Ty> = tr
                .generics
                .iter()
                .zip(&b.arguments)
                .filter(|(g, _)| g.kind == GenericKind::Logical)
                .map(|(_, &t)| self.tys.subst(t, targs))
                .collect();
            if !logical
                .iter()
                .any(|&t| matches!(self.kind(self.shallow(t)), Kind::Var(_)))
            {
                continue;
            }
            let receiver = self.tys.subst(b.receiver, targs);
            let receiver = self.resolved_type(receiver);
            let Kind::Adt(head, _) = self.kind(receiver) else {
                continue;
            };
            let sigs = self.cx.sigs;
            let mut candidates = sigs
                .impls_of_trait
                .get(&b.interface)
                .into_iter()
                .flat_map(|all| all.for_receiver(self.kind(receiver)))
                .map(|id| &sigs.impls[id.0 as usize])
                .filter(|imp| {
                    matches!(sigs.interner.global_kind(imp.self_ty), Kind::Adt(h, _) if h == head)
                });
            let (Some(imp), None) = (candidates.next(), candidates.next()) else {
                continue;
            };
            if imp.interface_indices.len() != logical.len() {
                continue;
            }
            let fresh = self.fresh_args(imp.generics.len());
            let own = self.tys.subst(imp.self_ty, &fresh);
            if !self.unify(receiver, own) {
                continue;
            }
            for (&arg, &index) in logical.iter().zip(&imp.interface_indices) {
                let index = self.tys.subst(index, &fresh);
                self.unify(arg, index);
            }
        }
    }

    /// The layout of an open struct whose module has no implementation is
    /// not known (`mod.spec.complete`): a call of `size_of`, `align_of`,
    /// `layout_size` or `layout_align` at one, at `path`, is an error.
    fn layout_known(&mut self, path: Node<'r>, query: ItemId) {
        let args: Vec<Node<'r>> = path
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
            if crate::unsized_kind(self.cx.sigs, self.kind(ty))
                && !self.cx.reader.is_lang(query, "layout.align")
                && !self.cx.reader.is_lang(query, "layout.fits")
            {
                let name = self.show(ty);
                self.report(crate::unsized_value(&name, arg.span()));
                continue;
            }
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
    }

    fn call(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let expected = self.model_expected.take();
        let payload_expected = self.payload_expected.take();
        let any_expected = self.any_expected.take();
        let Some(callee) = n.children().find(|c| is_expr(c.kind())) else {
            return self.unknown();
        };
        let args = Self::args_of(n);
        if callee.kind() == K::QualifiedExpr {
            return self.qualified_call(n, callee, &args);
        }
        if callee.kind() != K::PathExpr {
            if callee.kind() == K::Splice && self.forwards_signature() {
                // The matched argument pack was validated as a unit in
                // the declaring pass. Check the actual call again, with
                // all concrete parameters, in every emitted sibling.
                return self.sig.ret;
            }
            return self.call_value(n, callee, callee, &args, exp);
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
                        if item.name == "concat"
                            && !self.computing_code
                            && self.cx.reader.std().lang_item("macros.concat") == Some(id)
                        {
                            return self.runtime_concat(last);
                        }
                        if is_layout_fn(&self.cx.reader.unrecorded().world, id) {
                            self.layout_known(callee, id);
                            // In a proof, use the logical layout query named
                            // by the runtime query's postcondition. Resolve
                            // both by language item, including through aliases.
                            if self.logic {
                                let std = self.cx.reader.std();
                                for (runtime, logical) in [
                                    ("mem.size_of", "layout.size"),
                                    ("mem.align_of", "layout.align"),
                                ] {
                                    if std.lang_item(runtime) == Some(id)
                                        && let Some(query) = std.lang_item(logical)
                                        && let Some(&logic) = self.cx.sigs.fn_of_item.get(&query)
                                    {
                                        return self.call_fn(n, logic, last, &args, None);
                                    }
                                }
                            }
                        }
                        self.call_fn(n, fid, last, &args, None)
                    }
                    (ItemKind::Fn, None) => self.unchecked_args(&args),
                    (ItemKind::Macro, _) => self.macro_called(last, &args),
                    // `P(e, ..)`: a declared proposition at its arguments
                    (ItemKind::Prop, _) if self.cx.sigs.props.contains_key(&id) => {
                        self.apply_prop(n, callee, id, &args);
                        self.mk(Kind::Prop)
                    }
                    (ItemKind::Struct, _)
                        if self.cx.sigs.adts.get(&id).is_some_and(|a| a.tuple) =>
                    {
                        self.tuple_struct_literal(n, callee, id, &args, expected)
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
                    _ => self.call_value(n, callee, last, &args, exp),
                }
            }
            Some(Def::Variant(id, i)) => {
                let Some(adt) = self.cx.sigs.adts.get(&id) else {
                    return match self.arm_without_proof(n, def, &args) {
                        Some(proof) => proof,
                        None => self.unchecked_args(&args),
                    };
                };
                let named = self.named_arguments(callee, id);
                let as_expected = named.is_none();
                let (mut targs, model) = self.built_arguments(callee, id, named, expected);
                // a dependent tuple argument of the type expected: the
                // payload is checked against it, so a tuple written there
                // is checked as that dependent tuple (`types.tuple.dependent`),
                // and the name of a function gives its address (`fn.pointer.from`)
                if model.is_none()
                    && as_expected
                    && let Some(t) = payload_expected
                    && let Kind::Adt(of, l) = self.kind(t)
                    && of == id
                {
                    targs = self.tys.list(l).to_vec();
                }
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
                // Resolve S::member from the producer's declared evidence.
                // Repeating inherent lookup at the use could silently pick
                // a different method of the concrete subject.
                if names.len() == 2
                    && let Some(Def::Local(local)) = base
                    && self.f.owner.is_some()
                    && let Some(receiver) = self.f.self_ty
                    && let Some(bounds) = crate::items::subject_bounds(
                        &self.cx.reader,
                        self.cx.sigs,
                        self.file,
                        callee,
                        local.decl,
                    )
                {
                    let mut available = bounds.to_vec();
                    if crate::queries::extend_method_bounds(
                        &self.cx.reader,
                        self.cx.sigs,
                        &mut self.tys,
                        &mut available,
                    )
                    .is_ok()
                    {
                        available.retain(|b| matches!(self.kind(b.receiver), Kind::Param(0)));
                        if let [(fid, bound)] =
                            self.methods_from_bounds(&available, &name).as_slice()
                        {
                            let mut args_at_use = vec![receiver];
                            args_at_use.extend(
                                bound
                                    .arguments
                                    .iter()
                                    .map(|&arg| self.tys.subst(arg, &[receiver])),
                            );
                            return self.call_trait_member(n, last, *fid, &args, &args_at_use);
                        }
                    }
                    self.report(Diagnostic::new(
                        codes::MACRO_STAGE,
                        "cannot resolve the subject's associated function",
                        last.span(),
                        "expected one declared trait bound",
                    ));
                    self.unchecked_args(&args);
                    return self.error_ty();
                }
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
                    if candidates.is_empty() && self.cx.sigs.blanket_methods(&name).is_some() {
                        match self.find_primitive_method(receiver, &shown, &name, last, true) {
                            Method::Fn(fid, selected) => {
                                self.spec_closed_member(last, fid, selected);
                                return self.call_selected_on(
                                    n,
                                    fid,
                                    selected,
                                    last,
                                    &args,
                                    None,
                                    Some(receiver),
                                );
                            }
                            Method::Missing => {
                                self.unchecked_args(&args);
                                return self.error_ty();
                            }
                            _ => {}
                        }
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
                        Kind::Slice(_) | Kind::Array(..) => self
                            .f
                            .owner
                            .and_then(|owner| {
                                self.cx.sigs.impls[owner.0 as usize]
                                    .methods
                                    .iter()
                                    .find(|id| self.cx.sigs.fns[id.0 as usize].name == name)
                                    .map(|id| Method::Fn(*id, None))
                            })
                            .unwrap_or_else(|| {
                                let kind = self.kind(receiver);
                                if self
                                    .cx
                                    .sigs
                                    .primitive_methods
                                    .get(&kind.method_key())
                                    .is_some_and(|ms| ms.contains_key(&name))
                                {
                                    let shown = self.show(receiver);
                                    self.find_primitive_method(receiver, &shown, &name, last, true)
                                } else {
                                    Method::Unknown
                                }
                            }),
                        Kind::Int(_)
                        | Kind::Nat
                        | Kind::LogicInt
                        | Kind::Bool
                        | Kind::Char
                        | Kind::Float(_)
                        | Kind::Tuple(_)
                        | Kind::Std(..) => {
                            let shown = self.show(receiver);
                            self.find_primitive_method(receiver, &shown, &name, last, true)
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
                        Method::Size(member) => self.call_size(n, last, receiver, member, &args),
                        Method::Unknown => self.unchecked_args(&args),
                        Method::Missing => {
                            self.unchecked_args(&args);
                            self.error_ty()
                        }
                    };
                }
                if name == "from" && std_name(base).is_some_and(|(name, _, _)| name == "char") {
                    let u32_ty = self.mk(Kind::Int(IntTy::U32));
                    self.payload_args(n, &args, &[u32_ty], "`char::from`", None);
                    if let [arg] = args.as_slice() {
                        self.builtin_call(n, *arg, BuiltinOp::CharFrom);
                    }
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
                    if let [arg] = args.as_slice() {
                        self.builtin_call(n, *arg, BuiltinOp::FloatFromBits);
                    }
                    return self.mk(Kind::Float(width));
                }
                // Select the same trait implementation for a primitive path
                // and its explicitly qualified form.
                // The built-in from_bits above still takes precedence.
                if let Some((primitive, _, _)) = std_name(base)
                    && let Some(kind) = match primitive {
                        "bool" => Some(Kind::Bool),
                        "char" => Some(Kind::Char),
                        "str" => Some(Kind::Str),
                        "f32" => Some(Kind::Float(32)),
                        "f64" => Some(Kind::Float(64)),
                        "Nat" => Some(Kind::Nat),
                        "Int" => Some(Kind::LogicInt),
                        _ => IntTy::from_name(primitive).map(Kind::Int),
                    }
                {
                    let own = self
                        .cx
                        .sigs
                        .primitive_methods
                        .get(&kind)
                        .is_some_and(|m| m.contains_key(name.as_str()));
                    if matches!(kind, Kind::Int(_))
                        && !own
                        && let Some(fid) = self.model_member(&name)
                    {
                        let receiver = self.mk(kind);
                        return self.call_trait_member(n, last, fid, &args, &[receiver]);
                    }
                    let receiver = self.mk(kind);
                    return match self.find_primitive_method(receiver, primitive, &name, last, true)
                    {
                        Method::Fn(fid, owner) => {
                            self.call_selected(n, fid, owner, last, &args, None)
                        }
                        Method::Member(fid) => {
                            self.call_member_of(n, last, fid, &args, receiver, None)
                        }
                        Method::Unknown | Method::Size(_) => self.unchecked_args(&args),
                        Method::Missing => {
                            self.unchecked_args(&args);
                            self.error_ty()
                        }
                    };
                }
                if let Some(kind) = std_name(base).and_then(|(name, _, _)| match name {
                    "Ptr" => Some(Std::Ptr),
                    "Static" => Some(Std::Static),
                    _ => None,
                }) {
                    let receiver = self.builtin_qualifier(callee, kind);
                    let shown = self.show(receiver);
                    return match self.find_primitive_method(receiver, &shown, &name, last, true) {
                        Method::Fn(fid, owner) => {
                            self.call_selected_on(n, fid, owner, last, &args, None, Some(receiver))
                        }
                        Method::Member(fid) => {
                            self.call_member_of(n, last, fid, &args, receiver, None)
                        }
                        Method::Unknown | Method::Size(_) => self.unchecked_args(&args),
                        Method::Missing => {
                            self.unchecked_args(&args);
                            self.error_ty()
                        }
                    };
                }
                // A source sequence alias fixes its category even when
                // new() has no arguments to infer the type from. Keep
                // the normal static method lookup and argument checks.
                if names.len() >= 2
                    && let Some(Def::Item(id)) = base
                    && let Some((id, owner_type)) = self.static_owner(callee, id)
                {
                    match self.find_method(id, &name, last, true, owner_type) {
                        Method::Fn(fid, owner) => {
                            return self
                                .call_selected_on(n, fid, owner, last, &args, None, owner_type);
                        }
                        Method::Member(fid) => {
                            let receiver = self.owner_or_fresh(id, owner_type);
                            return self.call_member_of(n, last, fid, &args, receiver, None);
                        }
                        Method::Size(member) => {
                            let receiver = self.owner_or_fresh(id, owner_type);
                            return self.call_size(n, last, receiver, member, &args);
                        }
                        Method::Missing => {
                            self.unchecked_args(&args);
                            return self.error_ty();
                        }
                        Method::Unknown => {
                            // a member of `Model`, which every type meets
                            // (`types.logical.model`)
                            if let Some(fid) = self.model_member(&name) {
                                let receiver = self.owner_or_fresh(id, owner_type);
                                return self.call_trait_member(n, last, fid, &args, &[receiver]);
                            }
                        }
                    }
                }
                self.unchecked_args(&args)
            }
            _ => self.call_value(n, callee, last, &args, exp),
        }
    }

    fn static_owner(&mut self, callee: Node<'r>, id: ItemId) -> Option<(ItemId, Option<Ty>)> {
        if self.cx.sigs.adts.contains_key(&id) {
            return Some((id, self.qualifier_type(callee, id)));
        }
        if !self.cx.reader.fragment_alias(id) {
            return None;
        }
        if callee.children().any(|s| s.child(K::GenericArgs).is_some()) {
            self.report(Diagnostic::new(
                codes::MACRO_STAGE,
                "invalid sequence constructor",
                callee.span(),
                "use the declared category without type arguments",
            ));
            return None;
        }
        let ty = self.type_lowerer().alias(id, callee);
        let Kind::Adt(owner, _) = self.kind(ty) else {
            return None;
        };
        Some((owner, Some(ty)))
    }

    /// The type a path's qualifier names, at arguments still to be found where
    /// it writes none.
    fn owner_or_fresh(&mut self, id: ItemId, written: Option<Ty>) -> Ty {
        written.unwrap_or_else(|| {
            let args = self.fresh_args(self.cx.sigs.adts[&id].generics.len());
            let l = self.tys.mk_list(&args);
            self.mk(Kind::Adt(id, l))
        })
    }

    /// The parameters and the result of a size declaration of the type `t`
    /// (`types.logical.size`, `types.snapshot.size`). A run-time type's are
    /// of the snapshots of its values.
    fn size_signature(&mut self, t: Ty, member: SizeMember) -> Option<(Vec<Ty>, Ty)> {
        let Kind::Adt(id, args) = self.kind(t) else {
            return None;
        };
        let adt = &self.cx.sigs.adts[&id];
        let value = |s: &mut Self, t: Ty| match adt.logical {
            true => t,
            false => s.snap(t),
        };
        let args = self.tys.list(args).to_vec();
        let mut params = match member {
            SizeMember::Equation(i) if adt.kind != AdtKind::Struct => {
                let payload = &adt.variants[i as usize].payload;
                let at = |s: &mut Self, t: &Ty| {
                    let t = s.tys.subst(*t, &args);
                    value(s, t)
                };
                payload.iter().map(|t| at(self, t)).collect()
            }
            SizeMember::Equation(_) if adt.logical => {
                let fields = adt.fields.iter().map(|f| self.tys.subst(f.ty, &args));
                fields.collect()
            }
            _ => vec![value(self, t)],
        };
        let nat = self.mk(Kind::Nat);
        for (i, &a) in args.iter().enumerate() {
            if self.holds_param(id, i as u32, &mut vec![]) {
                let a = value(self, a);
                params.push(self.mk(Kind::Arrow(a, nat)));
            }
        }
        let ret = match member {
            SizeMember::Equation(_) => self.mk(Kind::Proof),
            _ => nat,
        };
        Some((params, ret))
    }

    /// Whether a value of the struct, enum or union `id` holds a value of its
    /// type parameter `i`, whose size its own size then counts. `asked` has
    /// the questions this one comes from: a type holds nothing only because
    /// it holds itself.
    fn holds_param(&self, id: ItemId, i: u32, asked: &mut Vec<(ItemId, u32)>) -> bool {
        let adt = &self.cx.sigs.adts[&id];
        let generic = adt.generics.get(i as usize);
        if generic.is_none_or(|g| g.kind != GenericKind::Type) || asked.contains(&(id, i)) {
            return false;
        }
        asked.push((id, i));
        let fields = adt.fields.iter().map(|f| f.ty);
        let payloads = adt.variants.iter().flat_map(|v| v.payload.iter().copied());
        let found = fields
            .chain(payloads)
            .any(|t| self.holds_value(t, i, asked));
        asked.pop();
        found
    }

    /// Whether a value of `t` holds one of the type parameter `i`.
    fn holds_value(&self, t: Ty, i: u32, asked: &mut Vec<(ItemId, u32)>) -> bool {
        let list = |ts| self.tys.list(ts).to_vec();
        match self.kind(t) {
            Kind::Param(j) => i == j,
            Kind::Tuple(ts) | Kind::Std(Std::Snap, ts) => {
                list(ts).into_iter().any(|t| self.holds_value(t, i, asked))
            }
            Kind::Array(t, _) | Kind::Slice(t) => self.holds_value(t, i, asked),
            Kind::Adt(id, args) => (list(args).into_iter().enumerate()).any(|(j, a)| {
                self.holds_value(a, i, asked) && self.holds_param(id, j as u32, asked)
            }),
            _ => false,
        }
    }

    /// A call of a size declaration of the type `t`. Which type and which
    /// declaration is kept for the stages after this one.
    fn call_size(
        &mut self,
        n: Node<'r>,
        name: Node<'r>,
        t: Ty,
        member: SizeMember,
        args: &[Node<'r>],
    ) -> Ty {
        let Some((params, ret)) = self.size_signature(t, member) else {
            return self.unchecked_args(args);
        };
        let Kind::Adt(id, _) = self.kind(t) else {
            unreachable!("a type with a size signature")
        };
        let adt = &self.cx.sigs.adts[&id];
        self.size_visible(name, adt, member);
        let (file, span) = (adt.file, self.cx.reader.item(id).name_span);
        let name = name.text(self.text);
        if args.len() != params.len() {
            let (due, given) = (params.len(), args.len());
            let d = Diagnostic::new(
                codes::WRONG_COUNT,
                format!(
                    "`{name}` takes {due} argument{}, and {given} {} given",
                    if due == 1 { "" } else { "s" },
                    if given == 1 { "is" } else { "are" }
                ),
                n.child(K::Args).map_or(n.span(), |a| a.span()),
                format!("{given} given"),
            )
            .note(format!(
                "the compiler declares `{name}` for `{}`, with a function to `Nat` for each type parameter whose values it holds",
                adt.name
            ));
            let d = self.point(d, file, span, "the type is declared here".into());
            self.report(d);
        }
        for (&a, &ty) in args.iter().zip(&params) {
            self.check_parameter_argument(a, name, ("value", Mode::Val, ty, span, file), false);
        }
        self.unchecked_args(args.get(params.len()..).unwrap_or_default());
        if let Some(path) = first_expr(n) {
            self.exprs.push((path.index(), t));
            let op = BuiltinOp::Size(member);
            self.builtins.insert(n.index(), (op, path.index()));
        }
        ret
    }

    /// An equation is visible where the fields it names are.
    fn size_visible(&mut self, at: Node<'r>, adt: &'r AdtSig, member: SizeMember) {
        if matches!(member, SizeMember::Equation(_)) && adt.kind == AdtKind::Struct {
            for i in 0..adt.fields.len() {
                if !self.field_visible(adt, i) {
                    self.field_not_visible(at, adt, i);
                    return;
                }
            }
        }
    }

    /// The type `Vec<u8>` of a path `Vec<u8>::f` through the item `id`,
    /// where the path writes its arguments.
    fn qualifier_type(&mut self, path: Node<'r>, id: ItemId) -> Option<Ty> {
        let segments: Vec<_> = path.children().filter(|n| n.kind() == K::PathSeg).collect();
        let [.., qualifier, _] = segments.as_slice() else {
            return None;
        };
        let written = qualifier.child(K::GenericArgs)?;
        for term in written.children().filter(|c| c.kind() == K::Block) {
            self.proposition(term);
        }
        Some(
            self.type_lowerer()
                .applied_data(id, Some(written), written.span()),
        )
    }

    /// The type `Static<str>` of a path `Static<str>::f`, `s` the built-in
    /// type that it names. An argument that the path leaves out is inferred.
    fn builtin_qualifier(&mut self, path: Node<'r>, s: Std) -> Ty {
        let segments: Vec<_> = path.children().filter(|n| n.kind() == K::PathSeg).collect();
        let written = segments
            .len()
            .checked_sub(2)
            .and_then(|i| segments[i].child(K::GenericArgs));
        let mut args = match written {
            Some(_) => self.type_lowerer().generic_arguments(written, &[]),
            None => Vec::new(),
        };
        args.truncate(s.params());
        while args.len() < s.params() {
            args.push(self.fresh(VarKind::Any));
        }
        let l = self.tys.mk_list(&args);
        self.mk(Kind::Std(s, l))
    }

    /// Whether a call names a function of a scope trait, of `Period`, or
    /// the `drop` of `Drop`, reported: only `using` calls them
    /// (`ops.using.only`, `ops.using.period.only`) and `Drop`'s `drop` is
    /// never called by name (`values.drop.contract`). The trait is resolved,
    /// aliases included, before its member is looked up.
    fn names_implicit_call(&mut self, interface: ItemId, name: Node<'r>) -> bool {
        let member = name.text(self.text);
        if member == "drop" && Some(interface) == self.cx.sigs.drop_trait {
            self.report(
                Diagnostic::new(
                    codes::SCOPE_CALLED,
                    "`drop` is not called by name",
                    name.span(),
                    "the value would be dropped again where it goes out of scope",
                )
                .help("write `std::mem::drop(x)` to let the value go before its scope ends"),
            );
            return true;
        }
        let items: &[&str] = match member {
            "enter" | "exit" => &["scope", "scope_mut", "during", "during_mut"],
            "begin" | "end" => &["period"],
            _ => return false,
        };
        if !items
            .iter()
            .any(|item| self.cx.reader.is_lang(interface, item))
        {
            return false;
        }
        let (message, label) = match member {
            "enter" | "exit" => (
                format!("{member} is called only by using"),
                "a scope cannot be entered or exited directly",
            ),
            _ => (
                format!("`{member}` is called only by `using`"),
                "a lifetime lasts as long as its `using` block",
            ),
        };
        self.report(
            Diagnostic::new(codes::SCOPE_CALLED, message, name.span(), label).help(
                "write `using place.lend() as r { ... }` to pair entry with cleanup on every exit",
            ),
        );
        true
    }

    fn short_trait_call(
        &mut self,
        n: Node<'r>,
        qualifier: Node<'r>,
        name: Node<'r>,
        interface: ItemId,
        args: &[Node<'r>],
    ) -> Ty {
        if self.names_implicit_call(interface, name) {
            return self.error_ty();
        }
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

    /// Whether `t` is a type with no parameter, projection or unknown in
    /// it, so that the implementations of a trait for it are all known.
    fn known_exactly(&mut self, t: Ty) -> bool {
        let t = self.shallow(t);
        match self.tys.kind(t) {
            Kind::Int(_)
            | Kind::Float(_)
            | Kind::Bool
            | Kind::Char
            | Kind::Str
            | Kind::Nat
            | Kind::LogicInt
            | Kind::Numeral(_)
            | Kind::Never => true,
            Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => (0..self.tys.len(l)).all(|i| {
                let e = self.tys.at(l, i);
                self.known_exactly(e)
            }),
            Kind::Array(e, n) => self.known_exactly(e) && self.known_exactly(n),
            Kind::Slice(e) => self.known_exactly(e),
            _ => false,
        }
    }

    fn qualified_call(&mut self, n: Node<'r>, callee: Node<'r>, args: &[Node<'r>]) -> Ty {
        let Some(m) = self.qualified_member(callee) else {
            self.unchecked_args(args);
            return self.error_ty();
        };
        self.call_trait_member(n, m.name, m.declared, args, &m.actual)
    }

    /// The trait's member that `<T as Tr>::f` names, where something says
    /// that `T` implements `Tr`, or an error.
    fn qualified_member(&mut self, path: Node<'r>) -> Option<QualifiedMember<'r>> {
        let types = path
            .children()
            .filter(|c| is_type_node(c.kind()))
            .collect::<Vec<_>>();
        let [receiver, trait_path] = types.as_slice() else {
            return None;
        };
        let name = path.child(K::Ident)?;
        let Some(Def::Item(interface)) =
            last_segment(*trait_path).and_then(|t| self.cx.reader.def(self.file, t.index()))
        else {
            self.report(Diagnostic::new(
                codes::NO_MEMBER,
                "this qualifier does not name a trait",
                trait_path.span(),
                "expected a trait declaration",
            ));
            return None;
        };
        if self.names_implicit_call(interface, name) {
            return None;
        }
        let Some(tr) = self.cx.sigs.traits.get(&interface) else {
            self.report(Diagnostic::new(
                codes::NO_MEMBER,
                "this qualifier does not name a trait",
                trait_path.span(),
                "expected a trait declaration",
            ));
            return None;
        };
        let receiver_node = *receiver;
        let receiver = self.lower(*receiver);
        let receiver = self.projections_resolved(receiver);
        let arguments = self.trait_arguments(*trait_path, last_args(*trait_path), &tr.generics)?;
        let explicit = self.f.bounds.iter().any(|b| {
            b.interface == interface && b.receiver == receiver && b.arguments == arguments
        });
        let actual = std::iter::once(receiver)
            .chain(arguments.iter().copied())
            .collect::<Vec<_>>();
        let member = tr
            .methods
            .iter()
            .find(|f| self.cx.sigs.fns[f.0 as usize].name == name.text(self.text))
            .copied();
        if explicit && let Some(declared) = member {
            return Some(QualifiedMember {
                name,
                declared,
                actual,
                implementation: None,
            });
        }
        let ordinary = std::iter::once(receiver).chain(
            tr.generics
                .iter()
                .zip(&arguments)
                .filter_map(|(param, arg)| (param.kind == GenericKind::Type).then_some(*arg)),
        );
        let (candidates, only) =
            crate::coherence::candidates(self.cx.sigs, &self.tys, interface, ordinary);
        // Every type has a model. With no written implementation the
        // structural reader supplies it, just as for T::model(s).
        let structural = candidates == 0 && Some(interface) == self.cx.sigs.model_trait;
        let inherited = !explicit
            && !structural
            && candidates != 1
            && (candidates > 1 || !self.f.bounds.is_empty())
            && crate::queries::qualified_evidence(
                &self.cx.reader,
                self.cx.sigs,
                &mut self.tys,
                &self.f,
                &TraitApplication {
                    interface,
                    receiver,
                    arguments,
                },
                candidates > 1,
            )
            .unwrap_or(false);
        // a member of a trait the receiver, known exactly, does not
        // implement: the missing implementation is the error
        let available = explicit || structural || inherited || candidates == 1;
        if member.is_some() && !available && candidates == 0 && self.known_exactly(receiver) {
            let shown = self.show(receiver);
            let trait_name = self.cx.reader.item(interface).name.clone();
            self.report(
                Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    format!("`{shown}` does not implement `{trait_name}`"),
                    receiver_node.span(),
                    format!("`{shown}: {trait_name}` is not satisfied"),
                )
                .help("implement the trait for the type, or call a member it implements"),
            );
            return None;
        }
        if member.is_none() || !available {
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
            return None;
        }
        Some(QualifiedMember {
            name,
            declared: member?,
            actual,
            implementation: only.filter(|_| !explicit),
        })
    }

    fn trait_arguments(
        &mut self,
        qualifier: Node<'r>,
        written: Option<Node<'r>>,
        parameters: &[Generic],
    ) -> Option<Vec<Ty>> {
        // A trait's type and logical arguments occupy the same generic
        // list. A trailing value list belongs to an indexed type and
        // cannot be dropped while selecting an implementation.
        if let Some(values) = qualifier.child(K::ValueArgs) {
            self.report(
                Diagnostic::new(
                    codes::WRONG_COUNT,
                    "a trait qualifier cannot take a parenthesized argument list",
                    values.span(),
                    "unexpected arguments after the trait name",
                )
                .help("write the trait's declared generic arguments between `<` and `>`"),
            );
            return None;
        }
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

    fn call_value(
        &mut self,
        n: Node<'r>,
        callee: Node<'r>,
        at: Node<'r>,
        args: &[Node<'r>],
        exp: Option<&Exp<'r>>,
    ) -> Ty {
        let t = self.check(callee, None);
        if self.computing_code
            && callee.kind() == K::Splice
            && matches!(self.kind(t),Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.variant"))
        {
            if self.logic || n.child(K::GenericArgs).is_some() {
                self.report(*macros::stage(
                    callee,
                    "expected a runtime variant constructor",
                ));
                return self.error_ty();
            }
            for &arg in args {
                if arg.kind() == K::Splice {
                    let ty = self.splice(arg, None, true);
                    if self.keeps(arg) {
                        self.exprs.push((arg.index(), ty));
                    }
                } else {
                    self.check(arg, None);
                }
            }
            // The destination checks the actual enum identity and field
            // types even when a helper supplies the descriptor.
            if let Some(p) = self.sig.params.first()
                && let Kind::Adt(id, params) = self.kind(p.ty)
                && (self.cx.reader.is_lang(id, "macros.enum")
                    || self.cx.reader.is_lang(id, "macros.decl"))
                && let [subject] = self.tys.view().list(params)
            {
                let subject = *subject;
                if exp.is_some_and(|e| {
                    matches!(self.kind(self.shallow(e.ty)), Kind::Std(Std::Snap, _))
                }) {
                    return self.snap(subject);
                }
                if let Some(expected) = exp
                    && let Kind::Associated(tr, _, _, _) = self.kind(self.shallow(expected.ty))
                    && Some(tr) == self.cx.sigs.model_trait
                {
                    if !self
                        .f
                        .generics
                        .first()
                        .is_some_and(|g| g.requires_derived_model(&self.cx.reader, self.file))
                    {
                        self.report(Diagnostic::new(
                            codes::MACRO_STAGE,
                            "opening the subject's model requires `DerivedModel`",
                            callee.span(),
                            "add this bound to the subject",
                        ));
                        return self.error_ty();
                    }
                    return self.model_projection(subject).unwrap_or(subject);
                }
                return subject;
            }
            return self.fresh(VarKind::Any);
        }
        // a parameter of a proof closure, written without its type, is a
        // hypothesis where it is applied: a function would need its type
        if self.logic
            && matches!(self.kind(t), Kind::Var(_))
            && self
                .hypotheses
                .iter()
                .any(|&h| self.shallow(h) == self.shallow(t))
        {
            let proof = self.mk(Kind::Proof);
            self.unify(t, proof);
        }
        // a proof of a `forall` applied to values: a proof of its body at
        // them, whose proposition the kernel finds (`logic.prop.forall`)
        if self.kind(t) == Kind::Proof {
            // each argument is a term, its type as found: a number nothing
            // fixes is a `Nat` (`types.logical`)
            // `_` is a proof, of a premise (`logic.hole`), and so is a
            // closure that is no function of the logic
            let was = std::mem::replace(&mut self.logic, true);
            for a in args {
                if a.kind() == K::Hole || proves(*a) {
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
        if self.f.const_fn && !self.logic {
            self.non_const(at.span(), "a call through a function pointer or closure");
        }
        if let Kind::FnPtr(params, ret, _) = self.kind(self.shallow(t)) {
            return self.call_pointer(n, at, args, (params, ret));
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
                let t = self.check(e, None);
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
        if let Some(actual) = owner_type.or(receiver.map(|r| r.0)) {
            self.unify(self_ty, actual);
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
        self.call_with_rhs(n, fid, at, args, receiver, application, None)
    }

    #[allow(clippy::too_many_arguments)]
    fn call_with_rhs(
        &mut self,
        n: Node<'r>,
        fid: FnId,
        at: Node<'r>,
        args: &[Node<'r>],
        receiver: Option<(Ty, Node<'r>)>,
        application: Option<&[Ty]>,
        checked_rhs: Option<Ty>,
    ) -> Ty {
        let sigs = self.cx.sigs;
        let f = &sigs.fns[fid.0 as usize];
        if self.f.const_fn && !self.logic && !f.logic && !f.erase && !f.const_fn
            // Brackets on arrays and slices are supplied, even when the
            // ordinary check uses the Index or IndexMut signature.
            && !(n.kind() == K::IndexExpr && receiver.is_some_and(|(ty, _)|
                matches!(self.kind(ty), Kind::Array(..) | Kind::Slice(_))))
        {
            self.const_call(at, fid, f);
        }
        if !self.computing_code
            && matches!(f.name.as_str(), "at" | "of" | "new")
            && let Some(Kind::Adt(id, _)) = f.self_ty.map(|t| sigs.interner.global_kind(t))
            && (self.cx.reader.std().lang_item("macros.name") == Some(id)
                || self.cx.reader.std().lang_item("macros.error") == Some(id)
                || self.cx.reader.std().lang_item("macros.var") == Some(id)
                || self.cx.reader.std().lang_item("macros.fragments") == Some(id))
        {
            self.report(Diagnostic::new(
                codes::MACRO_STAGE,
                "this operation computes code",
                at.span(),
                "use it in a macro or its helper",
            ));
            return self.error_ty();
        }
        // Once the callee is known, no argument or inferred type can
        // make a runtime call legal here. Avoid misleading mode errors.
        if self.logic
            && !f.logic
            && !sigs.is_unreachable(fid)
            // Logical code reads a constant's model (`const.use`).
            && self.cx.reader.node(f.file, f.node).kind() != K::ConstItem
            // The target of unfold! has a more specific error (P0249).
            && !self.unfolds.iter().any(|(site, _)| *site == n.index())
        {
            self.report(
                Diagnostic::new(
                    codes::RUNTIME_CALL_IN_LOGIC,
                    "logical code cannot call a runtime function",
                    n.span(),
                    "this call requires runtime code",
                )
                .help("Call a logic fn here, or compute the value in runtime code and pass it in."),
            );
            return self.unchecked_args(args);
        }
        if self
            .trait_of(fid)
            .is_some_and(|interface| self.names_implicit_call(interface, at))
        {
            return self.unchecked_args(args);
        }
        let mut targs = self.call_types(n, f);
        if let Some(application) = application {
            for (v, t) in targs.iter().zip(application) {
                self.unify(*v, *t);
            }
        }
        // whether every proof argument was read: one whose stated
        // proposition this stage does not read yet may still determine a
        // parameter, which elaboration then finds
        let mut all_read = true;
        if f.logic {
            let first = usize::from(receiver.is_none() && f.receiver.is_some());
            all_read =
                self.find_from_proofs(n, f, &mut targs, args.get(first..).unwrap_or_default());
        }
        // A dot selects a method on an owner, but the value passed as self
        // must also satisfy any explicit receiver type in its signature.
        if let Some((rty, rnode)) = receiver
            && let Some(formal) = f.written_receiver.or(f.self_ty)
        {
            let formal = self.tys.subst(formal, &targs);
            // `self: Snap<Self>` at a run-time receiver takes its snapshot
            // (`types.logical.snapshot`): the receiver's type fixes
            // `Self`'s arguments, its indices among them
            if let Kind::Std(Std::Snap, l) = self.kind(formal) {
                let of = self.tys.at(l, 0);
                let given = self.resolved_type(rty);
                if !matches!(self.kind(self.shallow(given)), Kind::Std(Std::Snap, _)) {
                    self.unify(of, given);
                }
            }
            // A shorthand receiver still has the indices fixed by its
            // impl. Method lookup can select the right head but a different
            // index (e.g. a read share calling a whole-grant method).
            if f.written_receiver.is_some() || !self.unify(formal, rty) {
                let why = f.receiver.map(|(_, tok)| Why {
                    file: f.file,
                    span: self.cx.reader.node(f.file, tok).span(),
                    reason: Reason::Param("self"),
                });
                self.expect(rnode, rty, Some(&Exp { ty: formal, why }));
            }
            // whatever makes an indexed place exclusive, an assignment or a
            // loan, holds the whole place to that
            if let Some((Mode::Mut, _)) = f.receiver
                && n.kind() != K::IndexExpr
            {
                let own =
                    (n.kind() == K::MethodCall && self.steps.contains_key(&n.index())).then_some(n);
                self.require_mutable_through(own, rnode, "borrowed by `&mut`");
            }
        }
        // A known receiver can determine method arguments before defaults
        // and class checks, e.g. Self: Source<Value = (A, B)>. The final
        // equality check still diagnoses a conflicting or unresolved input.
        if receiver.is_some() && f.trait_owner.is_some() {
            for e in &f.equalities {
                if let Kind::Associated(_, _, parts, _) = self.tys.kind(e.projection)
                    && self.tys.list(parts).first().copied() == f.self_ty
                {
                    let projection = self.tys.subst(e.projection, &targs);
                    let actual = self.resolved_type(projection);
                    if !matches!(
                        self.kind(actual),
                        Kind::Associated(..) | Kind::Unknown | Kind::Error
                    ) {
                        let expected = self.tys.subst(e.value, &targs);
                        self.unify(expected, actual);
                    }
                }
            }
        }
        // `Type::method(x, ..)` passes the receiver as the first argument
        let mut params: Vec<(&'r str, Mode, Ty, Span, FileId)> = Vec::new();
        if receiver.is_none()
            && let (Some((mode, tok)), Some(self_ty)) =
                (f.receiver, f.written_receiver.or(f.self_ty))
        {
            let span = self.cx.reader.node(f.file, tok).span();
            params.push(("self", mode, self_ty, span, f.file));
        }
        // a parameter written as a logical type argument of a later one
        // is its argument there (`types.param.index`)
        let first = usize::from(receiver.is_none() && f.receiver.is_some());
        let own = args.get(first..).unwrap_or_default();
        let implied = self.implied_places(f, own);
        let values = self.value_arguments(f, own, &implied);
        if f.contract_tys
            .iter()
            .any(|e| Self::mentions(&self.tys, e.ty, Named::Value))
        {
            self.call_values.insert(n.index(), values.clone());
        }
        let closure = self.closure_callee(receiver);
        let (called, declared, declared_in) = closure
            .map_or((f.name.as_str(), f.name_span, f.file), |(name, at)| {
                (name, at, self.file)
            });
        for (i, p) in f.params.iter().enumerate() {
            if implied.contains(&i) {
                continue;
            }
            params.push(match closure {
                // a closure type's parameters have no names
                Some(_) => ("", p.mode, p.ty, declared, declared_in),
                None => (&p.name, p.mode, p.ty, p.span, f.file),
            });
        }
        // All collected expressions share one substitution, including
        // inference from the fixed prefix and result. Leave ordinary
        // calls and the signature table untouched.
        if n.kind() == K::BangExpr
            && let Some(crate::templates::Code::Entry { rest, options, .. }) =
                sigs.macro_code.get(&(f.file.0, f.node))
        {
            if options.is_some() {
                params.pop();
            }
            if let Some(first) = rest
                && *first + 1 == params.len()
                && let Some(last) = params.pop()
            {
                params.resize(args.len().max(*first), last);
            }
        }
        if args.len() != params.len() {
            let added = self.added_arguments(n, args);
            let given = args.len() - added;
            let takes = params.len().saturating_sub(added);
            let d = Diagnostic::new(
                codes::WRONG_COUNT,
                format!(
                    "`{called}` takes {takes} argument{}, and {given} {} given",
                    if takes == 1 { "" } else { "s" },
                    if given == 1 { "is" } else { "are" }
                ),
                n.child(K::Args).map_or(at.span(), |a| a.span()),
                format!("{given} given"),
            );
            let d = self.point(d, declared_in, declared, "declared here".to_string());
            self.report(d);
        }
        // The interface of a closure fixes the types of the places it
        // borrows, and any other argument can be a part of that interface.
        let mut arguments = args.iter().zip(&params).enumerate().collect::<Vec<_>>();
        let written = (0..f.params.len()).filter(|i| !implied.contains(i));
        let places = written.enumerate().filter(|&(_, i)| {
            let closure = |back| {
                i.checked_sub(back)
                    .is_some_and(|i| takes_closure(sigs, f, i))
            };
            closure(1) || closure(2)
        });
        let places: Vec<usize> = places.map(|(i, _)| first + i).collect();
        if !places.is_empty() {
            arguments.sort_by_key(|(pos, _)| places.contains(pos));
        }
        for (pos, (&argument, &(name, mode, formal, span, file))) in arguments {
            if n.kind() == K::BangExpr && self.erased_index(formal) {
                // Each such argument has its own type, including every
                // element in a collection. Keep the actual type on its node.
                self.lent_place(argument, called, (name, mode, span, file), None);
                continue;
            }
            let mut ty = self.tys.subst(formal, &targs);
            if pos >= first {
                ty = self.tys.subst_values(ty, &values);
            }
            // A type that only what follows the call fixes can stand in the
            // way of that interface.
            let known = self.resolved_type(ty);
            if places.contains(&pos) && matches!(self.tys.kind(known), Kind::Associated(..)) {
                let expected = std::mem::replace(&mut ty, self.fresh(VarKind::Any));
                self.closure_places.push((argument, ty, expected));
            }
            if let Some(rhs) = checked_rhs {
                debug_assert_eq!(args.len(), 1);
                self.expect(
                    argument,
                    rhs,
                    Some(&Exp {
                        ty,
                        why: Some(Why {
                            file,
                            span,
                            reason: Reason::Param(name),
                        }),
                    }),
                );
            } else {
                if self.computing_code
                    && mode == Mode::Val
                    && let Kind::Adt(id, parts) = self.kind(formal)
                    && self.cx.reader.is_lang(id, "macros.struct")
                    && let [subject] = self.tys.list(parts)
                    && let Kind::Param(slot) = self.kind(*subject)
                    && let Some(param) = f.generics.get(slot as usize)
                    && self.record_argument(argument, ty, !param.maybe_linear)
                {
                    continue;
                }
                let generic = self.computing_code && matches!(self.kind(formal), Kind::Param(_));
                self.check_parameter_argument(
                    argument,
                    called,
                    (name, mode, ty, span, file),
                    generic,
                );
            }
        }
        self.unchecked_args(args.get(params.len()..).unwrap_or_default());
        // The diagnostic carries an origin, never an arbitrary guest value.
        if self.computing_code
            && f.name == "at"
            && matches!(f.self_ty.map(|ty| sigs.interner.global_kind(ty)), Some(Kind::Adt(id, _)) if self.cx.reader.is_lang(id, "macros.error"))
            && let (Some(arg), [ty]) = (args.first(), targs.as_slice())
            && !matches!(self.kind(self.shallow(*ty)), Kind::Adt(id, _) if self.cx.reader.is_lang(id, "macros.expr") || self.cx.reader.is_lang(id, "macros.struct") || self.cx.reader.is_lang(id, "macros.fn") || self.cx.reader.is_lang(id, "macros.field"))
        {
            self.report(*macros::stage(
                *arg,
                "a macro error needs an expression or declaration input",
            ));
        }
        if self.computing_code
            && targs.iter().any(|&t| self.erased_index(t))
            && self.cx.sigs.macro_code.contains_key(&(f.file.0, f.node))
        {
            self.report(Diagnostic::new(
                codes::MACRO_STAGE,
                "this call requires a named expression type",
                n.span(),
                "use an `Expr` parameter to accept code without naming its type",
            ));
        }
        self.logical_arguments_from_impls(f, &targs);
        // An ordinary argument can determine another type through an
        // associated binding, just like a method receiver. Do not use
        // an unresolved projection to fill a hole. The normal obligation
        // checks still validate the equality after inference.
        for e in &f.equalities {
            if !matches!(self.tys.kind(e.value), Kind::Param(_)) {
                continue;
            }
            let expected = self.tys.subst(e.value, &targs);
            if !matches!(self.kind(expected), Kind::Var(_)) {
                continue;
            }
            let projection = self.tys.subst(e.projection, &targs);
            let actual = self.resolved_type(projection);
            if !matches!(
                self.kind(actual),
                Kind::Associated(..) | Kind::Unknown | Kind::Error | Kind::Var(_)
            ) {
                self.unify(expected, actual);
            }
        }
        if self.f.logic && f.logic && all_read {
            self.undetermined(n, f, &targs);
        }
        self.record_input_indices(n, f, &targs);
        // `*f(..)` is the place that an `f` which returns by a borrow returns
        let borrows = self.f.ret_mode != Mode::Val || f.ret_mode != Mode::Val;
        if self.cx.locals
            || self.logic
            || !f.generics.is_empty()
            || borrows
            || !self.cx.sigs.declaring_methods.is_empty()
            || !self.cx.sigs.declaring_helpers().is_empty()
        {
            self.calls.push((n.index(), fid, targs.clone()));
        } else if self
            .contract_call
            .is_some_and(|(call, _)| call == n.index())
            || self.keeps(n)
        {
            // `f(..) # (..)`: its contract arguments are checked against it,
            // and the names of `let y # (..) = f(..)`
            self.calls.push((n.index(), fid, targs.clone()));
        }
        let ret = self.tys.subst(f.ret, &targs);
        // a named result written as a later one's logical type argument
        // stays `Component`: that part of this same value
        // (`types.tuple.dependent`)
        self.tys.subst_values(ret, &values)
    }

    /// The generic arguments of a logic call that its proof arguments
    /// determine (`logic.call.infer`): each proof parameter's proposition,
    /// as written in the callee, matched against the argument's stated
    /// proposition, as written here. A logical parameter left open is
    /// found as the term at its place; its type, and so the type
    /// parameters in it, by unifying with that term's.
    fn find_from_proofs(
        &mut self,
        n: Node<'r>,
        f: &FnSig,
        targs: &mut [Ty],
        args: &[Node<'r>],
    ) -> bool {
        let open: Vec<bool> = f
            .generics
            .iter()
            .enumerate()
            .map(|(i, g)| {
                g.kind == GenericKind::Logical
                    && g.opaque_index.is_none()
                    && targs
                        .get(i)
                        .is_some_and(|&t| matches!(self.kind(t), Kind::Var(_)))
            })
            .collect();
        if !open.contains(&true) {
            return true;
        }
        let mut all_read = true;
        let mut found: Vec<Option<Node<'r>>> = vec![None; open.len()];
        let mut agreements = Vec::new();
        for (j, (p, &arg)) in f.params.iter().zip(args).enumerate() {
            let Some(due) = p.proof_type else {
                continue;
            };
            let Some(stated) = self.stated_proposition(arg) else {
                all_read &= unparen(arg).kind() == K::Hole;
                continue;
            };
            let due = self.cx.reader.node(f.file, due);
            if let (Some(due), Some(stated)) = (proposition_of(due), proposition_of(stated)) {
                let mut here = vec![None; open.len()];
                self.match_proposition(f, args, due, stated, &open, &mut here);
                // A fact the function needs speaks of its arguments as they
                // came in, and the body may have moved them since. Only the
                // types are read here; elaboration finds the values.
                if self.is_needed_fact(arg) {
                    for (i, at) in here.into_iter().enumerate() {
                        if let Some(at) = at.filter(|&at| !self.binds_inside(at, stated)) {
                            self.unify_logical_type(f, i, at, targs);
                        }
                    }
                    all_read = false;
                    continue;
                }
                // a term that mentions a variable bound inside the
                // proposition is not in scope at the call
                for (i, (slot, at)) in found.iter_mut().zip(here).enumerate() {
                    let Some(at) = at.filter(|&at| !self.binds_inside(at, stated)) else {
                        continue;
                    };
                    match slot {
                        None => *slot = Some(at),
                        // a later place: the obligation that it is the
                        // value that stands (`logic.call.infer.agree`)
                        Some(v) if !self.same_term(*v, at) => {
                            agreements.push((j as u32, i as u32, at.index()));
                        }
                        Some(_) => {}
                    }
                }
            }
        }
        for (i, at) in found.into_iter().enumerate() {
            let Some(at) = at else {
                continue;
            };
            self.unify_logical_type(f, i, at, targs);
            targs[i] = self.value_argument(at);
        }
        if !agreements.is_empty() {
            self.call_agreements.insert(n.index(), agreements);
        }
        all_read
    }

    /// The declared type of `f`'s logical parameter `i` is the type of the
    /// term `at` found for it, which fixes the type parameters in it.
    fn unify_logical_type(&mut self, f: &FnSig, i: usize, at: Node<'r>, targs: &[Ty]) {
        if let (Some(Some(lt)), Some(ty)) = (f.logical_tys.get(i), self.term_type(at)) {
            let lt = self.tys.subst(*lt, targs);
            self.unify(lt, ty);
        }
    }

    /// Whether `arg` names a fact among this function's `needs` entries.
    fn is_needed_fact(&self, arg: Node<'r>) -> bool {
        let [seg] = segments(unparen(arg))[..] else {
            return false;
        };
        let Some(Def::Local(l)) = self.cx.reader.def(self.file, seg.index()) else {
            return false;
        };
        matches!(self.locals.get(&l.decl), Some(local) if matches!(local.origin, Origin::Need))
    }

    /// Whether two terms written in this body are the same as written.
    fn same_term(&self, a: Node<'r>, b: Node<'r>) -> bool {
        let text = self.cx.reader.text(self.file);
        let words = |n: Node<'r>| -> String {
            n.text(text)
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
        };
        words(unparen(a)) == words(unparen(b))
    }

    /// A logical parameter of a logic call in a logic body that nothing
    /// fixes: not written, not by the ordinary arguments' types, not found
    /// from a proof argument, with no default (`logic.call.infer`).
    fn undetermined(&mut self, n: Node<'r>, f: &FnSig, targs: &[Ty]) {
        let Some(i) = f.generics.iter().enumerate().position(|(i, g)| {
            g.kind == GenericKind::Logical
                && g.opaque_index.is_none()
                && g.default.is_none()
                && targs
                    .get(i)
                    .is_some_and(|&t| matches!(self.kind(t), Kind::Var(_)))
        }) else {
            return;
        };
        let name = &f.generics[i].name;
        let d = Diagnostic::new(
            codes::UNDETERMINED_PARAMETER,
            format!("nothing determines `{name}` in this call of `{}`", f.name),
            n.span(),
            format!("`{name}` is not written, and no proof argument finds it"),
        )
        .help(format!(
            "write it in `{}<..>`, or pass a proof whose stated proposition has the form the parameter's has, as written",
            f.name
        ));
        let d = self.point(d, f.file, f.name_span, "declared here".to_string());
        self.report(d);
    }

    /// Reports a type argument of a run-time call that nothing in the
    /// function fixes (`gen.infer.known`). A logic call's is left to
    /// elaboration, which reads it from the proofs given. In a function
    /// with another error, `incomplete`, that error may be the reason.
    fn undetermined_types(
        &mut self,
        span: Span,
        callee: &FnSig,
        arguments: &[Ty],
        incomplete: bool,
    ) -> bool {
        if callee.logic || self.f.logic {
            return false;
        }
        let open: Vec<(&Generic, Ty)> = (callee.generics.iter().zip(arguments))
            .map(|(g, &t)| (g, t))
            .filter(|&(g, t)| g.kind == GenericKind::Type && matches!(self.kind(t), Kind::Var(_)))
            .collect();
        if open.is_empty() {
            return false;
        }
        // the variable, or the first call, that needs a type reports it
        if open.iter().all(|(_, t)| self.open_known.contains(t)) {
            return true;
        }
        self.open_known.extend(open.iter().map(|(_, t)| *t));
        if incomplete {
            return true;
        }
        let names: Vec<String> = open.iter().map(|(g, _)| format!("`{}`", g.name)).collect();
        let result = self.tys.subst(callee.ret, arguments);
        let result = self.final_type(result);
        let mut in_result = Vec::new();
        self.open_parts(result, &mut in_result);
        let shown_open = !in_result.is_empty();
        let d = Diagnostic::new(
            codes::UNDETERMINED_TYPE,
            format!(
                "nothing says which type {} is in this call of `{}`",
                names.join(" or "),
                callee.name
            ),
            span,
            "a type argument is not known",
        );
        let d = if shown_open {
            let shown = self.show(result);
            d.help(format!(
                "The call's result is `{shown}`. State that type in full where the value is bound, with each `_` filled in."
            ))
        } else {
            d.help(format!(
                "write the type in the call, as in `{}<..>`",
                callee.name
            ))
        };
        self.report(d);
        true
    }

    /// Reports the variables whose types inference left open, as in
    /// `let v = None;` (`gen.infer.known`): the first for each open part.
    /// A function with an error may be missing what fixes one.
    fn undetermined_locals(&mut self) {
        if self.f.logic || self.diags.iter().any(|(_, d)| !d.is_warning()) {
            return;
        }
        let mut locals: Vec<(Span, String, Ty)> = (self.locals.values())
            .map(|l| (l.span, l.name.clone(), l.ty))
            .collect();
        locals.sort_by_key(|(span, ..)| span.start);
        for (span, name, ty) in locals {
            let ty = self.final_type(ty);
            // elaboration also fixes the parameters of a proof written as
            // a closure, whose types are open as a whole
            if matches!(self.kind(ty), Kind::Var(_)) {
                continue;
            }
            let mut open = Vec::new();
            self.open_parts(ty, &mut open);
            if open.iter().all(|v| self.open_known.contains(v)) {
                continue;
            }
            self.open_known.extend(open);
            let shown = self.show(ty);
            self.report(
                Diagnostic::new(
                    codes::UNDETERMINED_TYPE,
                    format!("nothing says the whole type of `{name}`"),
                    span,
                    format!("its type is `{shown}` so far"),
                )
                .help("State its type in full here, with each `_` filled in."),
            );
        }
    }

    /// Reports the statements that ignore a value (`ops.statement.value`).
    fn ignored_values(&mut self) {
        for (span, ty) in std::mem::take(&mut self.ignored) {
            let ty = self.final_type(ty);
            // An unnamed result has no source local whose scope exit
            // could enforce the opaque binder's Discard obligation.
            if self.opaque_linear(ty) {
                let shown = self.show(ty);
                self.report(
                    Diagnostic::new(
                        codes::IGNORED_VALUE,
                        "this statement ignores a value",
                        span,
                        format!("`{shown}` cannot be discarded"),
                    )
                    .help("Bind the value and consume it or return it."),
                );
                continue;
            }
            // the checks of linear values report a linear one
            if self.may_be_ignored(ty) || self.linear_ty(ty) {
                continue;
            }
            let shown = self.show(ty);
            let on_purpose = "`let _ =` in front ignores it on purpose";
            // a type that `?` takes apart may hold a failure
            let help = if matches!(self.try_parts(ty), Ok(Some(_))) {
                let or_abort = match self.has_own_method(ty, "or_abort") {
                    true => " or `.or_abort()`",
                    false => "",
                };
                format!("`?`{or_abort} handles a failure, and {on_purpose}.")
            } else {
                format!("Use the value; {on_purpose}.")
            };
            self.report(
                Diagnostic::new(
                    codes::IGNORED_VALUE,
                    "this statement ignores a value",
                    span,
                    format!("nothing uses this `{shown}`"),
                )
                .help(help),
            );
        }
    }

    /// Whether a statement may give a value of type `ty`: `()`, `!`, a
    /// proof, or a tuple of proofs. A type not known here may be one.
    fn may_be_ignored(&mut self, ty: Ty) -> bool {
        match self.kind(ty) {
            Kind::Never | Kind::Proof | Kind::Var(_) | Kind::Unknown | Kind::Error => true,
            // one that may be linear is not discarded either way
            Kind::Param(i) => (self.f.generics.get(i as usize)).is_some_and(|g| g.maybe_linear),
            Kind::Tuple(parts) => {
                let parts = self.tys.list(parts).to_vec();
                parts.into_iter().all(|t| self.may_be_ignored(t))
            }
            _ => false,
        }
    }

    /// The parts of a type that inference left open.
    fn open_parts(&self, t: Ty, out: &mut Vec<Ty>) {
        match self.tys.kind(t) {
            Kind::Var(_) => out.push(t),
            Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => {
                for &t in self.tys.list(l) {
                    self.open_parts(t, out);
                }
            }
            Kind::Slice(e) | Kind::Lent(e, _) => self.open_parts(e, out),
            Kind::Array(a, b) | Kind::Arrow(a, b) => {
                self.open_parts(a, out);
                self.open_parts(b, out);
            }
            Kind::FnPtr(l, r, _) => {
                for &t in self.tys.list(l) {
                    self.open_parts(t, out);
                }
                self.open_parts(r, out);
            }
            _ => {}
        }
    }

    /// Whether `term` names a local declared inside `within`, as a
    /// variable bound by a quantifier of the proposition.
    fn binds_inside(&self, term: Node<'r>, within: Node<'r>) -> bool {
        let span = within.span();
        let reader = &self.cx.reader;
        let mut todo = vec![term];
        while let Some(n) = todo.pop() {
            if n.kind() == K::PathExpr
                && let [seg] = segments(n)[..]
                && let Some(Def::Local(l)) = reader.def(self.file, seg.index())
            {
                let at = reader.node(self.file, l.decl).span();
                if at.start >= span.start && at.end <= span.end {
                    return true;
                }
            }
            todo.extend(n.children().filter(|c| !c.is_token()));
        }
        false
    }

    /// The `@(..)` written for what `arg` names: a parameter or a local of
    /// this body declared with a proof type.
    fn stated_proposition(&self, arg: Node<'r>) -> Option<Node<'r>> {
        let arg = unparen(arg);
        if arg.kind() != K::PathExpr {
            return None;
        }
        let [seg] = segments(arg)[..] else {
            return None;
        };
        let Some(Def::Local(l)) = self.cx.reader.def(self.file, seg.index()) else {
            return None;
        };
        let at = self
            .f
            .params
            .iter()
            .find(|p| p.decl == l.decl)
            .and_then(|p| p.proof_type)
            .or_else(|| self.stated.get(&l.decl).copied())?;
        Some(self.cx.reader.node(self.file, at))
    }

    /// The type of a term written in this body, where it is a name: a
    /// local, or a logical generic of this fn.
    fn term_type(&self, at: Node<'r>) -> Option<Ty> {
        let at = unparen(at);
        if at.kind() != K::PathExpr {
            return None;
        }
        let [seg] = segments(at)[..] else {
            return None;
        };
        let Some(Def::Local(l)) = self.cx.reader.def(self.file, seg.index()) else {
            return None;
        };
        if let Some(local) = self.locals.get(&l.decl) {
            return Some(local.ty);
        }
        let i = self
            .f
            .generics
            .iter()
            .position(|g| g.decl == l.decl && g.kind == GenericKind::Logical)?;
        self.f.logical_tys.get(i).copied().flatten()
    }

    /// Matches `due`, in `f`'s file, against `stated`, in this one
    /// (`logic.call.infer.proposition`): part by part, as written, with
    /// the call's `args` put in for `f`'s parameters. Where `due` names
    /// one of `f`'s `open` logical parameters, the term at that place is
    /// found for it, the first time. At a place where the two differ,
    /// nothing beneath is found.
    fn match_proposition(
        &self,
        f: &FnSig,
        args: &[Node<'r>],
        due: Node<'r>,
        stated: Node<'r>,
        open: &[bool],
        found: &mut [Option<Node<'r>>],
    ) {
        let reader = &self.cx.reader;
        let (due, stated) = (unparen(due), unparen(stated));
        if due.kind() == K::PathExpr
            && let [seg] = segments(due)[..]
            && let Some(Def::Local(l)) = reader.def(f.file, seg.index())
        {
            if let Some(i) = f
                .generics
                .iter()
                .position(|g| g.decl == l.decl && g.kind == GenericKind::Logical)
                && open.get(i) == Some(&true)
                && found[i].is_none()
            {
                found[i] = Some(stated);
            }
            return;
        }
        if due.kind() != stated.kind() {
            return;
        }
        let (dt, st) = (reader.text(f.file), reader.text(self.file));
        let parts = |n: Node<'r>| -> Vec<Node<'r>> { n.children().collect() };
        let (ds, ss) = (parts(due), parts(stated));
        if ds.len() != ss.len() {
            return;
        }
        // the same operator, constructor or name at this place
        // a part that is itself a term is compared by the recursion below,
        // where a parameter matches any term
        for (d, s) in ds.iter().zip(&ss) {
            if d.is_token() != s.is_token() {
                return;
            }
            if d.is_token()
                && (d.kind() != s.kind() || (d.kind() != K::Ident && d.text(dt) != s.text(st)))
            {
                return;
            }
        }
        if due.kind() == K::PathExpr {
            let same = segments(due)
                .iter()
                .zip(segments(stated).iter())
                .all(|(a, b)| {
                    match (
                        reader.def(f.file, a.index()),
                        reader.def(self.file, b.index()),
                    ) {
                        (Some(Def::Local(_)), _) | (_, Some(Def::Local(_))) => false,
                        (x, y) => x.is_some() && x == y,
                    }
                });
            if !same || segments(due).len() != segments(stated).len() {
                return;
            }
        }
        if due.is_token() && due.text(dt) != stated.text(st) {
            return;
        }
        // an application of a parameter is one of what the call passes for it
        if due.kind() == K::CallExpr
            && let [seg] = segments(unparen(ds[0]))[..]
            && let Some(Def::Local(l)) = reader.def(f.file, seg.index())
            && let Some(j) = f.params.iter().position(|p| p.decl == l.decl)
            && !args.get(j).is_some_and(|&a| self.same_term(a, ss[0]))
        {
            return;
        }
        for (d, s) in ds.into_iter().zip(ss) {
            if !d.is_token() {
                self.match_proposition(f, args, d, s, open, found);
            }
        }
    }

    /// What each argument is as a logical type argument
    /// (`types.param.index`): a numeral, a logical generic or a local in
    /// scope; any other argument is left to inference. Empty when no
    /// parameter is written as one.
    fn value_arguments(&mut self, f: &FnSig, args: &[Node<'r>], implied: &[usize]) -> Vec<Ty> {
        let used = |tys: &Types<'r>, t: Ty| Self::mentions(tys, t, Named::Value);
        if !f.params.iter().any(|p| used(&self.tys, p.ty))
            && !used(&self.tys, f.ret)
            && !f.contract_tys.iter().any(|e| used(&self.tys, e.ty))
        {
            return Vec::new();
        }
        let mut args = args.iter().peekable();
        (0..f.params.len())
            .map(|i| match args.next_if(|_| !implied.contains(&i)) {
                Some(&arg) => self.value_argument(arg),
                None => self.unknown(),
            })
            .collect()
    }

    fn value_argument(&mut self, arg: Node<'r>) -> Ty {
        let text = self.cx.reader.text(self.file);
        if let Some(n) = crate::items::numeral_argument(text, arg) {
            return self.mk(Kind::Numeral(n));
        }
        if let Some(decl) = index_binding(&self.cx.reader, self.file, arg) {
            if let Some(i) = self
                .f
                .generics
                .iter()
                .position(|g| g.decl == decl && g.kind == GenericKind::Logical)
            {
                return self.mk(Kind::Param(i as u32));
            }
            // a name `using<k>` gave the block's key is that key
            if let Some(&key) = self.named_scope_keys.get(&decl) {
                return key;
            }
            if self.locals.contains_key(&decl) {
                return self.mk(Kind::LocalTerm(decl));
            }
        }
        self.mk(Kind::ArgTerm(arg.index()))
    }

    /// What each field of `adt` stands for where a field type writes it
    /// as a logical type argument (`types.param.index`); empty when no
    /// field type does.
    fn field_values(
        &mut self,
        adt: &AdtSig,
        mut value: impl FnMut(&crate::items::FieldSig, &mut Self) -> Ty,
    ) -> Vec<Ty> {
        if !adt
            .fields
            .iter()
            .any(|f| Self::mentions(&self.tys, f.ty, Named::Field))
        {
            return Vec::new();
        }
        adt.fields.iter().map(|f| value(f, self)).collect()
    }

    /// Whether the payload of a variant of type `t` is checked against `t`: a
    /// tuple written there may be a dependent tuple, and the name of a function
    /// may give its address.
    fn expects_payload(&self, t: Ty) -> bool {
        Self::mentions(&self.tys, t, Named::Component)
            || matches!(self.kind(t), Kind::Adt(_, l)
                if (self.tys.list(l).iter())
                    .any(|&t| matches!(self.kind(self.shallow(t)), Kind::FnPtr(..))))
    }

    /// Whether `t` writes a named value of the kind `named` as a logical
    /// type argument (`types.param.index`).
    fn mentions(tys: &Types<'r>, t: Ty, named: Named) -> bool {
        match tys.kind(t) {
            Kind::ValueParam(_) => named == Named::Value,
            Kind::FieldParam(_) => named == Named::Field,
            Kind::Component(..) => named == Named::Component,
            Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => {
                tys.list(l).iter().any(|&t| Self::mentions(tys, t, named))
            }
            Kind::Associated(_, _, args, own) => [args, own]
                .into_iter()
                .flat_map(|l| tys.list(l))
                .any(|&t| Self::mentions(tys, t, named)),
            Kind::Array(e, n) => Self::mentions(tys, e, named) || Self::mentions(tys, n, named),
            Kind::Slice(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => Self::mentions(tys, e, named),
            _ => false,
        }
    }

    /// What part `p` of a tuple pattern is in the types of the parts after
    /// it: the local it binds, or for `_` that part, which has no name.
    fn named_part(&mut self, p: Node<'r>) -> Ty {
        match (p.kind(), p.child(K::Ident)) {
            (K::IdentPat, Some(name)) => self.mk(Kind::LocalTerm(name.index())),
            (K::WildPat, _) => self.mk(Kind::LocalTerm(p.index())),
            _ => self.fresh(VarKind::Any),
        }
    }

    fn record_input_indices(&mut self, n: Node<'r>, f: &FnSig, types: &[Ty]) {
        if self.cx.locals {
            let mut fixed = Vec::new();
            for (i, (parameter, &ty)) in f.generics.iter().zip(types).enumerate() {
                if parameter.opaque_index.is_some()
                    && matches!(
                        self.kind(ty),
                        Kind::Param(_) | Kind::ScopedIndex(..) | Kind::LocalTerm(_)
                    )
                {
                    fixed.push(i);
                }
            }
            if !fixed.is_empty() {
                self.call_input_indices.insert(n.index(), fixed);
            }
        }
    }

    fn check_contract_arguments(
        &mut self,
        call: Node<'r>,
        target: FnId,
        types: &[Ty],
        values: &[Ty],
    ) {
        let f = &self.cx.sigs.fns[target.0 as usize];
        let Ok(arguments) = contract_inputs(call, self.text, f) else {
            if let Some(list) = call.child(K::NamedPerms) {
                let labels: Vec<_> = f.needs.iter().map(|e| e.label.as_deref()).collect();
                self.entry_labels(list, &labels, "function", "needs", codes::NO_ENTRY);
            }
            return;
        };
        if let Some(list) = call.child(K::Args) {
            let expected = f.needs.len();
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
        }
        // a proof entry takes a proof; which proposition it proves is the
        // kernel's to check (`fn.contract`)
        for (entry, arg) in f.needs.iter().zip(&arguments) {
            let Some(arg) = *arg else { continue };
            if !entry.proof {
                continue;
            }
            let label = entry.label.as_deref().unwrap_or("proof");
            let proof = self.mk(Kind::Proof);
            self.check_parameter_argument(
                arg,
                &f.name,
                (label, Mode::Val, proof, entry.span, f.file),
                false,
            );
        }
        for need in f
            .needs
            .iter()
            .filter_map(|q| q.permission.map(|i| &f.contract_tys[i]))
        {
            let Some(arg) = arguments[need.position].filter(|a| a.kind() != K::Hole) else {
                continue;
            };
            let entry = &f.needs[need.position];
            let label = entry.label.as_deref().unwrap_or("permission");
            let ty = self.tys.subst(need.ty, types);
            let ty = self.tys.subst_values(ty, values);
            self.check_parameter_argument(
                arg,
                &f.name,
                (label, need.mode, ty, entry.span, f.file),
                false,
            );
        }
    }

    fn check_parameter_argument(
        &mut self,
        a: Node<'r>,
        fname: &str,
        (pname, mode, ty, span, file): (&'r str, Mode, Ty, Span, FileId),
        generic: bool,
    ) -> Ty {
        let exp = Exp {
            ty,
            why: Some(Why {
                file,
                span,
                reason: if generic {
                    Reason::GenericParam(pname)
                } else {
                    Reason::Param(pname)
                },
            }),
        };
        let parameter = (pname, mode, span, file);
        self.lent_group(a, fname, parameter, Some(exp))
    }

    /// The argument `a`: a value or a place, or the places
    /// `(&mut p, &mut q)` where one place of a tuple type is taken, or
    /// `Merged(&mut p, &mut q)` where one of a `Merged` is (`perm.merged`).
    /// Each part is lent as the parameter takes the whole
    /// (`values.place.tuple`).
    fn lent_group(
        &mut self,
        a: Node<'r>,
        fname: &str,
        parameter: (&'r str, Mode, Span, FileId),
        exp: Option<Exp<'r>>,
    ) -> Ty {
        let merged = self.merged_call(a);
        if parameter.1 == Mode::Val || merged.is_none() && !is_place_tuple(a) {
            return self.lent_place(a, fname, parameter, exp.as_ref());
        }
        let parts = match merged {
            Some(_) => Self::args_of(a),
            None => exprs(a),
        };
        // the places stand in the types of the later parts for the names of
        // the components they are passed for (`types.tuple.dependent`)
        let whole = exp.as_ref().map(|e| self.resolved_type(e.ty));
        let stated = if merged.is_none() {
            whole.filter(|&ty| Self::mentions(&self.tys, ty, Named::Component))
        } else {
            None
        };
        let ty = match stated {
            Some(ty) => {
                let values: Vec<Ty> = parts
                    .iter()
                    .map(|&part| {
                        let place = match part.kind() {
                            K::RefExpr => exprs(part).first().copied().unwrap_or(part),
                            _ => part,
                        };
                        self.value_argument(place)
                    })
                    .collect();
                Some(self.tys.subst_components(ty, &values))
            }
            None => whole,
        };
        let expected = match ty.map(|ty| self.kind(self.shallow(ty))) {
            Some(Kind::Tuple(l)) if merged.is_none() && self.tys.list(l).len() == parts.len() => {
                self.tys.list(l).to_vec()
            }
            Some(Kind::Adt(id, l)) if merged == Some(id) => self.tys.list(l).to_vec(),
            _ => vec![],
        };
        let why = exp.as_ref().and_then(|e| e.why.clone());
        let mut tys = Vec::with_capacity(parts.len());
        for (i, part) in parts.into_iter().enumerate() {
            let part_exp = expected.get(i).map(|&ty| Exp {
                ty,
                why: why.clone(),
            });
            let proof = expected
                .get(i)
                .is_some_and(|&ty| self.kind(self.shallow(ty)) == Kind::Proof);
            tys.push(if proof {
                self.lent_proof(part, parameter, part_exp.as_ref())
            } else {
                self.lent_group(part, fname, parameter, part_exp)
            });
        }
        let l = self.tys.mk_list(&tys);
        let t = self.mk(match merged {
            Some(id) => Kind::Adt(id, l),
            None => Kind::Tuple(l),
        });
        let whole_exp = ty.map(|ty| Exp { ty, why });
        self.expect(a, t, whole_exp.as_ref());
        let t = stated.unwrap_or(t);
        if self.cx.locals {
            let t = self.resolved_type(t);
            self.exprs.push((a.index(), t));
        }
        t
    }

    /// A proof in a tuple of places (`values.place.tuple.proofs`).
    fn lent_proof(
        &mut self,
        part: Node<'r>,
        (pname, mode, span, file): (&'r str, Mode, Span, FileId),
        exp: Option<&Exp<'r>>,
    ) -> Ty {
        if mode == Mode::Mut {
            let d = Diagnostic::new(
                codes::WRONG_MODE,
                "a tuple of places passed by `&mut` cannot carry a proof",
                part.span(),
                "the callee could change what this is about",
            )
            .help("pass one place that holds the whole tuple");
            let d = self.point(d, file, span, format!("`{pname}` is taken by `&mut`"));
            self.report(d);
        }
        if part.kind() != K::RefExpr {
            return self.check(part, exp);
        }
        let Some(&proof) = exprs(part).first() else {
            return self.unknown();
        };
        if mode != Mode::Mut {
            self.report(
                Diagnostic::new(
                    codes::WRONG_MODE,
                    "a proof is passed by value",
                    part.span(),
                    "a proof cannot be borrowed",
                )
                .help("write it without the borrow"),
            );
        }
        self.check(proof, exp)
    }

    /// `Merged` where `a` is `Merged(p, q)`.
    fn merged_call(&self, a: Node<'r>) -> Option<ItemId> {
        if a.kind() != K::CallExpr || Self::args_of(a).len() != 2 {
            return None;
        }
        let path = first_expr(a).filter(|p| p.kind() == K::PathExpr)?;
        let Some(Def::Item(id)) = self
            .cx
            .reader
            .def(self.file, segments(path).last()?.index())
        else {
            return None;
        };
        (self.cx.sigs.adts.get(&id)?.merged).then_some(id)
    }

    /// The argument `a`, or one part of it, for a parameter passed in `mode`:
    /// a value, or a borrow of a place in that mode. Its type.
    fn lent_place(
        &mut self,
        a: Node<'r>,
        fname: &str,
        (pname, mode, span, file): (&'r str, Mode, Span, FileId),
        exp: Option<&Exp<'r>>,
    ) -> Ty {
        let is_ref = a.kind() == K::RefExpr;
        let is_mut = is_ref && a.child(K::Mut).is_some();
        // a string literal is passed by `&` with no `&` (`text.lit.bare`)
        let bare = a.kind() == K::Lit && a.child(K::Str).is_some()
            || self.forwarded_name(a)
            || (self.computing_code
                && a.kind() == K::FieldExpr
                && fname == "of"
                && exp.is_some_and(|e| self.kind(self.shallow(e.ty)) == Kind::Str)
                && self.cx.reader.std().in_std(self.cx.reader.module(file)));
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
        // what a call returns by is known once it is checked, and a name
        // that is a borrow is one already (`refs.reborrow`)
        let reborrowed = written == Mode::Val && mode != Mode::Val;
        let early = match inner {
            Some(e) if reborrowed => Some(self.check_place(e, exp, mode == Mode::Mut)),
            _ => None,
        };
        let held = inner.filter(|_| reborrowed).and_then(|e| self.borrowed(e));
        let written = match held {
            Some(held) if held == mode || mode == Mode::Shr => mode,
            Some(held) => held,
            None => written,
        };
        if written != mode {
            self.wrong_mode(a, inner, fname, pname, mode, written, file, span);
        }
        let Some(e) = inner else {
            return self.unknown();
        };
        let t = match early {
            Some(t) => t,
            None => self.check_place(e, exp, written == Mode::Mut),
        };
        if is_ref && !self.is_place(e) && !(written == Mode::Shr && self.witness_splice(e)) {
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
        // Contract names have no `mut` syntax. An owned permission
        // may be lent exclusively, just as in implicit lookup. This
        // does not allow reassignment or upgrading a shared loan.
        if written == Mode::Mut
            && mode == Mode::Mut
            && !(e.kind() == K::PathExpr
                && self.root(e).is_some_and(|(_, local)| {
                    local.origin == Origin::ContractPermission && local.mode == Mode::Val
                }))
        {
            self.require_mutable(e, "borrowed by `&mut`");
        }
        t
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
            // a name held by `&` cannot be lent by `&mut` either
            (Mode::Mut, Mode::Shr) if arg.kind() == K::RefExpr => d.fix(
                "borrow it exclusively",
                Span::new(start, inner_start),
                "&mut ",
            ),
            _ => d,
        };
        self.report(d);
    }

    /// Whether a trait's declaration can be named here, so that an import
    /// could bring it into scope.
    fn trait_nameable(&self, trait_id: ItemId) -> bool {
        let tr = self.cx.reader.item(trait_id);
        self.visible(tr.vis, tr.file)
    }

    /// Whether a trait's methods are out of reach of an unqualified call at
    /// `at`: the trait is not in scope there, and no bound gives it for the
    /// receiver (`mod.method.outside`). A trait that is private to other code
    /// is in scope nowhere else, in every program.
    fn trait_hidden(&self, trait_id: ItemId, at: Node<'r>, receiver: Option<Ty>) -> bool {
        let reader = self.cx.reader;
        let out_of_scope = !self.trait_nameable(trait_id)
            || reader.organized(self.file)
                && !reader.trait_in_scope(self.file, at.span(), trait_id);
        out_of_scope
            && !self
                .f
                .bounds
                .iter()
                .any(|bound| bound.interface == trait_id && receiver == Some(bound.receiver))
    }

    /// The candidates that an unqualified call at `at` reaches, or the trait
    /// that an import would bring into scope to reach one. When only traits
    /// private to other code supply the method, one of theirs is left, for
    /// the call to say that it is not visible.
    fn methods_in_scope(
        &self,
        candidates: &[(FnId, Option<ImplId>)],
        at: Node<'r>,
        receiver: Option<Ty>,
    ) -> Result<Vec<(FnId, Option<ImplId>)>, ItemId> {
        let (mut found, mut private) = (vec![], None);
        let mut importable = None;
        for &method in candidates {
            match self.supplying_trait(method) {
                Some(id) if self.trait_hidden(id, at, receiver) => {
                    if self.trait_nameable(id) {
                        importable.get_or_insert(id);
                    } else {
                        private.get_or_insert(method);
                    }
                }
                _ => found.push(method),
            }
        }
        // A loose example can also call methods without an import.
        // Only fall back to those candidates if none is in scope by
        // the ordinary rules. Otherwise adding an unrelated library
        // trait silently makes a previously unambiguous call ambiguous.
        let reader = self.cx.reader;
        if found.len() > 1 && !reader.organized(self.file) {
            let in_scope = |method| {
                self.supplying_trait(method).is_none_or(|id| {
                    reader.trait_in_scope(self.file, at.span(), id)
                        || self
                            .f
                            .bounds
                            .iter()
                            .any(|b| b.interface == id && receiver == Some(b.receiver))
                })
            };
            if found.iter().copied().any(in_scope) {
                found.retain(|&method| in_scope(method));
            }
        }
        match importable {
            Some(id) if found.is_empty() => Err(id),
            _ if found.is_empty() => Ok(private.into_iter().collect()),
            _ => Ok(found),
        }
    }

    /// The trait whose implementation supplies a method found for a
    /// concrete type; none for an inherent method.
    fn supplying_trait(&self, (id, owner): (FnId, Option<ImplId>)) -> Option<ItemId> {
        let sigs = self.cx.sigs;
        let owner = owner.or(sigs.fns[id.0 as usize].owner)?;
        match sigs.impls[owner.0 as usize].interface {
            Some((Def::Item(id), _)) => Some(id),
            _ => None,
        }
    }

    /// An accessible inherent method takes precedence over trait methods
    /// (`mod.method.clash`), in every program.
    fn prefer_inherent(&self, found: &mut Vec<(FnId, Option<ImplId>)>, associated: bool) {
        let sigs = self.cx.sigs;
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

    fn trait_not_in_scope(&mut self, id: ItemId, name: &str, at: Node<'r>) {
        let tr = self.cx.reader.item(id);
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
        let receiver_matches = |implementation: &crate::items::ImplSig| {
            receiver.is_none_or(|r| {
                crate::coherence::receiver_may_match(sigs, &self.tys, implementation.self_ty, r)
            })
        };
        let mut candidates: Vec<_> = sigs
            .adt_methods
            .get(&adt)
            .and_then(|methods| methods.get(name))
            .into_iter()
            .flatten()
            .filter(|(iid, _)| receiver_matches(&sigs.impls[iid.0 as usize]))
            .map(|&(_, method)| method)
            .collect();
        let blankets = sigs.blanket_methods(name);
        candidates.extend(blankets.into_iter().flatten().copied());
        // a trait to import is found again below, past the other sources
        let mut found = self
            .methods_in_scope(&candidates, at, receiver)
            .unwrap_or_default();
        let a = &sigs.adts[&adt];
        let size = match associated {
            true => self.size_member(adt, name),
            false => None,
        };
        if size.is_some() {
            // a function that is private to its module is not in the way
            found.retain(|(f, _)| self.reaches(*f));
        }
        self.prefer_inherent(&mut found, associated);
        if blankets.is_some()
            && found.len() > 1
            && let Some(r) = receiver
        {
            found.retain(|&m| self.method_holds(r, m));
        }
        match found.as_slice() {
            [] if associated && self.model_member(name).is_some() => Method::Unknown,
            // the size of the type's values and its equations
            // (`types.logical.size`, `types.snapshot.size`)
            [] if let Some(member) = size => Method::Size(member),
            [] => {
                // Recover the missing-import diagnostic even for an incomplete
                // implementation whose public methods were unavailable to index.
                let missing_trait = sigs
                    .impls_of
                    .get(&adt)
                    .into_iter()
                    .flatten()
                    .find_map(|iid| {
                        let implementation = &sigs.impls[iid.0 as usize];
                        let Some((Def::Item(trait_id), _)) = &implementation.interface else {
                            return None;
                        };
                        (receiver.is_none_or(|r| {
                            crate::coherence::receiver_may_match(
                                sigs,
                                &self.tys,
                                implementation.self_ty,
                                r,
                            )
                        }) && self.trait_hidden(*trait_id, at, receiver)
                            && sigs.traits.get(trait_id).is_some_and(|tr| {
                                tr.methods
                                    .iter()
                                    .any(|f| sigs.fns[f.0 as usize].name == name)
                            }))
                        .then_some(*trait_id)
                    });
                if let Some(id) = missing_trait {
                    self.trait_not_in_scope(id, name, at);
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
                // A rejected declaration batch has no lookup table. Do
                // not diagnose missing names on those subjects until the
                // declaration error is repaired.
                if supplied || sigs.incomplete_members(adt) {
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
                d = if associated && name == "measure" {
                    d.help(format!(
                        "use `{}::measure_by`, with a function to `Nat` for each type parameter whose values it holds",
                        a.name
                    ))
                } else if methods.is_empty() {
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
                let reader = &self.cx.reader;
                let module = reader.item(adt).module;
                let own = |(f, owner): &(FnId, Option<ImplId>)| {
                    if owner.is_some() {
                        return false;
                    }
                    let sig = &sigs.fns[f.0 as usize];
                    reader.module(sig.file) == module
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
        receiver: Ty,
        shown: &str,
        name: &str,
        at: Node<'r>,
        associated: bool,
    ) -> Method {
        let sigs = self.cx.sigs;
        let receiver = self.zonk(receiver);
        let mut candidates = sigs
            .primitive_methods
            .get(&self.kind(receiver).method_key())
            .and_then(|m| m.get(name))
            .cloned()
            .unwrap_or_default();
        let blankets = sigs.blanket_methods(name);
        if !matches!(self.kind(receiver), Kind::Param(_)) {
            candidates.extend(blankets.into_iter().flatten().copied());
        }
        // The key of a sequence, a tuple or a library type leaves out the
        // types in it, so a name can have methods of `[u8]` and of `[u16]`
        // here (`mod.method.clash`).
        candidates.retain(|(fid, owner)| {
            owner
                .or(sigs.fns[fid.0 as usize].owner)
                .is_none_or(|owner| {
                    let head = sigs.impls[owner.0 as usize].self_ty;
                    crate::coherence::receiver_may_match(sigs, &self.tys, head, receiver)
                })
        });
        let mut found = match self.methods_in_scope(&candidates, at, Some(receiver)) {
            Ok(found) => found,
            // Only a dot call needs the trait in scope. `u8::truncate(x)`
            // reaches any trait that can be named here.
            Err(_) if associated => candidates
                .iter()
                .copied()
                .filter(|&c| {
                    self.supplying_trait(c)
                        .is_none_or(|id| self.trait_nameable(id))
                })
                .collect(),
            Err(id) => {
                self.trait_not_in_scope(id, name, at);
                return Method::Missing;
            }
        };
        if found.is_empty() {
            // RFC 0003 conversions and universal place/static accessors are
            // outside this stage's concrete declaration coverage.
            let sequence = matches!(
                self.kind(receiver),
                Kind::Array(..) | Kind::Slice(_) | Kind::Str
            );
            if matches!(name, "lend" | "lend_mut" | "acquire" | "release")
                || !sequence && matches!(name, "truncate" | "narrow" | "try_from")
            {
                return Method::Unknown;
            }
            self.report(Diagnostic::new(
                codes::NO_MEMBER,
                format!("`{}` has no method `{name}`", shown),
                at.span(),
                "no such method",
            ));
            return Method::Missing;
        }
        self.prefer_inherent(&mut found, associated);
        if blankets.is_some() && found.len() > 1 {
            found.retain(|&m| self.method_holds(receiver, m));
        }
        let methods = &found;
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
        let elem = self.for_item(n, head);
        if let Some(iter) = self.for_iterator.take() {
            self.iterator_calls(n, iter);
        }
        elem
    }

    /// The item a `for` loop's head yields; the iterator it steps, when
    /// the head is one, goes to `for_iterator` (`ops.for.iter`,
    /// `ops.for.place`).
    fn for_item(&mut self, n: Node<'r>, head: Node<'r>) -> Option<Ty> {
        // Only a named iterator place may be stepped in place. Neither
        // kind of head invokes a conversion or enters a lending scope.
        let receiver = if head.kind() == K::RefExpr {
            let inner = first_expr(head)?;
            let value = self.check(inner, None);
            if head.child(K::Mut).is_none() || !self.is_place(inner) {
                self.report(Diagnostic::new(codes::GENERIC_REQUIREMENT,
                    "a borrowed loop head must be a mutable iterator place",head.span(),
                    "use an iterator value or `&mut` on an existing iterator")
                    .help("to borrow a collection, open an explicit `using` block and iterate over the handle's iterator"));
                return Some(self.error_ty());
            }
            self.require_mutable(inner, "stepped in place");
            value
        } else {
            self.check(head, None)
        };
        // An immutable compile-time argument pack yields values, never
        // a mutable iterator place. Keep the same Option<Item> annotation
        // on `in` as a normal loop without inventing Iterator evidence.
        if self.computing_code
            && head.kind() != K::RefExpr
            && let Kind::Adt(id, args) = self.tys.kind(self.shallow(receiver))
            && self.cx.reader.std().lang_item("macros.const_array") == Some(id)
            && let [item] = self.tys.list(args)
        {
            let item = *item;
            if self.cx.locals
                && let Some(at) = n.child(K::In)
                && let Some(option) = self.cx.reader.std().lang_item("option")
            {
                let ty = self.mk(Kind::Adt(option, args));
                self.exprs.push((at.index(), ty));
            }
            return Some(item);
        }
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
        self.absorb(receiver);
        let receiver = self.zonk(receiver);
        let found = crate::queries::iteration_item(
            &self.cx.reader,
            self.cx.sigs,
            &mut self.tys,
            &self.f,
            receiver,
        );
        match found {
            Ok(Some(item)) => {
                self.for_iterator = Some(receiver);
                return Some(item);
            }
            Err(_) => return None,
            Ok(None) => {}
        }
        let shown = self.show(receiver);
        self.report(
            Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!("cannot iterate over `{shown}`"),
                head.span(),
                "the loop head must implement `std::iter::Iterator`",
            )
            .help("pass an iterator directly or call `.into_iter()` explicitly on a convertible value"),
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
        let Some(iterator) = self.cx.reader.std().lang_item("iterator") else {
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
        if !self.cx.reader.is_lang(id, "range") {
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

    /// For a type a `let` states that holds a `Some` (`gen.some.let`): the
    /// type its initializer is checked against, each binder a variable,
    /// and the local's type, each binder a type parameter of its own in
    /// the extended scope, with its bound. `None` when it holds no `Some`.
    fn let_some(&mut self, t: Ty, written: Node<'r>, local: Option<&str>) -> Option<(Ty, Ty)> {
        let mut somes = Vec::new();
        self.somes_in(t, &mut somes);
        if somes.is_empty() {
            return None;
        }
        let span = written.span();
        let mut names = crate::items::written_some_binders(&self.cx.reader, self.file, written)
            .into_iter()
            .map(|t| {
                self.cx
                    .reader
                    .node(self.file, t)
                    .text(self.text)
                    .to_string()
            })
            .collect::<Vec<_>>()
            .into_iter();
        let mut vars = Vec::new();
        let mut params = Vec::new();
        for &some in &somes {
            let Kind::Some(binders, _) = self.kind(some) else {
                continue;
            };
            let hidden: Vec<Ty> = self.tys.list(binders).to_vec();
            let first = self.f.generics.len() as u32;
            let opened: Vec<Ty> = (0..hidden.len() as u32)
                .map(|i| self.mk(Kind::Param(first + i)))
                .collect();
            let fresh: Vec<Ty> = hidden.iter().map(|_| self.fresh(VarKind::Any)).collect();
            for (i, &h) in hidden.iter().enumerate() {
                let flags = match self.kind(h) {
                    Kind::Hidden(_, flags) => flags,
                    _ => 0,
                };
                let name = names.next().unwrap_or_else(|| binder_name(0, i as u32));
                let name = match local {
                    Some(local) => format!("{name} of {local}"),
                    None => name,
                };
                self.f.to_mut().generics.push(crate::items::Generic {
                    decl: u32::MAX,
                    name,
                    kind: crate::items::GenericKind::Type,
                    opaque_index: None,
                    maybe_linear: flags & HIDDEN_LINEAR != 0,
                    maybe_local: flags & HIDDEN_LOCAL != 0,
                    copy: flags & HIDDEN_COPY != 0,
                    logical: flags & HIDDEN_LOGICAL != 0,
                    literal: false,
                    bound_nodes: Vec::new(),
                    default: None,
                    in_contract: false,
                    counts: false,
                    closed: false,
                });
            }
            // what each binder's bound gives its type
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
                                node: u32::MAX,
                            });
                        }
                        _ => {}
                    }
                }
            }
            self.let_somes.push((
                span,
                some,
                opened
                    .iter()
                    .zip(&fresh)
                    .map(|(&o, &v)| {
                        let Kind::Param(i) = self.kind(o) else {
                            unreachable!()
                        };
                        (i, v)
                    })
                    .collect(),
            ));
            vars.push(fresh);
            params.push(opened);
        }
        let checked = self.somes_replaced(t, &mut vars.into_iter());
        let bound = self.somes_replaced(t, &mut params.into_iter());
        Some((checked, bound))
    }

    /// The `Some` types in `t`, in order.
    fn somes_in(&self, t: Ty, out: &mut Vec<Ty>) {
        match self.kind(t) {
            Kind::Some(..) => out.push(t),
            Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) | Kind::Associated(_, _, l, _) => {
                for p in self.tys.list(l).to_vec() {
                    self.somes_in(p, out);
                }
            }
            Kind::FnPtr(l, r, _) => {
                for p in self.tys.list(l).to_vec() {
                    self.somes_in(p, out);
                }
                self.somes_in(r, out);
            }
            Kind::Lent(t, _) | Kind::Entry(t, _) => self.somes_in(t, out),
            Kind::Array(e, _) | Kind::Slice(e) => self.somes_in(e, out),
            _ => {}
        }
    }

    /// `t` with each `Some` in it replaced by its body at the next types of
    /// `by`, in order.
    fn somes_replaced(&mut self, t: Ty, by: &mut impl Iterator<Item = Vec<Ty>>) -> Ty {
        let each = |s: &mut Self, l: List, by: &mut _| {
            let parts: Vec<Ty> = s.tys.list(l).to_vec();
            let parts: Vec<Ty> = parts.into_iter().map(|p| s.somes_replaced(p, by)).collect();
            s.tys.mk_list(&parts)
        };
        let k = match self.kind(t) {
            Kind::Some(_, body) => {
                let types = by.next().unwrap_or_default();
                return crate::items::instantiate(&mut self.tys, body, &types, 0);
            }
            Kind::Tuple(l) => Kind::Tuple(each(self, l, by)),
            Kind::Adt(i, l) => Kind::Adt(i, each(self, l, by)),
            Kind::Std(s, l) => Kind::Std(s, each(self, l, by)),
            Kind::Associated(i, m, l, own) => Kind::Associated(i, m, each(self, l, by), own),
            Kind::FnPtr(l, r, ext) => {
                Kind::FnPtr(each(self, l, by), self.somes_replaced(r, by), ext)
            }
            Kind::Lent(t, m) => Kind::Lent(self.somes_replaced(t, by), m),
            Kind::Entry(t, m) => Kind::Entry(self.somes_replaced(t, by), m),
            Kind::Array(e, n) => Kind::Array(self.somes_replaced(e, by), n),
            Kind::Slice(e) => Kind::Slice(self.somes_replaced(e, by)),
            _ => return t,
        };
        self.mk(k)
    }

    /// The hidden types of the `Some` types `let`s state, once the body is
    /// typed: each meeting its binder's bound (`gen.some.hide`). Each
    /// binder's parameter, with its hidden type.
    fn let_hidden(&mut self) -> Vec<(u32, Ty)> {
        let mut out = Vec::new();
        let lets = std::mem::take(&mut self.let_somes);
        for &(span, some, ref binders) in &lets {
            let hidden: Vec<Ty> = binders.iter().map(|&(_, v)| self.final_type(v)).collect();
            if hidden
                .iter()
                .any(|h| matches!(self.kind(*h), Kind::Var(_) | Kind::Unknown | Kind::Error))
            {
                continue;
            }
            if let Kind::Some(list, _) = self.kind(some) {
                self.hidden_witnesses(span, some, list, &hidden);
            }
            out.extend(binders.iter().map(|&(p, _)| p).zip(hidden));
        }
        self.let_somes = lets;
        out
    }

    /// Make each opaque type of `f`'s own result, at its own parameters, a
    /// variable in what a returned value is checked against
    /// (`gen.some.hide`).
    fn hide_in_result(&mut self, f: FnId) {
        if self.sig.opaques.is_empty() {
            return;
        }
        self.hiding = (0..self.sig.opaques.len())
            .map(|_| self.fresh(VarKind::Any))
            .collect();
        self.hiding_fn = Some(f);
        self.ret = self.hidden_as(self.f.ret, f, &self.hiding.clone());
    }

    /// `t` with each opaque type of `f` at the scope's own parameters
    /// replaced by its type in `by`.
    fn hidden_as(&mut self, t: Ty, f: FnId, by: &[Ty]) -> Ty {
        let each = |s: &mut Self, l: List| {
            let parts: Vec<Ty> = s.tys.list(l).to_vec();
            let parts: Vec<Ty> = parts.into_iter().map(|p| s.hidden_as(p, f, by)).collect();
            s.tys.mk_list(&parts)
        };
        let k = match self.tys.kind(t) {
            Kind::Opaque(g, k, l) if g == f => {
                let own = (0..self.tys.list(l).len())
                    .all(|i| matches!(self.tys.kind(self.tys.at(l, i)), Kind::Param(p) if p as usize == i));
                if own && let Some(&h) = by.get(k as usize) {
                    return h;
                }
                Kind::Opaque(g, k, each(self, l))
            }
            Kind::Opaque(g, k, l) => Kind::Opaque(g, k, each(self, l)),
            Kind::Tuple(l) => Kind::Tuple(each(self, l)),
            Kind::Adt(i, l) => Kind::Adt(i, each(self, l)),
            Kind::Std(s, l) => Kind::Std(s, each(self, l)),
            Kind::Associated(i, m, l, own) => Kind::Associated(i, m, each(self, l), own),
            Kind::FnPtr(l, r, ext) => Kind::FnPtr(each(self, l), self.hidden_as(r, f, by), ext),
            Kind::Lent(t, m) => Kind::Lent(self.hidden_as(t, f, by), m),
            Kind::Entry(t, m) => Kind::Entry(self.hidden_as(t, f, by), m),
            Kind::Array(e, n) => Kind::Array(self.hidden_as(e, f, by), n),
            Kind::Slice(e) => Kind::Slice(self.hidden_as(e, f, by)),
            _ => return t,
        };
        self.mk(k)
    }

    /// The hidden types of the function's own `Some` result, once the body
    /// is typed: each found, meeting its binder's bound, and naming
    /// nothing open but the function's generic parameters
    /// (`gen.some.hide`, `gen.some.result`). `None` where one is not
    /// found.
    fn hidden_results(&mut self, lets: &[(u32, Ty)]) -> Option<Vec<Ty>> {
        let f = self.hiding_fn?;
        let span = self.sig.ret_span.unwrap_or(self.sig.name_span);
        // a `let`'s opaque type stands for the type it hides
        let mut by: Vec<Ty> = (0..self.f.generics.len() as u32)
            .map(|i| self.mk(Kind::Param(i)))
            .collect();
        for &(p, h) in lets {
            by[p as usize] = self.tys.subst(h, &by);
        }
        // Prove the public bounds with the promises visible at the
        // return site, before substituting local opaque representations.
        let visible: Vec<_> = self
            .hiding
            .clone()
            .into_iter()
            .map(|v| self.final_type(v))
            .collect();
        let hidden: Vec<Ty> = visible.iter().map(|&t| self.tys.subst(t, &by)).collect();
        let mut found = true;
        for (k, &h) in hidden.iter().enumerate() {
            let name = self.sig.opaques[k].name.clone();
            match self.kind(h) {
                Kind::Var(_) => {
                    found = false;
                    self.report(
                        Diagnostic::new(
                            codes::SOME_RESULT,
                            format!("nothing the function returns gives the type `{name}` hides"),
                            span,
                            format!("`{name}` is hidden here"),
                        )
                        .note("a `Some` result hides the type of the values the function returns, and this function returns none")
                        .help("return a value of the type to hide"),
                    );
                }
                Kind::Unknown | Kind::Error => found = false,
                _ => {
                    if let Some(open) = self.not_generic(h, 0) {
                        found = false;
                        let shown = self.show(h);
                        self.report(
                            Diagnostic::new(
                                codes::SOME_RESULT,
                                format!("the type `{name}` hides, `{shown}`, names `{open}`"),
                                span,
                                format!("`{name}` is hidden here"),
                            )
                            .note("a function's `Some` result hides one type for every call, written in terms of the function's generic parameters, so a caller knows it from the call's arguments")
                            .help("return a value whose type names only the function's generic parameters"),
                        );
                    }
                }
            }
        }
        if !found {
            return None;
        }
        // each `Some` written in the result: its binders' bounds
        let mut first = 0;
        for &some in &self.sig.somes {
            let Kind::Some(binders, _) = self.kind(some) else {
                continue;
            };
            let n = self.tys.list(binders).len();
            let witnesses = visible[first..first + n].to_vec();
            first += n;
            self.hidden_witnesses(span, some, binders, &witnesses);
        }
        let _ = f;
        Some(hidden)
    }

    /// What `t`, a hidden type of the function's result, names that is
    /// open and not a generic parameter of the function: a type a
    /// destructure or a `let` introduced, a named logical result, a scope's
    /// key or a logical local (`gen.some.result`).
    fn not_generic(&mut self, t: Ty, depth: u32) -> Option<String> {
        let t = self.final_type(t);
        let declared = self.sig.generics.len();
        match self.kind(t) {
            Kind::Param(i) if i as usize >= declared => Some(self.show(t)),
            Kind::ScopedIndex(..) | Kind::ScopeKey(_) => Some("the scope's lifetime".into()),
            Kind::LocalIndex(..)
            | Kind::LocalTerm(_)
            | Kind::ArgTerm(_)
            | Kind::FieldOf(..)
            | Kind::ValueParam(_) => Some(self.show(t)),
            // Each tuple binds its own components. A component beyond
            // those binders belongs to the enclosing function result.
            Kind::Component(d, _) if d >= depth => Some("a logical result".into()),
            k => {
                let inner = depth + u32::from(matches!(k, Kind::Tuple(_)));
                k.parts(|l| self.tys.list(l))
                    .into_iter()
                    .find_map(|p| self.not_generic(p, inner))
            }
        }
    }

    /// The bound of an opaque type, at its arguments: what its function's
    /// `Some` binder is bounded by, and what that bound fixes
    /// (`gen.some.opaque`). Nothing for another type.
    fn opaque_bound(&mut self, t: Ty) -> (Vec<TraitApplication>, Vec<crate::items::Equality>) {
        let Kind::Opaque(f, k, args) = self.kind(t) else {
            return (vec![], vec![]);
        };
        let args = self.tys.list(args).to_vec();
        let Some(binder) = self.cx.sigs.fns[f.0 as usize].opaques.get(k as usize) else {
            return (vec![], vec![]);
        };
        let (bounds, equalities) = (binder.bounds.clone(), binder.equalities.clone());
        let bounds = bounds
            .into_iter()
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
        let equalities = equalities
            .into_iter()
            .map(|e| crate::items::Equality {
                projection: self.tys.subst(e.projection, &args),
                value: self.tys.subst(e.value, &args),
                ..e
            })
            .collect();
        (bounds, equalities)
    }

    fn available_method_bounds(&mut self, receiver: Ty) -> Vec<TraitApplication> {
        let actual = self.zonk(receiver);
        let mut available = self.f.bounds.clone();
        available.extend(self.opaque_bound(actual).0);
        if let Kind::Associated(owner, member, args, own) = self.kind(actual) {
            let args = self.tys.list(args).to_vec();
            if let Some(assoc) = self
                .cx
                .sigs
                .traits
                .get(&owner)
                .and_then(|tr| tr.associated.iter().find(|a| a.token == member))
            {
                for b in &assoc.bounds {
                    let bound = crate::founded::bound_at(&mut self.tys, b, &args, own);
                    available.push(bound);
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
        let available = self.available_method_bounds(rty);
        self.methods_from_bounds(&available, name)
    }

    fn methods_from_bounds(
        &self,
        available: &[TraitApplication],
        name: &str,
    ) -> Vec<(FnId, TraitApplication)> {
        let mut candidates = vec![];
        for bound in available {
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

    /// The type of `x` where `recv` is `model!(x)` of a declared model.
    fn model_operand_of(&self, mut recv: Node<'r>) -> Option<Ty> {
        while recv.kind() == K::ParenExpr {
            recv = first_expr(recv)?;
        }
        match self.model_operand {
            Some((at, ty)) if self.logic && at == recv.index() => Some(ty),
            _ => None,
        }
    }

    fn method_call(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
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
        let root = self.shallow(rty);
        if matches!(self.tys.kind(root), Kind::Var(_)) && !self.call_defaults.is_empty() {
            self.take_call_defaults(Some(root));
        }
        // An explicit model capture also starts lookup on the declared type.
        // It filters out snapshot receivers before applying precedence.
        let rty = self.model_operand_of(recv).unwrap_or(rty);
        let rty = self.resolved_type(rty);
        let Some(name_tok) = name_tok else {
            return self.unchecked_args(&args);
        };
        let name = name_tok.text(self.text).to_string();
        if matches!(name.as_str(), "has" | "get")
            && self.computing_code
            && matches!(self.kind(rty),Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.attrs"))
        {
            self.payload_args(n, &args, &[], &format!("`{name}`"), None);
            let key = n
                .child(K::GenericArgs)
                .and_then(|a| {
                    let mut args = a.children().filter(|t| !t.is_token());
                    let first = args.next()?;
                    args.next().is_none().then_some(first)
                })
                .filter(|t| t.kind().is_type_node())
                .map(|t| self.lower(t));
            if let Some(Kind::Adt(id, parts)) = key.map(|t| self.kind(t))
                && self.tys.list(parts).is_empty()
                && self
                    .cx
                    .sigs
                    .adts
                    .get(&id)
                    .is_some_and(|a| a.literal && a.kind == crate::AdtKind::Struct)
            {
                if name == "get" {
                    let Some(option) = self.cx.reader.std().lang_item("option") else {
                        self.report(*macros::stage(n, "attribute retrieval needs Option"));
                        return self.error_ty();
                    };
                    self.builtins
                        .insert(n.index(), (BuiltinOp::GetAttribute(id), recv.index()));
                    let record = self.mk(Kind::Adt(id, parts));
                    let params = self.tys.mk_list(&[record]);
                    return self.mk(Kind::Adt(option, params));
                }
                self.builtins
                    .insert(n.index(), (BuiltinOp::HasAttribute(id), recv.index()));
                return self.mk(Kind::Bool);
            }
            self.report(*macros::stage(
                n,
                "attribute lookup needs one concrete Literal record type",
            ));
            return self.error_ty();
        }
        if matches!(name.as_str(), "require" | "require_with")
            && self.computing_code
            && (matches!(self.kind(rty),Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.field") || self.cx.reader.is_lang(id,"macros.payload"))
                || self.code_index(rty).is_some_and(|t| self.erased_index(t)))
        {
            self.builtin_call(n, recv, BuiltinOp::RequireField);
            if name == "require_with" {
                let Some(key) = self.cx.reader.std().lang_item("macros.name") else {
                    self.report(*macros::stage(n, "missing the macro name type"));
                    return self.error_ty();
                };
                let empty = self.tys.mk_list(&[]);
                let message = self.mk(Kind::Adt(key, empty));
                self.payload_args(n, &args, &[message], "`require_with`", None);
            } else {
                self.payload_args(n, &args, &[], "`require`", None);
            }
            // Only a written target introduces a static obligation.
            // Substitution into a bare type parameter cannot provide it.
            if let Some(why) = exp.and_then(|e| e.why.as_ref()) {
                if matches!(why.reason, Reason::GenericParam(_)) {
                    self.report(*macros::stage(n, "no type says what is required"));
                    return self.error_ty();
                }
                // A failed annotation cannot also supply the target.
                if matches!(why.reason, Reason::Annotated)
                    && self.diags.iter().any(|(file, d)| {
                        *file == why.file
                            && d.code == codes::MACRO_STAGE
                            && why.span.start <= d.primary.span.start
                            && d.primary.span.end <= why.span.end
                    })
                {
                    return self.error_ty();
                }
            }
            let payload = matches!(self.kind(rty),Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.payload"));
            let expression = self.code_index(rty).is_some() || payload;
            if let Some(expected) = exp {
                let view = self.tys.view();
                let world = self.cx.reader.std();
                let valid = if expression {
                    crate::items::members::expression_scope(world, &view, expected.ty)
                        .is_some_and(|(_, _, snapshot)| !snapshot || payload)
                } else {
                    crate::items::members::field_scope(world, &view, expected.ty).is_some()
                };
                if valid {
                    return expected.ty;
                }
            }
            self.report(*macros::stage(
                n,
                if expression {
                    "give `require` a static Expr target"
                } else {
                    "give `require` a static FieldOf target"
                },
            ));
            return self.error_ty();
        }
        let rty = match self.method_of_step(n, recv, rty, &name) {
            deref::Dot::Of(ty) => ty,
            deref::Dot::Written(written, held) => {
                let (fid, owner, recv) = (written.method, written.owner, Some((held, recv)));
                if let Some(at) = &written.application {
                    return self.call_signature(n, fid, name_tok, &args, recv, Some(at));
                }
                self.spec_closed_member(name_tok, fid, owner);
                let of = Some(written.of);
                return self.call_selected_on(n, fid, owner, name_tok, &args, recv, of);
            }
            deref::Dot::Error => {
                self.unchecked_args(&args);
                return self.error_ty();
            }
        };
        if self.logic
            && let Some(result) = self.logic_dot(n, recv, rty, name_tok, &args)
        {
            return result;
        }
        // A floating snapshot is the full IEEE word. Keep its bound so
        // a codec may return Snap<u32> or Snap<u64> without a new proof.
        if let Kind::Std(Std::Snap, args_of_snap) = self.kind(rty)
            && let Kind::Float(w @ (32 | 64)) = self.kind(self.tys.at(args_of_snap, 0))
            && name == "to_bits"
        {
            self.builtin_call(n, recv, BuiltinOp::SnapshotValue);
            self.payload_args(n, &args, &[], "`to_bits`", None);
            let word = self.mk(Kind::Int(if w == 32 { IntTy::U32 } else { IntTy::U64 }));
            return self.snap(word);
        }
        // Bounded integers project to mathematical integers in proofs
        // (types.logical.snapshot.int). Require the matching signedness.
        if let Kind::Std(Std::Snap, args_of_snap) = self.kind(rty)
            && let Kind::Int(i) = self.kind(self.tys.at(args_of_snap, 0))
            && name == if i.signed() { "as_int" } else { "as_nat" }
        {
            self.builtin_call(n, recv, BuiltinOp::SnapshotValue);
            self.payload_args(n, &args, &[], &format!("`{name}`"), None);
            return self.mk(if i.signed() {
                Kind::LogicInt
            } else {
                Kind::Nat
            });
        }
        // The library can project the same list from an explicit snapshot
        // as from a place. Preserve the receiver itself for elaboration.
        let receiver_kind = match self.kind(rty) {
            Kind::Std(Std::Snap, inner)
                if self.logic
                    && name == "element_snapshots"
                    && matches!(
                        self.kind(self.tys.at(inner, 0)),
                        Kind::Array(..) | Kind::Str
                    ) =>
            {
                self.kind(self.tys.at(inner, 0))
            }
            kind => kind,
        };
        match receiver_kind {
            // std needs a direct place projection to implement indexing
            // without calling the accessor it is defining. Like brackets,
            // this supplies no evidence: Core still checks the bound.
            Kind::Array(elem, _) | Kind::Slice(elem)
                if !self.logic
                    && name == "project_element"
                    && self
                        .cx
                        .reader
                        .std()
                        .in_std(self.cx.reader.unrecorded().world.file(self.file).module) =>
            {
                self.builtin_call(n, recv, BuiltinOp::Element);
                let index = self.mk(Kind::Int(IntTy::Usize));
                self.payload_args(n, &args, &[index], "`project_element`", None);
                elem
            }
            Kind::Array(..) | Kind::Str
                if args.is_empty()
                    && (name == "element_snapshots"
                        || (name == "snapshot_size" && receiver_kind != Kind::Str))
                    && self
                        .cx
                        .reader
                        .std()
                        .in_std(self.cx.reader.unrecorded().world.file(self.file).module) =>
            {
                if name == "snapshot_size" {
                    self.builtin_call(n, recv, BuiltinOp::ArraySize);
                    return self.mk(Kind::Proof);
                }
                let elem = match receiver_kind {
                    Kind::Array(elem, _) => elem,
                    _ => self.mk(Kind::Int(IntTy::U8)),
                };
                self.builtin_call(n, recv, BuiltinOp::ArraySnapshots);
                let Some(list) = self.cx.reader.std().lang_item("list") else {
                    return self.unknown();
                };
                let snap = self.snap(elem);
                let args = self.tys.mk_list(&[snap]);
                self.mk(Kind::Adt(list, args))
            }
            Kind::Slice(elem) | Kind::Array(elem, _) if self.logic && name == "update" => {
                self.builtin_call(n, recv, BuiltinOp::SequenceUpdate);
                let index = self.mk(Kind::Nat);
                self.payload_args(n, &args, &[index, elem], "`update`", None);
                rty
            }
            Kind::Slice(elem) | Kind::Array(elem, _) if self.logic && name == "splice" => {
                self.builtin_call(n, recv, BuiltinOp::SequenceSplice);
                let index = self.mk(Kind::Nat);
                let part = self.mk(Kind::Slice(elem));
                self.payload_args(n, &args, &[index, index, part], "`splice`", None);
                rty
            }
            Kind::Array(..) | Kind::Slice(_) | Kind::Str if name == "len" && args.is_empty() => {
                self.builtin_call(n, recv, BuiltinOp::Length);
                self.mk(Kind::Int(IntTy::Usize))
            }
            Kind::Float(w) if name == "to_bits" => {
                self.builtin_call(n, recv, BuiltinOp::FloatToBits);
                self.payload_args(n, &args, &[], "`to_bits`", None);
                self.mk(Kind::Int(if w == 32 { IntTy::U32 } else { IntTy::U64 }))
            }
            Kind::Int(_)
            | Kind::Bool
            | Kind::Char
            | Kind::Float(_)
            | Kind::Str
            | Kind::Tuple(_)
            | Kind::Array(..)
            | Kind::Slice(_) => {
                let shown = self.show(rty);
                let (fid, owner) = match self
                    .find_primitive_method(rty, &shown, &name, name_tok, false)
                {
                    Method::Fn(fid, owner) => (fid, owner),
                    Method::Member(fid) if self.cx.sigs.fns[fid.0 as usize].receiver.is_some() => {
                        return self.call_member_of(n, name_tok, fid, &args, rty, Some(recv));
                    }
                    Method::Member(fid) => (fid, None),
                    Method::Unknown | Method::Size(_) => {
                        return self.unchecked_args(&args);
                    }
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

            Kind::Std(s, _) => {
                let shown = self.show(rty);
                match self.find_primitive_method(rty, &shown, &name, name_tok, false) {
                    Method::Fn(fid, _) if self.cx.sigs.fns[fid.0 as usize].receiver.is_none() => {
                        self.report(
                            Diagnostic::new(
                                codes::NO_MEMBER,
                                format!("`{name}` takes no `self`, so it is not called on a value"),
                                name_tok.span(),
                                "an associated function",
                            )
                            .help(format!("call it as `{}::{name}(..)`", s.name())),
                        );
                        self.unchecked_args(&args);
                        self.error_ty()
                    }
                    Method::Fn(fid, owner) => {
                        self.call_selected(n, fid, owner, name_tok, &args, Some((rty, recv)))
                    }
                    Method::Member(fid) if self.cx.sigs.fns[fid.0 as usize].receiver.is_some() => {
                        self.call_member_of(n, name_tok, fid, &args, rty, Some(recv))
                    }
                    Method::Unknown | Method::Size(_) | Method::Member(_) => {
                        self.unchecked_args(&args)
                    }
                    Method::Missing => {
                        self.unchecked_args(&args);
                        self.error_ty()
                    }
                }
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
                Method::Unknown | Method::Size(_) => self.unchecked_args(&args),
                Method::Missing => {
                    self.unchecked_args(&args);
                    self.error_ty()
                }
            },
            Kind::Param(_) | Kind::Associated(..) | Kind::Opaque(..) => {
                let candidates = self.bound_methods(rty, &name);
                if candidates.is_empty() && self.cx.sigs.blanket_methods(&name).is_some() {
                    let shown = self.show(rty);
                    match self.find_primitive_method(rty, &shown, &name, name_tok, false) {
                        Method::Fn(fid, owner) => {
                            return self.call_selected(
                                n,
                                fid,
                                owner,
                                name_tok,
                                &args,
                                Some((rty, recv)),
                            );
                        }
                        Method::Missing => {
                            self.unchecked_args(&args);
                            return self.error_ty();
                        }
                        _ => {}
                    }
                }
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
                    // A method quoted for an opaque receiver must check
                    // before any caller supplies additional derives.
                    let quoted_receiver = missing
                        && self.f.receiver.is_some()
                        && matches!(self.kind(rty), Kind::Param(0))
                        && std::iter::successors(
                            Some(self.cx.reader.node(self.f.file, self.f.node)),
                            |n| n.parent(),
                        )
                        .any(|n| n.kind() == K::TemplateExpr);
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
                            if quoted_receiver {
                                format!("nothing the macro names gives {name}")
                            } else if missing {
                                "method is unavailable".to_owned()
                            } else {
                                "ambiguous method".to_owned()
                            },
                        )
                        .note("generic bodies use only their declared trait evidence")
                        .help(if quoted_receiver {
                            "require the trait in the macro itself. A derive chosen by the caller cannot supply methods to the template"
                        } else if missing {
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

    fn field_visible(&mut self, adt: &AdtSig, i: usize) -> bool {
        let vis = adt.fields[i].vis;
        if self.definition_calls.is_some() && vis != Vis::Public {
            self.exposure.push(Use::Field(adt.item, i));
        }
        self.visible(vis, adt.file)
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

    fn field_offset(&mut self, n: Node<'r>) -> Ty {
        let Some(t) = n.children().find(|c| crate::items::is_type_node(c.kind())) else {
            return self.error_ty();
        };
        let Some(name) = n
            .children()
            .skip_while(|c| c.kind() != K::Comma)
            .find(|c| matches!(c.kind(), K::Ident | K::Int))
        else {
            return self.error_ty();
        };
        let ty = self.lower(t);
        self.exprs.push((t.index(), ty));
        let field = name.text(self.text);
        let reason = match self.kind(ty) {
            Kind::Adt(id, _) if self.cx.sigs.adts[&id].kind == AdtKind::Struct => {
                let adt = &self.cx.sigs.adts[&id];
                if !adt.foreign && adt.fixed_repr.is_none() {
                    Some("the struct does not have a fixed layout")
                } else if let Some(i) = adt.fields.iter().position(|f| f.name == field) {
                    let reader = &self.cx.reader;
                    let part = &adt.fields[i];
                    if !self.field_visible(adt, i)
                        || (reader.in_spec_signature(self.file, name.span())
                            && reader.listed_in_spec(id, field) == Some(false))
                    {
                        Some("the field is not visible here")
                    } else if part.logical
                        || (!crate::repr_bytes(self.cx.sigs, part.ty, &mut FastMap::default())
                            && !reader
                                .unrecorded()
                                .world
                                .file(self.file)
                                .in_derive(n.span().start))
                    {
                        Some("the field has no bytes")
                    } else {
                        None
                    }
                } else {
                    Some("the struct has no such field")
                }
            }
            Kind::Error => return self.error_ty(),
            _ => Some("a field offset needs a struct type"),
        };
        if let Some(reason) = reason {
            self.report(
                Diagnostic::new(
                    codes::OFFSET,
                    format!("`{field}` has no known offset"),
                    n.span(),
                    reason,
                )
                .help("choose a visible field with bytes in a struct with a fixed layout"),
            );
        }
        self.mk(Kind::Int(IntTy::Usize))
    }

    fn field(&mut self, n: Node<'r>) -> Ty {
        let Some(base) = n.children().find(|c| is_expr(c.kind())) else {
            return self.unknown();
        };
        let selector = n
            .children()
            .skip_while(|c| c.kind() != K::Dot)
            .find(|c| matches!(c.kind(), K::Ident | K::Int | K::Splice));
        let name_tok = selector.filter(|t| t.kind() != K::Splice);
        let hole = selector.filter(|t| t.kind() == K::Splice);
        let bty = self.check_place(base, None, self.mutable_place == Some(n.index()));
        let (name_tok, name, projection) = if let Some(token) = name_tok {
            (token, token.text(self.text).to_string(), None)
        } else if self.computing_code
            && let Some(site) = hole
        {
            return self.field_selector(site, bty);
        } else if hole.is_some()
            && self.sig.owner.is_none()
            && let Kind::Param(index) = self.kind(self.shallow(bty))
            && (self.cx.module_template
                || (index == 0
                    && self.sig.receiver.is_some()
                    && self
                        .sig
                        .generics
                        .first()
                        .is_some_and(|g| g.decl == u32::MAX)))
        {
            if let Some(ty) = crate::items::selector_type(&self.cx.reader, self.file, n) {
                // A computed field can wrap its input type, for example
                // in Option. Check the body against the written type.
                return self.lower(ty);
            }
            if self.cx.module_template
                && let Some(base) = hole.and_then(first_expr)
                && let Some(binding) =
                    crate::items::members::local(&self.cx.reader, self.file, base)
                && let Some(slot) = self.sig.generics.iter().position(|g| g.decl == binding)
            {
                return self.mk(Kind::Param(slot as u32));
            }
            self.report(*macros::stage(
                n,
                "this field handle has no matching subject",
            ));
            return self.error_ty();
        } else if let Some(splice) = hole
            && let Some((subject, index)) = self
                .cx
                .sigs
                .projected_field(self.sig)
                .and_then(|p| p.at(n.index()))
            && matches!(self.kind(self.shallow(bty)), Kind::Adt(id, _) if id == subject)
        {
            // A field handle can select just its own field on its own
            // subject, including when the template lives in a dependency.
            let field = &self.cx.sigs.adts[&subject].fields[index];
            (splice, field.name.clone(), Some(index))
        } else {
            if hole.is_some() {
                self.report(Diagnostic::new(
                    codes::MACRO_STAGE,
                    "expected a field of this receiver",
                    n.span(),
                    "this field handle has no matching subject",
                ));
                return self.error_ty();
            }
            return self.unknown();
        };
        if self.computing_code
            && let Kind::Adt(owner, _) = self.kind(self.shallow(bty))
            && let Some(tag) = (match name.as_str() {
                "params" if self.cx.reader.is_lang(owner, "macros.fn") => Some("macros.param"),
                "generics"
                    if self.cx.reader.is_lang(owner, "macros.struct")
                        || self.cx.reader.is_lang(owner, "macros.enum")
                        || self.cx.reader.is_lang(owner, "macros.decl") =>
                {
                    Some("macros.generic")
                }
                "fields"
                    if self.cx.reader.is_lang(owner, "macros.struct")
                        || self.cx.reader.is_lang(owner, "macros.record") =>
                {
                    Some("macros.field")
                }
                "fields" if self.cx.reader.is_lang(owner, "macros.binding") => {
                    Some("macros.payload")
                }
                "variants" if self.cx.reader.is_lang(owner, "macros.enum") => {
                    Some("macros.variant")
                }
                _ => None,
            })
            && let Some(array) = self.cx.reader.std().lang_item("macros.const_array")
            && let Some(field) = self.cx.reader.std().lang_item(tag)
        {
            self.protected_fields.push((
                n.index(),
                ProtectedField::Metadata(if name == "generics" {
                    "the generic parameters of a declaration"
                } else if name == "variants" {
                    "the variant list of a declaration"
                } else {
                    "the field list of a declaration"
                }),
            ));
            let empty = self.tys.mk_list(&[]);
            let field = self.mk(Kind::Adt(field, empty));
            let args = self.tys.mk_list(&[field]);
            return self.mk(Kind::Adt(array, args));
        }
        if self.computing_code
            && name == "mode"
            && matches!(self.kind(self.shallow(bty)),Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.param"))
            && let Some(mode) = self.cx.reader.std().lang_item("macros.mode")
        {
            self.protected_fields.push((
                n.index(),
                ProtectedField::Metadata("the mode of a parameter"),
            ));
            let empty = self.tys.mk_list(&[]);
            return self.mk(Kind::Adt(mode, empty));
        }
        if self.computing_code
            && name == "pat"
            && matches!(self.kind(self.shallow(bty)), Kind::Adt(id, _) if self.cx.reader.is_lang(id,"macros.binding"))
            && let Some(pattern) = self.cx.reader.std().lang_item("macros.pattern")
        {
            self.protected_fields
                .push((n.index(), ProtectedField::Metadata("a variant pattern")));
            let empty = self.tys.mk_list(&[]);
            return self.mk(Kind::Adt(pattern, empty));
        }
        if self.computing_code
            && name == "attrs"
            && matches!(self.kind(self.shallow(bty)), Kind::Adt(id, _) if self.cx.reader.is_lang(id,"macros.field"))
            && let Some(attrs) = self.cx.reader.std().lang_item("macros.attrs")
        {
            self.protected_fields.push((
                n.index(),
                ProtectedField::Metadata("the attributes of a declaration"),
            ));
            let empty = self.tys.mk_list(&[]);
            return self.mk(Kind::Adt(attrs, empty));
        }
        if self.computing_code
            && matches!(name.as_str(), "name" | "ty")
            && matches!(self.kind(self.shallow(bty)), Kind::Adt(id, _) if
                ["macros.struct", "macros.field"].iter().any(|key| self.cx.reader.std().lang_item(key) == Some(id)) || name == "name" && (self.cx.reader.is_lang(id,"macros.fn") || self.cx.reader.is_lang(id,"macros.record") || self.cx.reader.is_lang(id,"macros.enum") || self.cx.reader.is_lang(id,"macros.decl") || self.cx.reader.is_lang(id,"macros.variant") || self.cx.reader.is_lang(id,"macros.generic")))
            && let Some(marker) = self.cx.reader.std().lang_item(if name == "ty" {
                "macros.type"
            } else {
                "macros.name"
            })
        {
            self.protected_fields.push((
                n.index(),
                ProtectedField::Metadata(if name == "ty" {
                    "the type of a declaration"
                } else {
                    "the name of a declaration"
                }),
            ));
            let empty = self.tys.mk_list(&[]);
            return self.mk(Kind::Adt(marker, empty));
        }
        if self.computing_code
            && name == "source"
            && matches!(self.kind(self.shallow(bty)), Kind::Adt(id, _) if self.cx.reader.std().lang_item("macros.expr") == Some(id))
        {
            self.protected_fields.push((
                n.index(),
                ProtectedField::Metadata("the source of an expression"),
            ));
            return self.mk(Kind::Str);
        }
        let Some(bty) = self.field_of_step(n, base, bty, &name) else {
            return self.error_ty();
        };
        // the value whose field it is, where a type names another field
        let owner = if self.steps.contains_key(&n.index()) {
            deref::step_site(n)
        } else {
            base
        };
        let shown = self.show(bty);
        // a field of a structural model is the field's model
        let (bkind, model) = match self.model_view(bty) {
            Some((id, l, view)) => (Kind::Adt(id, l), Some(view)),
            None => (self.kind(bty), None),
        };
        match bkind {
            Kind::Adt(id, l) => {
                if let Some(owner) = self
                    .cx
                    .reader
                    .unrecorded()
                    .world
                    .selector_owner(self.file, name_tok.span())
                {
                    let expected = owner.or_else(|| match self.kind(self.sig.self_ty?) {
                        Kind::Adt(owner, _) => Some(owner),
                        _ => None,
                    });
                    if expected != Some(id) {
                        let source = expected
                            .map(|owner| self.cx.reader.item(owner).name.as_str())
                            .unwrap_or("Self");
                        self.report(Diagnostic::new(
                            codes::MACRO_STAGE,
                            format!("{name} is a field of {source}, not of {shown}"),
                            name_tok.span(),
                            "field handle belongs to a different declaration",
                        ));
                        return self.error_ty();
                    }
                }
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
                match projection.or_else(|| adt.fields.iter().position(|f| f.name == name)) {
                    Some(i) => {
                        if projection.is_none() && !self.field_visible(adt, i) {
                            self.field_not_visible(name_tok, adt, i);
                        }
                        // the fields are private to the file that declares
                        // them, so no other file has a selection to keep
                        if adt.foreign_object || adt.file == self.file && self.is_reference(id) {
                            self.protected_fields
                                .push((n.index(), ProtectedField::Reference(id)));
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
                        // another field written as its type argument is
                        // that field of this value (`types.param.index`)
                        let values = self.field_values(adt, |f, s| {
                            let j = adt
                                .fields
                                .iter()
                                .position(|g| std::ptr::eq(g, f))
                                .unwrap_or(0);
                            let fty = s.tys.subst(f.ty, &args);
                            s.mk(Kind::FieldOf(owner.index(), j as u32, fty))
                        });
                        let ty = self.tys.subst_fields(ty, &values);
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
                    // a component an earlier one's value is written in
                    // (`types.tuple.dependent`): that component of this
                    // value
                    Some(&t) if Self::mentions(&self.tys, t, Named::Component) => {
                        let mut values = Vec::with_capacity(parts.len());
                        for (j, &part) in parts.iter().enumerate() {
                            let ty = self.tys.open_tuple(&[part], &values)[0];
                            values.push(self.mk(Kind::FieldOf(owner.index(), j as u32, ty)));
                        }
                        self.tys.open_tuple(&[t], &values)[0]
                    }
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
            Kind::Opaque(..) => {
                self.report(
                    Diagnostic::new(
                        codes::NO_MEMBER,
                        format!("`{shown}` has no field `{name}`"),
                        name_tok.span(),
                        "the result type is opaque",
                    )
                    .help("use a method declared by a trait bound to access the value"),
                );
                self.error_ty()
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

    /// The trait a function is a member of, by its declaration or by an
    /// implementation's.
    fn trait_of(&self, fid: FnId) -> Option<ItemId> {
        let sigs = self.cx.sigs;
        let f = &sigs.fns[fid.0 as usize];
        f.trait_owner
            .or_else(|| match sigs.impls[f.owner?.0 as usize].interface {
                Some((Def::Item(id), _)) => Some(id),
                _ => None,
            })
    }

    /// Whether `ty` has a method `name` other than a derived trait's: its
    /// own, its bounds', a primitive's.
    fn has_own_method(&mut self, ty: Ty, name: &str) -> bool {
        match self.kind(ty) {
            Kind::Adt(id, _) => self.find_method_quiet(id, name),
            Kind::Param(_) | Kind::Associated(..) => !self.bound_methods(ty, name).is_empty(),
            Kind::Unknown | Kind::Error | Kind::Var(_) => true,
            k => self
                .cx
                .sigs
                .primitive_methods
                .get(&k)
                .is_some_and(|m| m.contains_key(name)),
        }
    }

    fn takes_snapshot(&self, id: FnId) -> bool {
        let sig = &self.cx.sigs.fns[id.0 as usize];
        sig.written_receiver
            .is_some_and(|t| matches!(self.tys.kind(t), Kind::Std(Std::Snap, _) | Kind::Bool))
    }

    /// One column of logic.method.lookup. Even an empty read of the
    /// method index records the receiver's implementation set for replay.
    fn logic_methods(
        &mut self,
        of: Ty,
        at: Node<'r>,
        snapshot: Option<bool>,
    ) -> Vec<deref::Written> {
        let name = at.text(self.text);
        let sigs = self.cx.sigs;
        let of = self.zonk(of);
        let eligible = |this: &Self, id: FnId| {
            let f = &sigs.fns[id.0 as usize];
            f.logic
                && f.receiver.is_some()
                && snapshot.is_none_or(|snap| snap == this.takes_snapshot(id))
                && this.reaches(id)
        };
        let mut candidates: Vec<_> = match self.kind(of) {
            Kind::Param(_) | Kind::Associated(..) | Kind::Opaque(..) => {
                let bounds = self.bound_methods(of, name);
                return bounds
                    .into_iter()
                    .filter(|(id, _)| eligible(self, *id))
                    .map(|(method, b)| deref::Written {
                        method,
                        of,
                        owner: None,
                        application: Some(std::iter::once(b.receiver).chain(b.arguments).collect()),
                    })
                    .collect();
            }
            Kind::Adt(id, _) => sigs
                .adt_methods
                .get(&id)
                .and_then(|m| m.get(name))
                .into_iter()
                .flatten()
                .map(|&(_, method)| method)
                .collect(),
            k => sigs
                .primitive_methods
                .get(&k.method_key())
                .and_then(|m| m.get(name))
                .cloned()
                .unwrap_or_default(),
        };
        candidates.retain(|&(id, owner)| {
            eligible(self, id)
                && owner.or(sigs.fns[id.0 as usize].owner).is_none_or(|imp| {
                    crate::coherence::receiver_may_match(
                        sigs,
                        &self.tys,
                        sigs.impls[imp.0 as usize].self_ty,
                        of,
                    )
                })
        });
        if candidates.is_empty() {
            return vec![];
        }
        let mut found = self
            .methods_in_scope(&candidates, at, Some(of))
            .unwrap_or_default();
        self.prefer_inherent(&mut found, false);
        if found.len() > 1
            && let Some(id) = self.one_trait_member(&found, name)
        {
            found = vec![(id, None)];
        }
        found
            .into_iter()
            .map(|(method, owner)| deref::Written {
                method,
                of,
                owner,
                application: None,
            })
            .collect()
    }

    fn logic_dot(
        &mut self,
        n: Node<'r>,
        recv: Node<'r>,
        ty: Ty,
        at: Node<'r>,
        args: &[Node<'r>],
    ) -> Option<Ty> {
        let name = at.text(self.text);
        let source = unparen(recv);
        let (of, form) = match self.kind(ty) {
            Kind::Std(Std::Snap, l) => (self.tys.at(l, 0), Some(true)),
            // For bool and logical types both captures supply the same value.
            _ if source.kind() == K::ModelExpr && self.snap(ty) != ty => (ty, Some(false)),
            _ => (ty, None),
        };
        let mut choices = self.logic_methods(of, at, form);
        if choices.is_empty() && form != Some(true) {
            // Built-in sequence and float operations keep their original receiver.
            match self.kind(of) {
                Kind::Array(..) | Kind::Slice(_) | Kind::Str
                    if matches!(name, "len" | "update" | "splice") =>
                {
                    return None;
                }
                Kind::Float(_) if name == "to_bits" => return None,
                _ => {}
            }
            if let Some(model) = self
                .model_projection(of)
                .or_else(|| self.scalar_model(of, false))
                && model != of
            {
                choices = self.logic_methods(model, at, Some(false));
            }
        }
        if choices.is_empty() {
            if self.f.logic
                && source.text(self.text) == "self"
                && self.f.written_receiver.is_some()
                && let Some(owner) = self.f.self_ty
                && owner != ty
                && form.is_none()
                && self.logic_methods(owner, at, Some(false)).len() == 1
            {
                let path = match self.kind(owner) {
                    Kind::Adt(id, _) => &self.cx.sigs.adts[&id].name,
                    _ => "Self",
                };
                let shown = self.show(ty);
                let rest = if args.is_empty() { "" } else { ", .." };
                self.report(
                    Diagnostic::new(
                        codes::NO_MEMBER,
                        format!("`{shown}` has no method `{name}`"),
                        at.span(),
                        "`self` has the model type here",
                    )
                    .help(format!("call the sibling as `{path}::{name}(self{rest})`")),
                );
            } else if let Some(snap) = form
                && matches!(source.kind(), K::ModelExpr | K::SnapExpr)
                && (self.logic_methods(of, at, Some(!snap)).len() == 1
                    || (snap
                        && self.model_projection(of).is_some_and(|model| {
                            model != of && self.logic_methods(model, at, Some(false)).len() == 1
                        })))
                && let Some(place) = first_expr(source)
            {
                let capture = if snap { "model" } else { "snap" };
                let shown = self.show(ty);
                self.report(
                    Diagnostic::new(
                        codes::NO_MEMBER,
                        format!("`{shown}` has no method `{name}` for this receiver"),
                        at.span(),
                        "this method takes the other receiver form",
                    )
                    .help(format!(
                        "write `{capture}!({})` as the receiver",
                        place.text(self.text)
                    )),
                );
            } else {
                return None;
            }
        } else if choices.len() == 1 {
            let deref::Written {
                method,
                owner,
                application,
                of,
            } = choices.pop()?;
            let actual = if self.takes_snapshot(method) {
                self.snap(of)
            } else {
                of
            };
            let receiver = Some((actual, recv));
            if let Some(app) = application {
                return Some(self.call_signature(n, method, at, args, receiver, Some(&app)));
            }
            self.spec_closed_member(at, method, owner);
            return Some(self.call_selected_on(n, method, owner, at, args, receiver, Some(of)));
        } else {
            let message = if choices[0].application.is_some() {
                format!("more than one declared bound supplies the method `{name}`")
            } else {
                format!("more than one trait supplies the method `{name}`")
            };
            let mixed = choices
                .iter()
                .any(|c| self.takes_snapshot(c.method) != self.takes_snapshot(choices[0].method));
            self.report(
                Diagnostic::new(codes::METHOD_CLASH, message, at.span(), "ambiguous method").help(
                    if mixed {
                        "write `model!(...)` or `snap!(...)` to select the receiver form"
                    } else {
                        "write a fully qualified call naming the intended trait application"
                    },
                ),
            );
        }
        self.unchecked_args(args);
        Some(self.error_ty())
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

    fn check_place(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>, mutable: bool) -> Ty {
        let saved = self.mutable_place;
        self.mutable_place = mutable.then_some(n.index());
        let ty = self.check(n, exp);
        self.mutable_place = saved;
        ty
    }

    fn index(&mut self, n: Node<'r>) -> Ty {
        let parts = exprs(n);
        let (Some(base), Some(idx)) = (parts.first().copied(), parts.get(1).copied()) else {
            return self.unknown();
        };
        let mutable = self.mutable_place == Some(n.index());
        let bty = self.check_place(base, None, mutable);
        // Guest arrays are immutable values. Indexing consumes neither
        // the pack nor its elements and cannot produce a writable place.
        if self.computing_code
            && !mutable
            && let Kind::Adt(id, args) = self.kind(bty)
            && self.cx.reader.is_lang(id, "macros.const_array")
            && let [element] = self.tys.list(args)
        {
            let element = *element;
            let ty = self.mk(Kind::Int(IntTy::Usize));
            self.check(idx, Some(&Exp { ty, why: None }));
            return element;
        }
        let Some(bty) = self.index_of_step(n, base, bty, idx.kind() == K::RangeExpr) else {
            return self.error_ty();
        };
        // A captured sequence can occur as an argument of a logical
        // call in a runtime body. Its elements are already snapshots,
        // so this is always a logical read, with a Nat index.
        let logical = self.logic
            || (!mutable
                && matches!(self.kind(bty), Kind::Std(Std::Snap, args)
                    if matches!(self.kind(self.tys.at(args, 0)), Kind::Array(..) | Kind::Slice(_))));
        // Element brackets are accessor calls. Bounds on abstract
        // receivers supply their index type, as with method syntax.
        if !logical && idx.kind() != K::RangeExpr {
            let (interface, member) = if mutable {
                ("IndexMut", "index_mut")
            } else {
                ("Index", "index")
            };
            let operator = self.cx.reader.std().std_item("ops", interface);
            if !matches!(
                self.kind(bty),
                Kind::Param(_) | Kind::Associated(..) | Kind::Unknown | Kind::Error
            ) && let Some(tr) = operator.and_then(|id| self.cx.sigs.traits.get(&id))
                && let Some(&fid) = tr
                    .methods
                    .iter()
                    .find(|id| self.cx.sigs.fns[id.0 as usize].name == member)
            {
                let index = self.mk(Kind::Int(IntTy::Usize));
                let result =
                    self.call_signature(n, fid, n, &[idx], Some((bty, base)), Some(&[bty, index]));
                let result = self.resolved_type(result);
                return self.head_output(result).unwrap_or(result);
            }
            let candidates: Vec<_> = self
                .bound_methods(bty, member)
                .into_iter()
                .filter(|(_, b)| Some(b.interface) == operator)
                .collect();
            if let [(fid, bound)] = candidates.as_slice() {
                let application = std::iter::once(bound.receiver)
                    .chain(bound.arguments.iter().copied())
                    .collect::<Vec<_>>();
                return self.call_signature(
                    n,
                    *fid,
                    n,
                    &[idx],
                    Some((bty, base)),
                    Some(&application),
                );
            }
        }
        // in logical code an array, a slice or std's `List` is indexed by
        // a `Nat`, as `List`'s `get` (`logic.index`)
        if logical && idx.kind() != K::RangeExpr {
            let elem = match self.kind(bty) {
                Kind::Array(e, _) | Kind::Slice(e) => Some(e),
                Kind::Std(Std::Snap, args) => match self.kind(self.tys.at(args, 0)) {
                    Kind::Array(e, _) | Kind::Slice(e) => Some(self.snap(e)),
                    _ => None,
                },
                Kind::Adt(id, l) if self.cx.reader.is_lang(id, "list") => match self.tys.list(l) {
                    [e] => Some(*e),
                    _ => None,
                },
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
                self.logical(|s| s.check(idx, Some(&exp)));
                return e;
            }
        }
        match self.kind(bty) {
            Kind::Array(e, _) | Kind::Slice(e) if idx.kind() == K::RangeExpr => {
                let usize_ty = self.mk(Kind::Int(IntTy::Usize));
                let expect = Exp {
                    ty: usize_ty,
                    why: None,
                };
                for end in exprs(idx) {
                    self.check(end, Some(&expect));
                }
                self.mk(Kind::Slice(e))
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
                VarKind::Any | VarKind::Evidence => true,
            },
            _ => false,
        }
    }

    fn comparison_impl(
        &mut self,
        adt: ItemId,
        actual: Ty,
        interface: &str,
        selected: &mut Vec<ImplId>,
    ) -> Option<ImplId> {
        let actual = self.zonk(actual);
        let sigs = self.cx.sigs;
        let reader = self.cx.reader;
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
                if !reader.is_lang(*tr, interface) {
                    return false;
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
                    if let Some(name) = [CMP_EQ, CMP_PARTIAL_EQ, CMP_ORD, CMP_PARTIAL_ORD]
                        .into_iter()
                        .find(|name| reader.is_lang(goal.interface, name))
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
        actual: Ty,
        interfaces: &[&str],
        selected: &mut Vec<ImplId>,
    ) -> Option<ImplId> {
        interfaces
            .iter()
            .find_map(|interface| self.comparison_impl(id, actual, interface, selected))
    }

    fn comparable(
        &mut self,
        t: Ty,
        ordered: bool,
        selected: &mut Vec<ImplId>,
    ) -> (bool, Option<ImplId>) {
        let interfaces = if ordered {
            [CMP_PARTIAL_ORD, CMP_ORD]
        } else {
            [CMP_PARTIAL_EQ, CMP_EQ]
        };
        match self.kind(t) {
            Kind::Adt(id, _) => {
                let implementation = self.nominal_comparison(id, t, &interfaces, selected);
                (implementation.is_some(), implementation)
            }
            Kind::Std(Std::Static, _) => {
                let implementation = self.dictionary_comparison(t, &interfaces, selected);
                (implementation.is_some(), implementation)
            }
            // Aggregate operators use the library member once their
            // components compare (gen.std.equality, gen.std.tuple-impl).
            Kind::Tuple(_) | Kind::Array(..) | Kind::Slice(_) => {
                if !self.comparable_as(t, &interfaces, selected) {
                    return (false, None);
                }
                (true, self.aggregate_comparison(t, &interfaces, selected))
            }
            _ => (self.comparable_as(t, &interfaces, selected), None),
        }
    }

    /// std's implementation of one of `interfaces` for the aggregate `actual`
    /// (`gen.std.tuple-impl`). `None` where std declares none, as a test
    /// world without std does not.
    fn aggregate_comparison(
        &mut self,
        actual: Ty,
        interfaces: &[&str],
        selected: &mut Vec<ImplId>,
    ) -> Option<ImplId> {
        let actual = self.zonk(actual);
        let sigs = self.cx.sigs;
        let world = self.cx.reader.std();
        for interface in interfaces {
            let Some(candidates) = world
                .lang_item(interface)
                .and_then(|tr| sigs.impls_of_trait.get(&tr))
            else {
                continue;
            };
            for id in candidates.for_receiver(self.kind(actual)) {
                let head = sigs.impls[id.0 as usize].self_ty;
                // the arity exactly, so an erroneous component cannot pick
                // another arity's implementation
                let same_shape = match (self.kind(head), self.kind(actual)) {
                    (Kind::Array(..), Kind::Array(..)) | (Kind::Slice(_), Kind::Slice(_)) => true,
                    (Kind::Tuple(h), Kind::Tuple(a)) => {
                        self.tys.list(h).len() == self.tys.list(a).len()
                    }
                    _ => false,
                };
                if same_shape && crate::coherence::receiver_may_match(sigs, &self.tys, head, actual)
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

    // A builtin receiver can have a library implementation with its own
    // requirements. Resolve the whole application just as a generic call
    // does. The representation of a handle is never a comparison fallback.
    fn dictionary_comparison(
        &mut self,
        ty: Ty,
        interfaces: &[&str],
        selected: &mut Vec<ImplId>,
    ) -> Option<ImplId> {
        use crate::queries::{CallEvidence, Picked};
        let receiver = self.zonk(ty);
        for name in interfaces {
            let Some(interface) = self.cx.reader.std().lang_item(name) else {
                continue;
            };
            let goal = TraitApplication {
                interface,
                receiver,
                arguments: vec![],
            };
            if let Ok(CallEvidence::Satisfied(deps, evidence)) =
                crate::queries::parameter_requirements(
                    &self.cx.reader,
                    self.cx.sigs,
                    &self.tys,
                    &self.f,
                    (self.file, &[]),
                    &[],
                    &[goal],
                )
                && let [Picked::Impl(id, _)] = evidence.as_slice()
            {
                if self.cx.locals {
                    retain_implementations(selected, deps);
                }
                return Some(*id);
            }
        }
        None
    }

    fn comparable_as(&mut self, t: Ty, interfaces: &[&str], selected: &mut Vec<ImplId>) -> bool {
        match self.kind(t) {
            Kind::Int(_) | Kind::Char | Kind::Bool => true,
            Kind::Float(_) => interfaces
                .iter()
                .any(|n| matches!(*n, CMP_PARTIAL_EQ | CMP_PARTIAL_ORD)),
            Kind::Str => interfaces
                .iter()
                .any(|n| matches!(*n, CMP_PARTIAL_EQ | CMP_EQ)),
            Kind::Unknown | Kind::Error | Kind::Never | Kind::Var(_) => true,
            Kind::Std(Std::Ptr, _) => true,
            Kind::Std(Std::Static, _) => self
                .dictionary_comparison(t, interfaces, selected)
                .is_some(),
            Kind::Std(_, _) => false,
            Kind::Param(_) | Kind::Associated(..) | Kind::Opaque(..) => {
                let bounds = self.available_method_bounds(t);
                let reader = self.cx.reader;
                bounds
                    .iter()
                    .any(|b| interfaces.iter().any(|n| reader.is_lang(b.interface, n)))
            }
            // logical values are compared in the logic, not at run time
            Kind::ScopedIndex(..)
            | Kind::ScopeKey(_)
            | Kind::KeyPart(..)
            | Kind::LocalIndex(..)
            | Kind::Numeral(_)
            | Kind::Constant(_)
            | Kind::ValueParam(_)
            | Kind::FieldParam(_)
            | Kind::Component(..)
            | Kind::ArgTerm(_)
            | Kind::FieldOf(..)
            | Kind::LocalTerm(_) => false,
            Kind::Nat | Kind::LogicInt | Kind::Prop | Kind::Proof | Kind::Arrow(..) => false,
            // function pointers are not compared (`fn.pointer.limits`)
            Kind::FnPtr(..) | Kind::Lent(..) | Kind::Entry(..) => false,
            // a trait value implements no comparison (`gen.any.no-impl`)
            Kind::Any(..)
            | Kind::Some(..)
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
            Kind::Adt(id, _) => self
                .nominal_comparison(id, t, interfaces, selected)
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
        if !self.cx.reader.is_lang(trait_id, interface)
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
        if !matches!(
            self.kind(ty),
            Kind::Param(_) | Kind::Associated(..) | Kind::Opaque(..)
        ) {
            return None;
        }
        let reader = self.cx.reader;
        self.bound_methods(ty, name)
            .into_iter()
            .find(|(id, bound)| {
                bound.arguments.is_empty()
                    && reader.is_lang(bound.interface, interface)
                    && self.cx.sigs.fns[id.0 as usize].generics.len() == 1
            })
            .map(|(id, _)| id)
    }

    /// An operator on a value of a type parameter or an associated type: a
    /// call of its operator trait's member (`ops.trait`), found through the
    /// bounds in scope as a method is (`gen.bound.method`), with `operand`
    /// as the receiver and `args` as the other operands. The call is
    /// recorded at `n`, the operator's expression; its type is the
    /// member's result. `None` where `operand` is of another type.
    fn bounded_operator(
        &mut self,
        n: Node<'r>,
        op: &str,
        prefix: bool,
        span: Span,
        operand: (Ty, Node<'r>),
        args: &[Node<'r>],
    ) -> Option<Ty> {
        let (interface, name) = operator_member(op, prefix)?;
        let ty = self.resolved_type(operand.0);
        // Fragment categories are concrete even in a generic helper. Select
        // the ordinary std trait implementation, then use the same call
        // checking as a method, including modes and associated outputs.
        if self.computing_code
            && matches!(op, "+" | "+=")
            && let Kind::Adt(id, _) = self.kind(ty)
            && self.cx.reader.std().lang_item("macros.fragments") == Some(id)
        {
            let (member, owner) =
                self.cx
                    .sigs
                    .fragment_operator(&self.cx.reader, id, interface, name)?;
            return Some(self.call_selected(n, member, Some(owner), n, args, Some(operand)));
        }
        if !matches!(self.kind(ty), Kind::Param(_) | Kind::Associated(..)) {
            return None;
        }
        let operator_trait = self.cx.reader.std().std_item("ops", interface);
        let mut found: Vec<(FnId, TraitApplication)> = self
            .bound_methods(ty, name)
            .into_iter()
            .filter(|(_, bound)| operator_trait == Some(bound.interface))
            .collect();
        // A single bound gives contextual typing (including literal width).
        // With multiple bounds, type the RHS once before choosing a member.
        let mut checked_rhs = None;
        if found.len() > 1
            && let [rhs] = args
        {
            let actual = self.check(*rhs, None);
            checked_rhs = Some(actual);
            // A failed probe must not constrain later candidates.
            let saved = self.vars.clone();
            found.retain(|(_, bound)| {
                let matches = bound
                    .arguments
                    .first()
                    .is_some_and(|&r| self.unify(actual, r));
                self.vars.clone_from(&saved);
                matches
            });
        }
        let [(member, bound)] = found.as_slice() else {
            let shown = self.show(ty);
            let rhs_name = checked_rhs.map(|rhs| self.show(rhs));
            let message = if found.is_empty()
                && let Some(rhs) = &rhs_name
            {
                format!("no declared bound of `{shown}` supplies `{op}` with right operand `{rhs}`")
            } else if found.is_empty() {
                format!("no declared bound of `{shown}` is `{interface}`, which `{op}` needs")
            } else {
                format!("more than one declared bound of `{shown}` supplies `{op}`")
            };
            self.report(
                Diagnostic::new(codes::NO_OPERATOR, message, span, format!("`{op}` on `{shown}`"))
                    .note(format!(
                        "`{op}` on a value of a generic type calls `{name}` of `std::ops::{interface}`"
                    ))
                    .help(if found.is_empty() && let Some(rhs) = &rhs_name {
                        format!("use a supported operand or add the bound `{shown}: {interface}<{rhs}>`")
                    } else if found.is_empty() {
                        format!("add the bound `{shown}: {interface}`")
                    } else {
                        format!("specify the operand type or call the member with a qualified path, as `<{shown} as {interface}<..>>::{name}`")
                    }),
            );
            if let Some(rhs) = checked_rhs {
                let unknown = self.unknown();
                self.unify(rhs, unknown);
            } else {
                self.unchecked_args(args);
            }
            return Some(self.error_ty());
        };
        let application = std::iter::once(bound.receiver)
            .chain(bound.arguments.iter().copied())
            .collect::<Vec<_>>();
        let member = *member;
        Some(self.call_with_rhs(
            n,
            member,
            n,
            args,
            Some(operand),
            Some(&application),
            checked_rhs,
        ))
    }

    /// The left operand of a comparison: `key` is the comparison, or the
    /// operator's token in a chain.
    fn compared(&self, key: u32) -> Option<Node<'r>> {
        let key = self.cx.reader.node(self.file, key);
        if !key.is_token() {
            return first_expr(key);
        }
        let before = key.parent()?.children();
        before
            .take_while(|c| c.index() != key.index())
            .filter(|c| !c.is_token())
            .last()
    }

    /// `operand` has the type `t`, where the operator is one of runtime code.
    fn no_operator(&mut self, op: &str, span: Span, t: Ty, operand: Option<Node<'r>>, what: &str) {
        let shown = self.show(t);
        let mut d = Diagnostic::new(
            codes::NO_OPERATOR,
            format!("`{op}` is not defined for `{shown}`"),
            span,
            format!("`{op}` on `{shown}`"),
        )
        .note(what.to_string());
        if let Some(help) = operand.and_then(|e| self.operand_step(e, t)) {
            d = d.help(help);
        } else if let Kind::Adt(id, _) = self.kind(t)
            && matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=")
        {
            let (relation, fallback) = if self.logic && matches!(op, "==" | "!=") {
                ("logic.partial_equiv", "PartialEquiv")
            } else if matches!(op, "==" | "!=") {
                (CMP_PARTIAL_EQ, "PartialEq")
            } else {
                (CMP_PARTIAL_ORD, "PartialOrd")
            };
            let reader = self.cx.reader;
            let sigs = self.cx.sigs;
            let name = &sigs.adts[&id].name;
            let trait_id = reader.std().lang_item(relation);
            let iface = trait_id.map_or(fallback, |tr| reader.item(tr).name.as_str());
            if sigs.impls_of.get(&id).into_iter().flatten().any(|i| {
                matches!(sigs.impls[i.0 as usize].interface, Some((Def::Item(tr), _)) if Some(tr) == trait_id)
            }) {
                d = d.help(format!("check the bounds on the `{iface}` implementation for `{name}`"));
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
                if let Some(t) = self.bounded_operator(n, &op, false, span, (lt, l), &[r]) {
                    return t;
                }
                if self.operands(
                    &op,
                    span,
                    (l, "this side determines the expected type"),
                    lt,
                    r,
                ) {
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
                    why: self.why(
                        l.span(),
                        Reason::Said("this side determines the expected type"),
                    ),
                };
                self.check(r, Some(&exp));
                let mode = self.computing_code
                    && matches!(self.kind(self.shallow(lt)),Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.mode"));
                if !matches!(op.as_str(), "==" | "!=") || !(self.computing_name(lt) || mode) {
                    self.comparisons.push((n.index(), n.index(), span, lt));
                }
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
                                None,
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
                            None,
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
                if let Some(t) = self.bounded_operator(n, "-", true, span, (t, e), &[]) {
                    return t;
                }
                if !self.numeric(t, false) && self.kind(t) != Kind::LogicInt {
                    self.no_operator(
                        "-",
                        span,
                        t,
                        Some(e),
                        "negation is defined on signed integers and floats",
                    );
                    return self.error_ty();
                }
                self.negations.push((span, t));
                t
            }
            K::Bang => {
                let t = self.check(e, None);
                if let Some(t) = self.bounded_operator(n, "!", true, span, (t, e), &[]) {
                    return t;
                }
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
                            Some(e),
                            "`!` is defined on `bool`, and on integers bit by bit",
                        );
                        self.error_ty()
                    }
                }
            }
            _ => {
                self.check(e, None);
                self.error_ty()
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

    /// `l = r` where `l` is not a place (`values.place`).
    fn not_assigned(&mut self, l: Node<'r>, r: Node<'r>) -> Ty {
        let mut d = Diagnostic::new(
            codes::NOT_A_PLACE,
            "only a place can be assigned",
            l.span(),
            "not a place",
        );
        d = match self.called(self.place_base(l)) {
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
        self.unit()
    }

    fn assign(&mut self, n: Node<'r>) -> Ty {
        let parts = exprs(n);
        let (Some(l), Some(r)) = (parts.first().copied(), parts.get(1).copied()) else {
            return self.unit();
        };
        let (op, span) = self.operator(n);
        // what a method call on the left selects is known only then
        let lt = self.check_place(l, None, true);
        if !self.is_place(l) {
            return self.not_assigned(l, r);
        }
        self.require_mutable(l, "assigned");
        self.require_size(lt, l.span());
        if op == "=" {
            let exp = Exp {
                ty: lt,
                why: self.why(l.span(), Reason::Said("the place assigned")),
            };
            let assigned = self.check(r, Some(&exp));
            if !self.lending_blocks.is_empty() {
                let mut root = l;
                while matches!(
                    root.kind(),
                    K::FieldExpr | K::ParenExpr | K::IndexExpr | K::DerefExpr
                ) && let Some(base) = first_expr(root)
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
        } else if self
            .bounded_operator(n, &op, false, span, (lt, l), &[r])
            .is_none()
        {
            // `a op= b` is defined where `a op b` is
            self.operands(&op, span, (l, "the place assigned"), lt, r);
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
        left: (Node<'r>, &'static str),
        lt: Ty,
        r: Node<'r>,
    ) -> bool {
        // Overloaded operators have already had their normal lookup.
        // A code handle cannot supply the numeric type of its right operand.
        if self.computing_code && self.code_index(lt).is_some() {
            self.check(r, None);
            let ty = self.show(lt);
            self.report(
                Diagnostic::new(
                    codes::NO_OPERATOR,
                    format!("`{op}` is not defined for `{ty}`"),
                    span,
                    "the left operand is code for a value",
                )
                .help("write the operator inside a template and splice the code into it"),
            );
            return false;
        }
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
                why: self.why(left.0.span(), Reason::Said(left.1)),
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
            self.no_operator(op, span, lt, Some(left.0), what);
        }
        defined
    }

    fn struct_expr(&mut self, n: Node<'r>) -> Ty {
        let expected = self.model_expected.take();
        // The header fixes the type. A computed literal depends on both
        // its producer and the subject. Validate its entries at placement.
        if let Some((_, producer)) = self
            .cx
            .sigs
            .method_body(self.file, n.index(), self.sig.owner)
        {
            self.calls.push((n.index(), producer, Vec::new()));
            if let Some(subject) = self.cx.sigs.generated_subject(self.sig.owner) {
                self.cx.reader.item(subject);
            }
            return self.sig.ret;
        }
        if let Some(hole) =
            crate::items::subject_initializer(&self.cx.reader, self.file, n, self.sig)
        {
            let Some(code) = first_expr(hole) else {
                return self.error_ty();
            };
            let ty = self.check(code, None);
            if !self.fragment_list(ty, "macros.init") {
                self.report(*macros::stage(hole, "expected an initializer sequence"));
                return self.error_ty();
            }
            let subject = self.mk(Kind::Param(0));
            self.exprs.push((hole.index(), subject));
            if let Some(t) = expected {
                let t = self.resolved_type(t);
                let args = match self.kind(self.shallow(t)) {
                    Kind::Std(Std::Snap, args) => Some(args),
                    Kind::Associated(tr, _, args, _) if Some(tr) == self.cx.sigs.model_trait => {
                        Some(args)
                    }
                    _ => None,
                };
                if args.is_some_and(|args| self.tys.list(args) == [subject]) {
                    return t;
                }
            }
            return subject;
        }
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
            Some(Def::Item(id))
                if self.cx.sigs.aliases.contains_key(&id) && self.cx.reader.fragment_alias(id) =>
            {
                self.report(Diagnostic::new(
                    codes::MACRO_STAGE,
                    "a sequence cannot be built as a struct",
                    last.span(),
                    "write a template in a macro or helper",
                ));
                return self.error_ty();
            }
            Some(Def::Item(id)) => self.cx.sigs.adts.get(&id).map(|_| id),
            Some(Def::SelfType) => self.f.self_ty.and_then(|ty| match self.tys.kind(ty) {
                Kind::Adt(id, _) => Some(id),
                _ => None,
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
        if adt.name == "Error" && self.cx.reader.std().lang_item("macros.error") == Some(id) {
            self.report(Diagnostic::new(
                codes::MACRO_STAGE,
                "a macro error cannot be built as a struct",
                last.span(),
                "use `Error::at` while computing code",
            ));
            return self.error_ty();
        }
        if adt.name == "Name" && self.cx.reader.std().lang_item("macros.name") == Some(id) {
            self.report(Diagnostic::new(
                codes::MACRO_STAGE,
                "a name cannot be built as a struct",
                last.span(),
                "supply a string literal or compute a name in a macro helper",
            ));
            return self.error_ty();
        }
        if adt.name == "ConstArray"
            && self.cx.reader.std().lang_item("macros.const_array") == Some(id)
        {
            self.report(Diagnostic::new(
                codes::MACRO_STAGE,
                "a compile-time array cannot be built as a struct",
                last.span(),
                "only a macro receives collected arguments",
            ));
            return self.error_ty();
        }
        if adt.name == "Var" && self.cx.reader.std().lang_item("macros.var") == Some(id) {
            self.report(Diagnostic::new(
                codes::MACRO_STAGE,
                "a variable cannot be built as a struct",
                last.span(),
                "create a fresh binding with `Var::new`",
            ));
            return self.error_ty();
        }
        if adt.name == "Fragments"
            && self.cx.reader.std().lang_item("macros.fragments") == Some(id)
            && self.file != adt.file
        {
            self.report(Diagnostic::new(
                codes::MACRO_STAGE,
                "a statement list cannot be built as a struct",
                last.span(),
                "write a statement template in a macro or helper",
            ));
            return self.error_ty();
        }
        if (adt.name == "Some" && self.cx.reader.is_lang(id, "macros.some"))
            || (adt.name == "Type" && self.cx.reader.std().lang_item("macros.type") == Some(id))
            || (adt.name == "Pat" && self.cx.reader.std().lang_item("macros.pat") == Some(id))
            || (adt.name == "GeneratedEnum" && self.cx.reader.is_lang(id, "macros.generated_enum"))
            || (adt.name == "GeneratedStruct" && self.cx.reader.is_lang(id, "macros.record"))
            || (adt.name == "Impl" && self.cx.reader.std().lang_item("macros.impl") == Some(id))
            || (adt.name == "Enum" && self.cx.reader.std().lang_item("macros.enum") == Some(id))
            || (adt.name == "Decl" && self.cx.reader.std().lang_item("macros.decl") == Some(id))
            || (adt.name == "Struct" && self.cx.reader.std().lang_item("macros.struct") == Some(id))
            || self.cx.reader.fragment_entry(id, &adt.name)
        {
            self.report(Diagnostic::new(
                codes::MACRO_STAGE,
                "a template cannot be built as a struct",
                last.span(),
                "code has no runtime value",
            ));
            return self.error_ty();
        }
        if adt.name == "Expr" && self.cx.reader.std().lang_item("macros.expr") == Some(id) {
            self.report(
                Diagnostic::new(
                    codes::MACRO_STAGE,
                    "an expression cannot be built as a struct",
                    last.span(),
                    "code has no runtime value",
                )
                .help("write the expression itself, or use a template in a macro"),
            );
            return self.error_ty();
        }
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
        if adt.foreign_object {
            let name = adt.name.clone();
            let a = crate::objects::article(&name);
            self.report(
                crate::objects::only_foreign(
                    format!("only foreign code makes {a} `{name}`"),
                    n.span(),
                    "built here",
                    &name,
                )
                .help("call a foreign function that gives one"),
            );
            for i in &inits {
                self.field_init(*i, None);
            }
            return self.error_ty();
        }
        if !self.logic {
            self.require_projection(id, last.span(), None);
        }
        let named = match def {
            Some(Def::SelfType) => self.f.self_ty.and_then(|t| self.arguments_of(t, id)),
            _ => None,
        };
        let (args, model) = self.built_arguments(last, id, named, expected);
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
                    if !self.field_visible(adt, i) {
                        self.field_not_visible(name_tok, adt, i);
                    }
                    // Erasure does not remove a field's expected type. In particular,
                    // a literal in a permission record may need a logical number type.
                    let mut ty = self.tys.subst(adt.fields[i].ty, &args);
                    let values = self.field_values(adt, |_, s| s.fresh(VarKind::Any));
                    ty = self.tys.subst_fields(ty, &values);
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
    fn any_witnesses(&mut self, implementations: &mut Vec<ImplId>) -> Vec<BodyConstruction> {
        let mut built = Vec::new();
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
            if let Some((selected, impls)) = self.hidden_witnesses(span, any, binders, &witnesses) {
                retain_implementations(implementations, selected);
                built.push(BodyConstruction {
                    node,
                    witnesses,
                    impls,
                });
            }
        }
        built.sort_unstable_by_key(|c| c.node);
        built
    }

    /// Whether `witnesses`, hidden in the trait value type or `Some` type
    /// `any` whose binders are `binders`, meet their bounds
    /// (`gen.any.construct`, `gen.some.hide`); each failure is reported at
    /// `span`.
    fn hidden_witnesses(
        &mut self,
        span: Span,
        any: Ty,
        binders: List,
        witnesses: &[Ty],
    ) -> Option<(Vec<ImplId>, Vec<CallImpl>)> {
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
                maybe_local: flags & HIDDEN_LOCAL != 0,
                copy: flags & HIDDEN_COPY != 0,
                logical: flags & HIDDEN_LOGICAL != 0,
                literal: false,
                bound_nodes: Vec::new(),
                default: None,
                in_contract: false,
                closed: false,
                counts: false,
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
                            .map(|t| crate::items::instantiate(&mut self.tys, t, witnesses, 0))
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
                            crate::items::instantiate(&mut self.tys, projection, witnesses, 0);
                        let value = crate::items::instantiate(&mut self.tys, value, witnesses, 0);
                        equalities.push((i, projection, value));
                    }
                    _ => {}
                }
            }
        }
        // what may be hidden at all comes first; a `Some` hides any type
        // (`gen.some.type`)
        let dynamic = matches!(self.kind(any), Kind::Any(..));
        if dynamic && self.closed_witnesses(span, any, binders, witnesses) {
            return None;
        }
        let applications: Vec<TraitApplication> = required.iter().map(|(_, a)| a.clone()).collect();
        let evidence = match crate::queries::parameter_requirements(
            &self.cx.reader,
            self.cx.sigs,
            &self.tys,
            &self.f,
            (self.file, &generics),
            witnesses,
            &applications,
        ) {
            Ok(crate::queries::CallEvidence::Missing(missing)) => {
                self.missing_witness(span, any, witnesses, &required, missing);
                return None;
            }
            Ok(crate::queries::CallEvidence::Satisfied(selected, picked))
                if self.cx.locals && dynamic =>
            {
                self.call_impls(&applications, &picked, 0)
                    .map(|impls| (selected, impls))
            }
            _ => None,
        };
        let mut valid = true;
        for (i, projection, value) in equalities {
            let is = self.resolved_type(projection);
            if self.unify(is, value) {
                continue;
            }
            valid = false;
            let Kind::Associated(tr, member, ..) = self.kind(projection) else {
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
        if valid { evidence } else { None }
    }

    fn local_witness(&self, i: u32) -> Option<Ty> {
        self.let_somes
            .iter()
            .flat_map(|(_, _, bs)| bs)
            .find_map(|&(p, witness)| (p == i).then_some(witness))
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
                // A local opaque type carries the names of its initializer
                // (gen.some.opaque), including open lifetime keys.
                if let Some(witness) = self.local_witness(i) {
                    self.open_names(witness, out);
                    return;
                }
                let Some(g) = self.f.generics.get(i as usize) else {
                    return;
                };
                if !g.closed && !out.iter().any(|(n, _)| *n == t) {
                    out.push((t, g.kind != crate::items::GenericKind::Logical));
                }
            }
            Kind::KeyPart(key, _) => self.open_names(key, out),
            Kind::ScopedIndex(..) | Kind::ScopeKey(_) | Kind::LocalIndex(..) => {
                if !out.iter().any(|(n, _)| *n == t) {
                    out.push((t, false));
                }
            }
            Kind::Associated(_, _, l, own) => {
                for p in list(self, l).into_iter().chain(list(self, own)) {
                    self.open_names(p, out);
                }
            }
            Kind::Opaque(_, _, l)
            | Kind::Tuple(l)
            | Kind::Adt(_, l)
            | Kind::Std(_, l)
            | Kind::Hidden(l, _)
            | Kind::Trait(_, l) => {
                for p in list(self, l) {
                    self.open_names(p, out);
                }
            }
            Kind::Slice(e) | Kind::HiddenValue(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => {
                self.open_names(e, out)
            }
            Kind::Array(a, b) | Kind::Arrow(a, b) | Kind::Equal(a, b) => {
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
                    let shown = self.show(w);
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
                let (shown, key, any_shown) = (self.show(w), self.show(k), self.show(any));
                self.report(
                    Diagnostic::new(
                        codes::GENERIC_REQUIREMENT,
                        format!("`{shown}` mentions `{key}`, which the trait value type does not"),
                        span,
                        format!("`{shown}` is hidden as `{name}`"),
                    )
                    .note(format!("hiding `{shown}` in `{any_shown}` would hide `{key}`, so its scope could not be checked"))
                    .help(format!("name `{key}` in the trait value type, for example through an associated type such as `Needs = Alive<{key}>`")),
                );
                break;
            }
        }
        self.diags.len() > before
    }

    /// Check after inference, including a type supplied only by a borrow.
    /// The library declares the unsized queries and byte-class members.
    /// Their callers still need a sized argument for a by-value parameter.
    fn unsized_arguments(
        &mut self,
        span: Span,
        id: FnId,
        callee: &FnSig,
        arguments: &[Ty],
    ) -> bool {
        let sigs = self.cx.sigs;
        for (i, (g, &arg)) in callee.generics.iter().zip(arguments).enumerate() {
            if g.kind != GenericKind::Type || !crate::unsized_kind(sigs, self.kind(arg)) {
                continue;
            }
            let reader = &self.cx.reader;
            let by_value = |t| sigs.interner.global_kind(t) == Kind::Param(i as u32);
            // These queries and the byte-class parameters of chapter
            // functions accept unsized arguments (bytes.class). A user
            // function with the same bound still assumes a sized T.
            let query = [
                "layout.align",
                "layout.fits",
                "bytes.fits",
                "bytes.value_size",
            ]
            .into_iter()
            .any(|name| {
                reader
                    .std()
                    .lang_item(name)
                    .and_then(|item| sigs.fn_of_item.get(&item))
                    == Some(&id)
            });
            let bytes = callee.bounds.iter().any(|b| {
                by_value(b.receiver)
                    && ["bytes.into", "bytes.try", "bytes.from"]
                        .into_iter()
                        .any(|tag| reader.is_lang(b.interface, tag))
            });
            // A byte bound lets a body reason about the size of T.
            // Other borrowed parameters (including user-defined generic
            // accessors) retain their existing slice and text dispatch.
            if (!bytes || query || reader.unrecorded().world.in_std(reader.module(callee.file)))
                && !(callee.ret_mode == Mode::Val && by_value(callee.ret))
                && !callee
                    .params
                    .iter()
                    .any(|p| p.mode == Mode::Val && by_value(p.ty))
                && !(matches!(callee.receiver, Some((Mode::Val, _)))
                    && callee
                        .written_receiver
                        .or(callee.self_ty)
                        .is_some_and(by_value))
            {
                continue;
            }
            let name = self.show(arg);
            self.report(crate::unsized_value(&name, span));
            return true;
        }
        false
    }

    /// Each argument for a parameter bounded `Closed` mentions no open
    /// name (`gen.any.closed`).
    ///
    /// So is each type argument of an `extern fn` whose address is taken: it is
    /// compiled for each choice (`foreign.callback.generic`).
    fn closed_arguments(&mut self, span: Span, callee: &FnSig, arguments: &[Ty], address: bool) {
        for (g, &a) in callee.generics.iter().zip(arguments) {
            if g.closed || address {
                let of = if g.closed { "" } else { "the address of " };
                let requirer = format!("{of}`{}`", callee.name);
                self.closed_argument(span, &requirer, (callee.file, g), a);
            }
        }
    }

    /// `a`, given for the parameter `g` that `requirer` asks to be closed,
    /// mentions no open name.
    pub(super) fn closed_argument(
        &mut self,
        span: Span,
        requirer: &str,
        (file, g): (FileId, &Generic),
        a: Ty,
    ) {
        let mut open = Vec::new();
        self.open_names(a, &mut open);
        let Some(&(p, _)) = open.first() else {
            return;
        };
        let shown = if open.len() == 1 && p == self.final_type(a) {
            self.show(p)
        } else {
            self.show(a)
        };
        let param = self.show(p);
        let d = Diagnostic::new(
            codes::GENERIC_REQUIREMENT,
            format!("`{shown}` is not `Closed`, and {requirer} requires it"),
            span,
            format!("`{shown}` is given for `{}`", g.name),
        )
        .note(format!(
            "`{shown}` mentions `{param}`, which names something of this context"
        ));
        let d = if g.decl == u32::MAX || !g.closed {
            d
        } else {
            let at = self.cx.reader.node(file, g.decl).span();
            self.point(
                d,
                file,
                at,
                format!("`{}` is bounded `Closed` here", g.name),
            )
        };
        self.report(d.help("give an argument that mentions no parameter or key of this context"));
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
        use crate::queries::{Class, RequirementFailure as F};
        let shown = self.show(any);
        let lacks = match failure {
            F::Class(i, Class::Send) => self.why_local(witnesses[i]),
            _ => None,
        };
        let (message, i) = match failure {
            F::Endless(k) => {
                self.endless_requirement(&required[k].1, span);
                return;
            }
            F::Bound(k) => {
                let (i, b) = &required[k];
                let bound = self.show_bound(b);
                let ty = self.show(witnesses[*i]);
                (format!("`{ty}` does not implement `{bound}`"), *i)
            }
            F::Class(i, Class::Discard) => {
                let ty = self.show(witnesses[i]);
                (
                    format!("`{ty}` is linear, and the hidden type is `Discard`"),
                    i,
                )
            }
            F::Class(i, Class::Send) => {
                let ty = self.show(witnesses[i]);
                (
                    format!(
                        "`{ty}` may have to stay on one thread, and the hidden type has `Send`"
                    ),
                    i,
                )
            }
            F::Class(i, class) => {
                let (ty, class) = (self.show(witnesses[i]), class.name());
                (
                    format!("`{ty}` is not `{class}`, and the hidden type is"),
                    i,
                )
            }
            F::TypeArgument(i) => {
                let ty = self.show(witnesses[i]);
                (format!("`{ty}` does not meet its own requirements"), i)
            }
        };
        let name = binder_name(0, i as u32);
        let ty = self.show(witnesses[i]);
        let help = match failure {
            F::Class(_, Class::Discard) => format!(
                "hide a type that may be dropped, or write `?Discard` in the bound of `{name}`"
            ),
            F::Class(_, Class::Send) => {
                format!("hide a type with `Send`, or write `?Send` in the bound of `{name}`")
            }
            _ if matches!(self.kind(any), Kind::Some(..)) => {
                "hide a type that satisfies the bound".to_string()
            }
            _ => "hide a type that satisfies the bound, or build a different trait value type"
                .to_string(),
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
            .noted(lacks)
            .help(help),
        );
    }

    fn tuple_struct_literal(
        &mut self,
        n: Node<'r>,
        path: Node<'r>,
        id: ItemId,
        args: &[Node<'r>],
        expected: Option<Ty>,
    ) -> Ty {
        let named = self.named_arguments(path, id);
        let (targs, model) = self.built_arguments(path, id, named, expected);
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
            if !self.field_visible(adt, i) {
                self.field_not_visible(a, adt, i);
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
        for i in 0..adt.fields.len() {
            if !self.field_visible(adt, i) {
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
            // The implicit wildcard on the failure path owns a
            // temporary, whereas a place stays available to the caller.
            if !self.logic
                && mode == Mode::Val
                && value.is_some_and(|v| self.consumes_temporary(v))
                && self.opaque_linear(ty)
            {
                self.report(
                    Diagnostic::new(
                        codes::LINEAR_UNBOUND,
                        "a failed pattern would discard a linear temporary",
                        p.span(),
                        "left unbound on failure",
                    )
                    .help("use a match that consumes the value on every path"),
                );
            }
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

    /// Record that `n` calls std's `abort`.
    fn calls_abort(&mut self, n: Node<'r>) {
        if let Some(id) = self.cx.reader.std().lang_item("abort")
            && let Some(&fid) = self.cx.sigs.fn_of_item.get(&id)
        {
            self.calls.push((n.index(), fid, Vec::new()));
        }
    }

    fn if_expr(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>, at_result: bool) -> Ty {
        let Some((cond, then, els)) = n.conditional_parts() else {
            return self.unknown();
        };
        let kw = n.child(K::If).map_or(n.span(), |k| k.span());
        // the condition is a `bool`, in logical code too (`logic.if`): a
        // proposition is decided with `decide!` (`logic.decide`)
        let cexp = Exp {
            ty: self.bool(),
            why: self.why(kw, Reason::Said("the condition of `if` is a `bool`")),
        };
        if self.logic {
            let found = self.check(cond, None);
            if matches!(self.kind(found), Kind::Prop) {
                let written = cond.text(self.text);
                let d = Diagnostic::new(
                    codes::MISMATCH,
                    "the condition of `if` is a `bool`, and this is a proposition",
                    cond.span(),
                    "this is `Prop`",
                )
                .fix(
                    "decide the proposition",
                    cond.span(),
                    format!("decide!({written})"),
                );
                self.report(d);
            } else {
                self.expect(cond, found, Some(&cexp));
            }
        } else {
            self.check(cond, Some(&cexp));
        }
        self.condition_links(n, cond, "the `else` of this `if let`");
        match els {
            None => {
                // A repeated position supplies an empty sequence on the
                // false path. Member fills have the enclosing list type.
                let ty = if self.computing_code && n.child(K::Dollar).is_some() {
                    match exp {
                        Some(e) if self.fragment_list(e.ty, "macros.fn") => e.ty,
                        _ => self.statement_code(),
                    }
                } else {
                    self.unit()
                };
                self.block(then, Some(&Exp { ty, why: None }), false);
                self.expect(n, ty, exp);
                ty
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
                    Some(i) => self.check_place(i, None, mode == Mode::Mut),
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
        self.require_kept(p, ty, self.consumes_temporary(e));
    }

    /// A constructor temporary can be borrowed for the call, but
    /// matching it by value consumes it even if every field is ignored.
    fn consumes_temporary(&self, e: Node<'r>) -> bool {
        match e.kind() {
            K::ParenExpr | K::WithPerms => {
                first_expr(e).is_some_and(|v| self.consumes_temporary(v))
            }
            K::CallExpr
                if first_expr(e).and_then(last_segment).is_some_and(|name| {
                    matches!(
                        self.cx.reader.def(self.file, name.index()),
                        Some(Def::Variant(..))
                    )
                }) =>
            {
                true
            }
            _ => !self.is_place(e),
        }
    }

    /// How a scrutinee's value is held: a place reached through a local
    /// held by `&` or `&mut` is matched in that mode, so a pattern drops
    /// nothing of it (`ops.pat.modes`, `ops.pat.linear`).
    fn held_mode(&self, scrut: Option<Node<'r>>, mode: Mode) -> Mode {
        match scrut {
            // the place that a step yields is no part of the local's
            Some(s) if mode == Mode::Val && self.is_place(s) && self.steps_to(s).is_empty() => {
                match self.root(s) {
                    Some((decl, l)) if self.dropped_enum(decl, l.ty) && self.whole_local(s) => {
                        Mode::Val
                    }
                    root => root.map_or(Mode::Val, |(_, l)| l.mode),
                }
            }
            _ => mode,
        }
    }

    // A standalone arm has no enclosing function signature. Its
    // positional proofs can be checked as proofs now. Placement
    // checks the destination and the kernel checks each proposition.
    fn arm_operand(&mut self, body: Node<'r>) -> Option<Node<'r>> {
        let Some(list) = body.child(K::Args) else {
            self.report(*macros::stage(
                body,
                "expected positional proofs on a generated arm",
            ));
            return None;
        };
        let entries = exprs(list);
        if entries.is_empty() {
            self.report(missing_evidence(list));
        }
        for entry in entries {
            if entry.kind() == K::Hole {
                self.report(missing_evidence(entry));
                continue;
            }
            let ty = self.mk(Kind::Proof);
            self.logical(|cx| cx.check(entry, Some(&Exp { ty, why: None })));
        }
        first_expr(body)
    }

    /// Whether the local declared at `decl`, of type `ty`, is the `self` of
    /// an enum's own `drop`, whose payload that `drop` may take
    /// (`values.drop.fields`).
    fn dropped_enum(&self, decl: u32, ty: Ty) -> bool {
        let Kind::Adt(id, _) = self.kind(ty) else {
            return false;
        };
        let sigs = self.cx.sigs;
        let own = |imp: &crate::items::ImplSig| {
            (self.f.owner).is_some_and(|o| std::ptr::eq(imp, &sigs.impls[o.0 as usize]))
        };
        self.f.receiver.is_some_and(|(_, own)| own == decl)
            && sigs.drop_impl(id).is_some_and(own)
            && sigs.adts.get(&id).is_some_and(|a| a.kind == AdtKind::Enum)
    }

    /// Whether a place is a local by itself, not a part of one.
    fn whole_local(&self, e: Node<'r>) -> bool {
        let mut inner = e;
        while (inner.kind() == K::ParenExpr || self.same_place(inner))
            && let Some(of) = first_expr(inner)
        {
            inner = of;
        }
        inner.kind() == K::PathExpr
    }

    fn match_expr(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>, at_result: bool) -> Ty {
        // An Arms quotation is a partial match. Its patterns constrain
        // the input and its bodies constrain the output. Coverage belongs
        // to the consuming match, which must also work for an empty run.
        let partial = n.kind() == K::TemplateExpr;
        let scrut = (!partial).then(|| first_expr(n)).flatten();
        let (sty, mode) = if partial {
            (self.fresh(VarKind::Any), Mode::Val)
        } else {
            self.scrutinee(scrut)
        };
        let mut has_list = false;
        if partial || n.child(K::Splice).is_some() {
            for hole in n
                .children()
                .filter(|c| c.kind() == K::Splice && Some(c.index()) != scrut.map(|s| s.index()))
            {
                let Some(value) = first_expr(hole) else {
                    continue;
                };
                if !self.computing_code {
                    self.report(*macros::stage(value, "expected a sequence of match arms"));
                    continue;
                }
                let ty = self.check(value, None);
                if !self.fragment_list(ty, "macros.arm") {
                    self.report(*macros::stage(value, "expected a sequence of match arms"));
                }
                has_list = true;
                if partial
                    || mode == Mode::Mut
                    || (mode == Mode::Shr && !matches!(self.kind(sty), Kind::Param(_)))
                {
                    self.report(*macros::stage(
                        hole,
                        "expected a by-value match or shared subject",
                    ));
                }
                if self.cx.locals {
                    self.exprs.push((hole.index(), sty));
                }
            }
        }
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
                let of = std::mem::replace(&mut self.matched, scrut);
                if partial
                    && p.kind() == K::MacroPat
                    && let Some(site) = p.child(K::Splice)
                    && let Some(value) = first_expr(site)
                {
                    let descriptor = self.check(value, None);
                    if !matches!(self.kind(self.shallow(descriptor)),Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.pattern"))
                    {
                        self.report(*macros::stage(value, "expected a variant pattern"));
                    }
                    // The input is existential here. Placement must resolve
                    // the pattern against the actual consuming declaration.
                    let slot = self.unit();
                    if self.cx.locals {
                        self.exprs.push((site.index(), slot));
                        self.pats.push((p.index(), slot));
                    }
                } else {
                    self.pattern(p, sty, mode);
                }
                self.matched = of;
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
            let body = if partial && is_entries_after_value(body) {
                let Some(value) = self.arm_operand(body) else {
                    continue;
                };
                value
            } else {
                body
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
            if pat.is_some_and(|p| self.takes_proof(p)) {
                self.proof_gives_value(body.span(), t);
            }
            out = Some(match out {
                None => t,
                Some(o) => self.join(o, t),
            });
        }
        if has_list
            && arms.is_empty()
            && let Some(expected) = exp
        {
            out = Some(expected.ty);
        }
        // A snapshot of an abstract subject has no visible variants yet.
        // Placement checks the filled list against the concrete declaration.
        let deferred_snapshot = has_list
            && matches!(self.kind(sty), Kind::Std(Std::Snap, args)
                if matches!(self.tys.list(args), [t] if matches!(self.kind(*t), Kind::Param(_))));
        if !partial
            && !deferred_snapshot
            && let Some(at) = self.check_arms(n, sty, &arms)
        {
            // Keep the wildcard's type at the dollar. The emitter
            // need not repeat the pattern coverage analysis.
            if self.cx.locals {
                self.pats.push((at.index(), sty));
            }
            let empty = self.statement_code();
            if let Some((ty, why)) = result {
                self.expect(n, empty, Some(&Exp { ty, why }));
            }
            out = Some(empty);
            result = Some((empty, None));
        }
        // Ownership checks outstanding obligations in the other arms at exit.
        if self.held_mode(inner, mode) == Mode::Val {
            let temporary = inner.is_none_or(|e| self.consumes_temporary(e));
            for p in arms
                .iter()
                .filter_map(|a| a.children().find(|c| is_pattern(c.kind())))
            {
                self.require_kept(p, sty, temporary);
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
        if self.opaque_type(ty)
            && (!matches!(p.kind(), K::IdentPat | K::WildPat | K::RestPat)
                || p.parent().is_some_and(|parent| {
                    matches!(parent.kind(), K::MatchArm | K::LetExpr | K::MatchesExpr)
                }))
        {
            self.report(*macros::stage(p, "a Type cannot be matched on"));
            return;
        }
        // what the pattern takes apart, for the stages after this one
        if self.cx.locals {
            self.pats.push((p.index(), ty));
        }
        if matches!(
            p.kind(),
            K::WitnessPat | K::BindPat | K::TupleStructPat | K::PathPat
        ) && self.proof_pattern(p, ty)
        {
            return;
        }
        let shown = |s: &mut Self, t: Ty| s.show(t);
        match p.kind() {
            K::WildPat | K::RestPat => {}
            K::MacroPat
                if self.computing_code
                    && p.parent().is_some_and(|n| n.kind() == K::ClosureParam)
                    && p.child(K::Splice).is_some()
                    && mode == Mode::Val =>
            {
                self.check(p.child(K::Splice).unwrap(), Some(&Exp { ty, why: None }));
            }
            K::MacroPat => {
                if self.cx.reader.bool_pattern(self.file, p).is_some() {
                    let expected = self.bool();
                    self.expect(p, expected, Some(&Exp { ty, why: None }));
                } else {
                    self.report(Diagnostic::new(
                        codes::MACRO_UNSUPPORTED,
                        "expected a closed pattern macro",
                        p.span(),
                        "use a macro with no arguments returning `Pat<bool>`",
                    ));
                }
            }
            K::IdentPat => {
                if let Some(site) = p.child(K::Splice) {
                    if !self.computing_code || mode != Mode::Val {
                        self.report(Diagnostic::new(
                            codes::MACRO_STAGE,
                            "a binding splice needs a variable bound by value",
                            site.span(),
                            "bind a `Var<T>` in a computed template",
                        ));
                        return;
                    }
                    self.check(site, Some(&Exp { ty, why: None }));
                    return;
                }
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
                // a call's named result that a later one takes as a logical
                // type argument is the local this pattern binds it to
                // (`types.tuple.dependent`)
                let ty = self.shallow(ty);
                let ty = if Self::mentions(&self.tys, ty, Named::Component) {
                    let values: Vec<Ty> = subs.iter().map(|s| self.named_part(*s)).collect();
                    self.tys.subst_components(ty, &values)
                } else {
                    ty
                };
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
        // a pattern of an arm of a proposition is taken apart by
        // `proof_pattern`; anything else is not a name to bind
        self.pattern(first, ty, mode);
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
    fn slice_pattern(&mut self, p: Node<'r>, ty: Ty, mode: Mode) {
        let subs: Vec<Node<'r>> = p.children().filter(|c| is_pattern(c.kind())).collect();
        let is_rest = |s: &Node<'_>| {
            s.kind() == K::RestPat
                || (s.kind() == K::BindPat && s.children().any(|c| c.kind() == K::RestPat))
        };
        let rest = subs.iter().find(|s| is_rest(s)).copied();
        let written = subs.len() - usize::from(rest.is_some());
        let (elem, len) = match self.kind(ty) {
            Kind::Array(e, n) => (e, self.kind(self.shallow(n)).number()),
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
                    let left = self.mk(Kind::Numeral(n.saturating_sub(written as u64)));
                    self.mk(Kind::Array(elem, left))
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
        let scope = self.arm_scope.or(self.lexical_block).unwrap_or(p.span());
        let opened = self.open_hidden(p, any, binders, scope);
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

    /// A destructure and a checked field selector both introduce fresh
    /// abstract parameters with the bounds carried by the existential.
    fn open_hidden(&mut self, p: Node<'r>, any: Ty, binders: List, scope: Span) -> Vec<Ty> {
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
                maybe_local: flags & HIDDEN_LOCAL != 0,
                copy: flags & HIDDEN_COPY != 0,
                logical: flags & HIDDEN_LOGICAL != 0,
                literal: false,
                bound_nodes: Vec::new(),
                default: None,
                in_contract: false,
                closed: false,
                counts: false,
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
        opened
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
        let mut repeated = false;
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
            let start = self.exprs.len();
            self.check(*e, Some(&exp));
            if self.computing_code
                && !repeated
                && e.kind() == K::Splice
                && let Some(code) = first_expr(*e)
            {
                repeated = crate::templates::array_fill(code)
                    || self.exprs[start..]
                        .iter()
                        .rev()
                        .any(|&(at, ty)| at == code.index() && self.element_list(ty));
            }
            first.get_or_insert(e.span());
        }
        // A loop or stored fragment determines the final count at placement.
        if repeated {
            if let Some((_, whole)) = expected {
                return whole.ty;
            }
            self.report(Diagnostic::new(
                codes::MACRO_STAGE,
                "a repeated array needs an expected length",
                n.span(),
                "supply an array type here",
            ));
            return self.error_ty();
        }
        let len = self.mk(Kind::Numeral(elems.len() as u64));
        self.mk(Kind::Array(elem, len))
    }

    /// `[a; n]`, with `a` where `elem` is expected.
    fn repeated(&mut self, n: Node<'r>, elem: Option<&Exp<'r>>) -> Ty {
        let parts = exprs(n);
        let elem = match parts.first() {
            Some(e) => self.check(*e, elem),
            None => self.unknown(),
        };
        let len = match parts.get(1) {
            Some(l) => self.repeat_count(*l),
            None => self.unknown(),
        };
        // logical code names one value many times and copies nothing
        if !self.logic {
            self.repeats.push((n.span(), elem, len));
        }
        self.mk(Kind::Array(elem, len))
    }

    /// A logical arrow carries ordinary arguments, with no implicit
    /// proof obligations or permission steps. Instantiate the item at the
    /// expected arrow and retain the same bound evidence as a direct call.
    fn logical_function_item(&mut self, n: Node<'r>, exp: &Exp<'r>, fid: FnId) -> Ty {
        let f = &self.cx.sigs.fns[fid.0 as usize];
        let decl = self.cx.reader.node(f.file, f.node);
        let reason = if !f.logic {
            Some("is not a pure logic function")
        } else if decl.child(K::Needs).is_some() || decl.child(K::Gives).is_some() {
            Some("has a contract that the logical function type cannot express")
        } else if f.owner.is_some() || f.trait_owner.is_some() {
            Some("is a member requiring a receiver or trait selection")
        } else if f.generics.iter().any(|g| g.kind != GenericKind::Type) {
            Some("has a logical or constant parameter that must be supplied")
        } else if f.params.is_empty()
            || f.params.iter().any(|p| p.mode != Mode::Val)
            || f.ret_mode != Mode::Val
        {
            Some("does not have a nonempty list of value arguments and a value result")
        } else if self.f.file == f.file
            && self.f.node == f.node
            // a strategy that its own definition runs is refused where it
            // is run (`logic.strategy.names`)
            && !self.asks_for_evidence(exp.ty)
        {
            Some("is being defined here and must be called directly to check termination")
        } else {
            None
        };
        if let Some(reason) = reason {
            let d = Diagnostic::new(
                codes::MISMATCH,
                format!("`{}` {reason}", f.name),
                n.span(),
                "a logical function value is required here",
            );
            let d = self.point(d, f.file, f.name_span, "declared here".to_string());
            self.report(d);
            return self.error_ty();
        }
        let targs = self.generic_arguments(n, f, crate::items::last_args(n));
        let mut ty = self.tys.subst(f.ret, &targs);
        for p in f.params.iter().rev() {
            let param = self.tys.subst(p.ty, &targs);
            ty = self.mk(Kind::Arrow(param, ty));
        }
        self.expect(n, ty, Some(exp));
        self.calls.push((n.index(), fid, targs));
        ty
    }

    /// The name of a function where a function pointer is expected: its
    /// address, at the type its signature gives (`fn.pointer.from`,
    /// `fn.pointer.extern`, `trust.abi.pointer`).
    fn function_pointer(&mut self, n: Node<'r>, exp: &Exp<'r>, fid: FnId) -> Ty {
        let last = last_segment(n).expect("a named function");
        let f = &self.cx.sigs.fns[fid.0 as usize];
        let Kind::FnPtr(_, _, ext) = self.kind(self.shallow(exp.ty)) else {
            return self.unknown();
        };
        let decl = self.cx.reader.node(f.file, f.node);
        let foreign = decl.child(K::Extern).is_some() || crate::objects::imported(decl);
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
        let unsaid = self.unsaid_contract(f, decl);
        let why = if f.logic {
            Some("is a logic function")
        } else if f.owner.is_some() || f.trait_owner.is_some() {
            Some("is a member, and only a function declared on its own gives an address here")
        } else if ext && decl.child(K::Gives).is_some() {
            Some("has a `gives`, and an `extern fn` pointer has none")
        } else if f.ret_mode != Mode::Val {
            Some("returns a place, not a value")
        } else if f.generics.iter().any(|g| g.kind != GenericKind::Type) {
            Some("has a logical or const parameter, which a pointer cannot leave open")
        } else if Self::mentions(&self.tys, f.ret, Named::Component)
            || decl
                .child(K::Ret)
                .and_then(|r| r.child(K::NamedRet))
                .is_some_and(|named| {
                    let parts: Vec<_> = (named.children())
                        .filter(|c| c.kind() == K::Param)
                        .collect();
                    parts.len() > 1
                        && parts.iter().any(|p| {
                            p.children()
                                .find(|c| is_type_node(c.kind()))
                                .is_some_and(|ty| {
                                    crate::items::logical_type_node(&self.cx.reader, f.file, ty)
                                })
                        })
                })
        {
            Some("names a logical result, which a pointer has no place for")
        } else {
            unsaid.as_deref()
        };
        if let Some(why) = why {
            let d = Diagnostic::new(
                codes::FN_POINTER,
                format!("`{}` {why}, so it has no function pointer", f.name),
                last.span(),
                "its address is taken here",
            )
            .note("a function pointer type has the modes and types of the parameters, the result and the entries, and nothing else")
            .help("call this function directly, or pass one that calls it");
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
        params.extend(self.contract_parts(f, decl, &targs));
        let l = self.tys.mk_list(&params);
        let ret = self.tys.subst(f.ret, &targs);
        let t = self.mk(Kind::FnPtr(l, ret, ext));
        if self.other_contract(last.span(), f, t, exp.ty) {
            return t;
        }
        self.expect(n, t, Some(exp));
        if ext {
            self.extern_addresses.push(n.index());
        }
        // the use's generic arguments and what meets their bounds, for
        // the stages after this one, as for a call
        self.calls.push((n.index(), fid, targs));
        t
    }

    /// `f(a1, .., an)` through a function pointer (`fn.pointer.call`): the
    /// arguments at the parameters' types and modes, and the result.
    fn call_pointer(
        &mut self,
        n: Node<'r>,
        callee: Node<'r>,
        args: &[Node<'r>],
        (list, ret): (List, Ty),
    ) -> Ty {
        if self.logic {
            self.report(
                Diagnostic::new(
                    codes::NO_OPERATOR,
                    "a function pointer is not called in logical code",
                    callee.span(),
                    "called here",
                )
                .note("a function pointer has no model, so the logic knows nothing of what it returns"),
            );
            self.unchecked_args(args);
            return self.error_ty();
        }
        self.pointer_calls.push((n.index(), list));
        let params = self.pointer_contract(list).params;
        let name = callee.text(self.text).to_string();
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
            let (mode, ty) = self.lent(p);
            self.check_parameter_argument(a, &name, ("", mode, ty, span, self.file), false);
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
                let tr = self.cx.reader.item(id).name.clone();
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
            let (key, from) = (self.show(k), self.show(o.any));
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
                // The structural model or snapshot of another type is
                // known here: a runtime value would stand for it, but a
                // variant of this type never matches it.
                if let Some((of, _, _)) = self.model_view(ty)
                    && of != id
                {
                    let n = self.cx.sigs.adts[&id].generics.len();
                    let args = self.fresh_args(n);
                    let l = self.tys.mk_list(&args);
                    let found = self.mk(Kind::Adt(id, l));
                    self.mismatch(p, &Exp { ty, why: None }, found);
                    for s in subs {
                        let u = self.unknown();
                        self.pattern(s, u, mode);
                    }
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
                // as for a struct pattern by name: each field keeps its
                // declared carrier, a field written as a later field's
                // type argument being what its position binds
                // (`types.param.index`)
                let binder = |s: &Node<'r>| {
                    (s.kind() == K::IdentPat)
                        .then(|| s.child(K::Ident).map(|n| n.index()))
                        .flatten()
                };
                // the binder at each field's position, those after a `..`
                // counted from the end
                let mut bound: Vec<Option<u32>> = vec![None; adt.fields.len()];
                let rest = subs.iter().position(|s| s.kind() == K::RestPat);
                for (i, s) in subs.iter().enumerate() {
                    let at = match rest {
                        Some(r) if i > r => (adt.fields.len() + i).checked_sub(subs.len()),
                        Some(r) if i == r => None,
                        _ => Some(i),
                    };
                    if let Some(slot) = at.and_then(|at| bound.get_mut(at)) {
                        *slot = binder(s);
                    }
                }
                let positions: Vec<String> = adt.fields.iter().map(|f| f.name.clone()).collect();
                let field_values = self.field_values(adt, |field, s| {
                    let at = positions.iter().position(|n| *n == field.name);
                    match at.and_then(|i| bound.get(i).copied().flatten()) {
                        Some(decl) => s.mk(Kind::LocalTerm(decl)),
                        None => s.fresh(VarKind::Any),
                    }
                });
                let adt = &self.cx.sigs.adts[&id];
                let declared: Vec<Ty> = adt.fields.iter().map(|f| f.ty).collect();
                let mut fields: Vec<Ty> = declared
                    .into_iter()
                    .map(|t| {
                        let t = self.tys.subst(t, &args);
                        self.tys.subst_fields(t, &field_values)
                    })
                    .collect();
                let adt = &self.cx.sigs.adts[&id];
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
        // a pattern takes the value apart as it is: unlike an expression, no
        // value here is read as its model
        if !self.unify(made, ty) {
            self.mismatch(p, &Exp { ty, why: None }, made);
        }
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

    fn whole_subject_snapshot(&self, p: Node<'r>, ty: Ty) -> bool {
        if !(self.cx.module_template || self.computing_code)
            || !self.logic
            || p.child(K::RestPat).is_none()
            || p.child(K::FieldPat).is_some()
        {
            return false;
        }
        let Kind::Std(Std::Snap, args) = self.kind(ty) else {
            return false;
        };
        let [subject] = self.sig.generics.as_slice() else {
            return false;
        };
        let mut names = p
            .children()
            .take_while(|n| n.kind() != K::LBrace)
            .filter(|n| matches!(n.kind(), K::Ident | K::SelfUpper));
        let Some(name) = names.next() else {
            return false;
        };
        let method = if self.computing_code {
            let Some(method) = std::iter::successors(p.parent(), |n| n.parent())
                .take_while(|n| n.kind() != K::TemplateExpr)
                .find(|n| n.kind() == K::FnItem)
            else {
                return false;
            };
            method
        } else {
            self.cx.reader.node(self.file, self.sig.node)
        };
        names.next().is_none()
            && matches!(self.tys.list(args), [t] if matches!(self.kind(*t), Kind::Param(0)))
            && matches!(self.cx.reader.def(self.file, name.index()), Some(Def::Local(l))
                if l.kind == proverb_resolve::LocalKind::Generic && l.decl == subject.decl)
            && crate::items::record_subject(&self.cx.reader, self.file, method)
    }

    fn whole_record_model(&self, p: Node<'r>, ty: Ty) -> bool {
        if !self.computing_code || p.child(K::RestPat).is_none() || p.child(K::FieldPat).is_some() {
            return false;
        }
        let Some(param) = self.sig.params.first() else {
            return false;
        };
        let Kind::Adt(view, inputs) = self.kind(param.ty) else {
            return false;
        };
        // A declaration can select a record branch at evaluation time.
        // Placement checks the shape of the actual subject before the
        // single-constructor pattern can reach a proof.
        if !(self.cx.reader.is_lang(view, "macros.struct")
            || self.cx.reader.is_lang(view, "macros.decl"))
            || !matches!(self.tys.list(inputs), [t] if matches!(self.kind(*t), Kind::Param(0)))
        {
            return false;
        }
        // As in an ordinary logical match, the binder can name the
        // runtime type directly. Only its model is opened in the proof.
        match self.kind(ty) {
            Kind::Param(0) => self.logic,
            Kind::Associated(tr, _, args, _) => {
                Some(tr) == self.cx.sigs.model_trait && self.tys.list(inputs) == self.tys.list(args)
            }
            _ => false,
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
        // A generic record view reveals a single constructor, but its
        // model may only be destructured with the structural obligation.
        if self.computing_code
            && let Some(Def::Local(local)) = def
            && local.kind == proverb_resolve::LocalKind::Generic
            && let [subject] = self.sig.generics.as_slice()
            && local.decl == subject.decl
        {
            if self.whole_subject_snapshot(p, ty) {
                return;
            }
            if names.len() != 1 || !self.whole_record_model(p, ty) {
                self.report(*macros::stage(
                    p,
                    "expected a whole structural model pattern",
                ));
            } else if !subject.requires_derived_model(&self.cx.reader, self.file) {
                self.report(Diagnostic::new(
                    codes::MACRO_STAGE,
                    "opening the subject's model requires `DerivedModel`",
                    p.span(),
                    "add this bound to the subject",
                ));
            }
            return;
        }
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
        if adt.foreign_object {
            let name = adt.name.clone();
            self.report(
                crate::objects::only_foreign(
                    format!("no pattern takes `{name}` apart"),
                    p.span(),
                    "taken apart here",
                    &name,
                )
                .help("read a field in a contract with `.`"),
            );
            for f in fields {
                let u = self.error_ty();
                self.field_pattern(f, u, mode);
            }
            return;
        }
        if mode == Mode::Mut {
            self.require_projection(adt.item, p.span(), Some("borrowed by `&mut`"));
        }
        let (args, model) = self.adt_arguments(adt.item, Some(ty));
        let made = if model.is_some() {
            ty
        } else {
            let l = self.tys.mk_list(&args);
            self.mk(Kind::Adt(adt.item, l))
        };
        let exp = Exp { ty, why: None };
        self.expect(p, made, Some(&exp));
        // a field written as a later field's type argument is what the
        // pattern binds it to (`types.param.index`)
        let bound: Vec<(String, u32)> = fields
            .iter()
            .filter_map(|f| {
                let name = f.child(K::Ident)?;
                let binder = match f.children().find(|c| is_pattern(c.kind())) {
                    None => name.index(),
                    Some(sub) if sub.kind() == K::IdentPat => sub.child(K::Ident)?.index(),
                    Some(_) => return None,
                };
                Some((name.text(self.text).to_string(), binder))
            })
            .collect();
        let field_values = self.field_values(adt, |field, s| {
            match bound.iter().find(|(n, _)| *n == field.name) {
                Some(&(_, decl)) => s.mk(Kind::LocalTerm(decl)),
                None => s.fresh(VarKind::Any),
            }
        });
        let mut named = Vec::new();
        for f in fields {
            let Some(name_tok) = f.child(K::Ident) else {
                continue;
            };
            let name = name_tok.text(self.text);
            named.push(name);
            match adt.fields.iter().position(|x| x.name == name) {
                Some(i) => {
                    if !self.field_visible(adt, i) {
                        self.field_not_visible(name_tok, adt, i);
                    }
                    // Unpacking a logical field preserves its declared
                    // carrier. Its value indices are substituted later,
                    // when elaboration has all the sibling bindings.
                    let t = self.tys.subst(adt.fields[i].ty, &args);
                    let t = self.tys.subst_fields(t, &field_values);
                    let t = if let Some(view) = model {
                        self.part_model(view, t)
                    } else {
                        t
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

pub(crate) fn binder_name(level: u32, i: u32) -> String {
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

/// Whether a function is one of the layout queries of `foundation::mem`
/// (`mach.value`), by its language item.
pub(crate) fn is_layout_fn(world: &proverb_resolve::World, id: ItemId) -> bool {
    [
        "mem.size_of",
        "mem.align_of",
        "layout.size",
        "layout.align",
        "layout.log",
        "layout.count",
        "layout.fits",
    ]
    .into_iter()
    .any(|item| world.is_lang(id, item))
}

/// The member of a logical operator trait that its operator calls.
fn logic_operator_member(item: &str) -> Option<&'static str> {
    Some(match item {
        "logic.partial_equiv" => "equiv",
        "logic.sum" => "sum",
        "logic.difference" => "difference",
        "logic.product" => "product",
        "logic.quotient" => "quotient",
        "logic.remainder" => "remainder",
        "logic.intersection" => "intersection",
        "logic.union" => "unite",
        "logic.symmetric_difference" => "symmetric_difference",
        "logic.shift_left" => "shift_left",
        "logic.shift_right" => "shift_right",
        "logic.complement" => "complement",
        "logic.negation" => "negation",
        _ => return None,
    })
}

/// The proposition written in a proof type `@(..)`.
fn proposition_of(proof: Node<'_>) -> Option<Node<'_>> {
    proof.child(K::ParenExpr).or_else(|| proof.child(K::Lit))
}

/// `e` without the parentheses around it.
pub(crate) fn unparen(mut e: Node<'_>) -> Node<'_> {
    while e.kind() == K::ParenExpr
        && let Some(inner) = e.children().find(|c| !c.is_token())
    {
        e = inner;
    }
    e
}

/// Whether the closure `n`, where nothing says what is expected, is a proof
/// of a `forall` or an implication: a function of the logic there has each
/// parameter written with its type, and takes no proof.
fn proves(n: Node<'_>) -> bool {
    n.kind() == K::ClosureExpr
        && n.child(K::Params)
            .into_iter()
            .flat_map(|ps| ps.children())
            .filter(|c| c.kind() == K::ClosureParam)
            .any(|p| {
                p.children()
                    .find(|c| crate::items::is_type_node(c.kind()))
                    .is_none_or(|t| t.kind() == K::ProofType)
            })
}
