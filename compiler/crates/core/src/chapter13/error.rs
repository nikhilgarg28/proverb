//! A rejection of the chapter 13 checker, as structure: the rule that
//! rejects, the function, the statement and the rest of the message. The
//! model's `CoreError` (`CoreSpec.Exec`) has the same fields, and the
//! corpus compares the two field by field.

use serde::{Deserialize, Serialize};
use std::fmt;

/// A rule of chapter 13 (or of erased functions) that can reject.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Rule {
    #[serde(rename = "asm.block")]
    AsmBlock,
    #[serde(rename = "asm.jump")]
    AsmJump,
    #[serde(rename = "asm.label")]
    AsmLabel,
    #[serde(rename = "asm.code")]
    AsmCode,
    #[serde(rename = "asm.input")]
    AsmInput,
    #[serde(rename = "asm.instr")]
    AsmInstr,
    #[serde(rename = "asm.operand")]
    AsmOperand,
    #[serde(rename = "asm.reg")]
    AsmReg,
    #[serde(rename = "core.asm.mem")]
    AsmMem,
    #[serde(rename = "core.asm.mem.at")]
    AsmMemAt,
    #[serde(rename = "core.asm.part")]
    AsmPart,
    #[serde(rename = "core.asm.form")]
    AsmForm,
    #[serde(rename = "core.asm.addr")]
    AsmAddr,
    #[serde(rename = "core.place.ptr")]
    PlacePtr,
    #[serde(rename = "core.place.ptr.param")]
    PlacePtrParam,
    #[serde(rename = "core.place.offset")]
    PlaceOffset,
    #[serde(rename = "core.rval.addr")]
    RvalAddr,
    #[serde(rename = "core.rval.ptr")]
    RvalPtr,
    #[serde(rename = "core.any.close")]
    AnyClose,
    #[serde(rename = "core.any.construct")]
    AnyConstruct,
    #[serde(rename = "core.any.exit")]
    AnyExit,
    #[serde(rename = "core.any.held")]
    AnyHeld,
    #[serde(rename = "core.any.open")]
    AnyOpen,
    #[serde(rename = "core.any.type")]
    AnyType,
    #[serde(rename = "core.any.witness")]
    AnyWitness,
    #[serde(rename = "core.check.accessor")]
    CheckAccessor,
    #[serde(rename = "core.check.accessor-def")]
    CheckAccessorDef,
    #[serde(rename = "core.check.accessor.pass")]
    CheckAccessorPass,
    #[serde(rename = "core.check.apart")]
    CheckApart,
    #[serde(rename = "core.check.assign")]
    CheckAssign,
    #[serde(rename = "core.check.call")]
    CheckCall,
    #[serde(rename = "core.check.call-pointer")]
    CheckCallPointer,
    #[serde(rename = "core.check.call.part")]
    CheckCallPart,
    #[serde(rename = "core.check.abort")]
    CheckAbort,
    #[serde(rename = "core.check.absurd")]
    CheckAbsurd,
    #[serde(rename = "core.check.case")]
    CheckCase,
    #[serde(rename = "core.check.clear")]
    CheckClear,
    #[serde(rename = "core.check.bind")]
    CheckBind,
    #[serde(rename = "core.level")]
    Level,
    #[serde(rename = "core.level.check")]
    LevelCheck,
    #[serde(rename = "core.check.const")]
    CheckConst,
    #[serde(rename = "core.check.construct")]
    CheckConstruct,
    #[serde(rename = "core.check.copy")]
    CheckCopy,
    #[serde(rename = "core.check.destruct")]
    CheckDestruct,
    #[serde(rename = "core.check.drop-def")]
    CheckDropDef,
    #[serde(rename = "core.check.element")]
    CheckElement,
    #[serde(rename = "core.check.array-loan")]
    CheckArrayLoan,
    #[serde(rename = "core.check.end")]
    CheckEnd,
    #[serde(rename = "core.check.enter")]
    CheckEnter,
    #[serde(rename = "core.check.enter.pinned")]
    CheckEnterPinned,
    #[serde(rename = "core.check.fn-address")]
    CheckFnAddress,
    #[serde(rename = "core.check.static-addr")]
    CheckStaticAddr,
    #[serde(rename = "core.check.hold")]
    CheckHold,
    #[serde(rename = "core.check.instance")]
    CheckInstance,
    #[serde(rename = "core.check.hold.exit")]
    CheckHoldExit,
    #[serde(rename = "core.check.join")]
    CheckJoin,
    #[serde(rename = "core.check.len")]
    CheckLen,
    #[serde(rename = "core.check.replace")]
    CheckReplace,
    #[serde(rename = "core.check.literal")]
    CheckLiteral,
    #[serde(rename = "core.check.loop")]
    CheckLoop,
    #[serde(rename = "core.check.move")]
    CheckMove,
    #[serde(rename = "core.check.pack")]
    CheckPack,
    #[serde(rename = "core.check.prim")]
    CheckPrim,
    #[serde(rename = "core.check.bound")]
    CheckBound,
    #[serde(rename = "core.check.merged")]
    CheckMerged,
    #[serde(rename = "core.check.place-tuple")]
    CheckPlaceTuple,
    #[serde(rename = "core.check.put")]
    CheckPut,
    #[serde(rename = "core.check.release")]
    CheckRelease,
    #[serde(rename = "core.check.return")]
    CheckReturn,
    #[serde(rename = "core.check.select")]
    CheckSelect,
    #[serde(rename = "core.check.foreign")]
    CheckForeign,
    #[serde(rename = "core.check.spare")]
    CheckSpare,
    #[serde(rename = "core.check.static")]
    CheckStatic,
    #[serde(rename = "core.check.static-mut")]
    CheckStaticMut,
    #[serde(rename = "static.align")]
    StaticAlign,
    #[serde(rename = "core.check.take")]
    CheckTake,
    #[serde(rename = "core.check.trait")]
    CheckTrait,
    #[serde(rename = "core.check.trait.acyclic")]
    CheckTraitAcyclic,
    #[serde(rename = "core.check.evidence")]
    CheckEvidence,
    #[serde(rename = "core.check.impl.founded")]
    CheckImplFounded,
    #[serde(rename = "core.check.impl.founded.assoc")]
    CheckImplFoundedAssoc,
    #[serde(rename = "core.check.unpack")]
    CheckUnpack,
    #[serde(rename = "core.ctx")]
    Ctx,
    #[serde(rename = "core.ctx.drop")]
    CtxDrop,
    #[serde(rename = "core.ctx.unsized")]
    CtxUnsized,
    #[serde(rename = "core.syntax.decls")]
    SyntaxDecls,
    #[serde(rename = "core.syntax.functions")]
    SyntaxFunctions,
    #[serde(rename = "core.syntax.places")]
    SyntaxPlaces,
    #[serde(rename = "core.syntax.statements")]
    SyntaxStatements,
    #[serde(rename = "core.syntax.terms")]
    SyntaxTerms,
    #[serde(rename = "core.type.exact")]
    TypeExact,
    #[serde(rename = "elab.hole")]
    ElabHole,
    #[serde(rename = "fn.erase")]
    FnErase,
    #[serde(rename = "types.decl.finite")]
    TypesDeclFinite,
    #[serde(rename = "fn.erase.body")]
    FnEraseBody,
    #[serde(rename = "fn.erase.signature")]
    FnEraseSignature,
    #[serde(rename = "gen.recursion")]
    GenRecursion,
    #[serde(rename = "mem.block.uninit")]
    MemBlockUninit,
    #[serde(rename = "logic.transport")]
    LogicTransport,
    #[serde(rename = "foreign.object.foreign")]
    ForeignObject,
    #[serde(rename = "cell.primitive")]
    CellPrimitive,
    #[serde(rename = "perm.struct")]
    PermStruct,
    #[serde(rename = "layout.repr.common")]
    LayoutReprCommon,
    #[serde(rename = "layout.repr.tag")]
    LayoutReprTag,
    #[serde(rename = "types.class.phantom")]
    TypesClassPhantom,
    #[serde(rename = "types.tuple.dependent")]
    TypesTupleDependent,
}

impl Rule {
    /// The rule's identifier in the specification.
    pub fn id(self) -> &'static str {
        match self {
            Rule::CheckAccessor => "core.check.accessor",
            Rule::CheckAccessorDef => "core.check.accessor-def",
            Rule::CheckAccessorPass => "core.check.accessor.pass",
            Rule::CheckApart => "core.check.apart",
            Rule::CheckAssign => "core.check.assign",
            Rule::CheckCall => "core.check.call",
            Rule::CheckCallPointer => "core.check.call-pointer",
            Rule::CheckCallPart => "core.check.call.part",
            Rule::CheckAbort => "core.check.abort",
            Rule::CheckAbsurd => "core.check.absurd",
            Rule::CheckCase => "core.check.case",
            Rule::CheckClear => "core.check.clear",
            Rule::CheckBind => "core.check.bind",
            Rule::Level => "core.level",
            Rule::LevelCheck => "core.level.check",
            Rule::CheckConst => "core.check.const",
            Rule::CheckConstruct => "core.check.construct",
            Rule::CheckCopy => "core.check.copy",
            Rule::CheckDestruct => "core.check.destruct",
            Rule::CheckDropDef => "core.check.drop-def",
            Rule::CheckArrayLoan => "core.check.array-loan",
            Rule::CheckElement => "core.check.element",
            Rule::CheckEnd => "core.check.end",
            Rule::CheckEnter => "core.check.enter",
            Rule::CheckInstance => "core.check.instance",
            Rule::CheckEnterPinned => "core.check.enter.pinned",
            Rule::CheckFnAddress => "core.check.fn-address",
            Rule::CheckStaticAddr => "core.check.static-addr",
            Rule::CheckHold => "core.check.hold",
            Rule::CheckHoldExit => "core.check.hold.exit",
            Rule::CheckJoin => "core.check.join",
            Rule::CheckLen => "core.check.len",
            Rule::CheckReplace => "core.check.replace",
            Rule::CheckLiteral => "core.check.literal",
            Rule::CheckLoop => "core.check.loop",
            Rule::CheckMove => "core.check.move",
            Rule::CheckPack => "core.check.pack",
            Rule::CheckPrim => "core.check.prim",
            Rule::CheckBound => "core.check.bound",
            Rule::CheckMerged => "core.check.merged",
            Rule::CheckPlaceTuple => "core.check.place-tuple",
            Rule::CheckPut => "core.check.put",
            Rule::CheckRelease => "core.check.release",
            Rule::CheckReturn => "core.check.return",
            Rule::CheckSelect => "core.check.select",
            Rule::CheckForeign => "core.check.foreign",
            Rule::CheckSpare => "core.check.spare",
            Rule::CheckStatic => "core.check.static",
            Rule::CheckStaticMut => "core.check.static-mut",
            Rule::StaticAlign => "static.align",
            Rule::CheckTake => "core.check.take",
            Rule::CheckTraitAcyclic => "core.check.trait.acyclic",
            Rule::CheckTrait => "core.check.trait",
            Rule::CheckEvidence => "core.check.evidence",
            Rule::CheckImplFounded => "core.check.impl.founded",
            Rule::CheckImplFoundedAssoc => "core.check.impl.founded.assoc",
            Rule::TypesDeclFinite => "types.decl.finite",
            Rule::CheckUnpack => "core.check.unpack",
            Rule::Ctx => "core.ctx",
            Rule::CtxDrop => "core.ctx.drop",
            Rule::CtxUnsized => "core.ctx.unsized",
            Rule::SyntaxDecls => "core.syntax.decls",
            Rule::SyntaxFunctions => "core.syntax.functions",
            Rule::SyntaxPlaces => "core.syntax.places",
            Rule::SyntaxStatements => "core.syntax.statements",
            Rule::SyntaxTerms => "core.syntax.terms",
            Rule::TypeExact => "core.type.exact",
            Rule::ElabHole => "elab.hole",
            Rule::AsmBlock => "asm.block",
            Rule::AsmJump => "asm.jump",
            Rule::AsmLabel => "asm.label",
            Rule::AsmCode => "asm.code",
            Rule::AsmInput => "asm.input",
            Rule::AsmInstr => "asm.instr",
            Rule::AsmOperand => "asm.operand",
            Rule::AsmReg => "asm.reg",
            Rule::AsmMem => "core.asm.mem",
            Rule::AsmMemAt => "core.asm.mem.at",
            Rule::AsmPart => "core.asm.part",
            Rule::AsmForm => "core.asm.form",
            Rule::AsmAddr => "core.asm.addr",
            Rule::PlacePtr => "core.place.ptr",
            Rule::PlacePtrParam => "core.place.ptr.param",
            Rule::PlaceOffset => "core.place.offset",
            Rule::RvalAddr => "core.rval.addr",
            Rule::RvalPtr => "core.rval.ptr",
            Rule::AnyClose => "core.any.close",
            Rule::AnyConstruct => "core.any.construct",
            Rule::AnyExit => "core.any.exit",
            Rule::AnyHeld => "core.any.held",
            Rule::AnyOpen => "core.any.open",
            Rule::AnyType => "core.any.type",
            Rule::AnyWitness => "core.any.witness",
            Rule::FnErase => "fn.erase",
            Rule::FnEraseBody => "fn.erase.body",
            Rule::FnEraseSignature => "fn.erase.signature",
            Rule::GenRecursion => "gen.recursion",
            Rule::MemBlockUninit => "mem.block.uninit",
            Rule::LogicTransport => "logic.transport",
            Rule::ForeignObject => "foreign.object.foreign",
            Rule::CellPrimitive => "cell.primitive",
            Rule::PermStruct => "perm.struct",
            Rule::LayoutReprCommon => "layout.repr.common",
            Rule::LayoutReprTag => "layout.repr.tag",
            Rule::TypesClassPhantom => "types.class.phantom",
            Rule::TypesTupleDependent => "types.tuple.dependent",
        }
    }
}

impl fmt::Display for Rule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.id())
    }
}

/// Which index of a permission field disagrees at pack time.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldIndex {
    pub field: String,
    pub permission: String,
    pub index: usize,
}

/// Extra context for source diagnostics. This is attached only when a
/// particular premise fails. The portable judgment shared with Lean
/// consists of the declaration, rule, path and detail alone.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cause {
    UnavailableCopy,
    UnavailableMove,
    MoveFromShared,
    /// An argument is lent by `&` while its place is held by `&mut`.
    LentExclusively,
    PartlyMoved,
    InconsistentMove,
    IncompleteReturn,
    AliasIncomplete,
    NoDrop,
    LocalRoot,
    DependentField,
    /// A field lent for exclusive access that a sibling's type mentions.
    DependentPart,
    /// A struct opened outside the module that may see all its fields.
    SealedOpen,
    OverlappingResults,
    HeldResult,
    HeldPayload,
    BindingType,
    LogicalBinding(usize),
    NestedBinding(Box<crate::proof_kernel::Term>),
    JoinProof,
    ReturnGuarantee,
    PermissionType,
    RecordIndices,
    /// Function pointer types that differ only in the proofs that a call
    /// takes and gives.
    PointerProofs,
    /// A proof named after a form with branches that they do not give alike.
    BranchProofs,
    /// An erased function that can reach a cycle, possibly indirectly.
    ErasedCycle(String),
    FieldIndex(Box<FieldIndex>),
    /// A whole bounds obligation left to search, identified within its body.
    MissingBounds(u32),
    /// A hole left to search, identified within its body, that no proof
    /// was found for.
    Hole(u32),
    IndexProof,
    RangeProof,
    ArithmeticProof {
        op: super::ArithOp,
        width: u32,
        signed: bool,
        size: bool,
    },
    TraitSignature,
    TraitGuarantee(usize),
}

/// A rejection. `decl` names the function whose signature or body is
/// rejected, empty for the program as a whole. `path` locates the
/// statement in the body: `[n]` is the `n`th statement of the body's chain
/// (from 0), and `n, i, p..` the statement at `p..` in child `i` of the
/// `n`th statement, where a `case`'s children are its arms in order and a
/// `join`'s or `loop`'s are its body (0) and its rest (1). An error outside
/// any statement has the empty path.
#[derive(Debug, Clone, Eq, Serialize, Deserialize)]
pub struct CoreError {
    #[serde(default)]
    pub decl: String,
    pub rule: Rule,
    #[serde(default)]
    pub path: Vec<u32>,
    pub detail: String,
    #[serde(skip)]
    pub cause: Option<Cause>,
    /// Why elaboration's search found no proof, for the diagnostic only.
    /// Like `cause`, outside equality and the comparison with the model.
    #[serde(skip)]
    pub why: Option<Box<Why>>,
}

/// Why elaboration's search found no proof.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Why {
    /// In the program's words (`logic.hole.linear.fail`).
    Note(Box<str>),
    /// What a strategy was left with, or why it stopped.
    Strategy(Box<Unfound>),
    /// The proposition is `False`, whatever is known.
    False,
    /// The compiler broke a rule of its own.
    Broken(Box<str>),
}

/// The diagnostic of a strategy that found no proof
/// (`logic.strategy.run`), placed at the strategy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unfound {
    /// The hole the strategy was to fill.
    pub hole: u32,
    pub code: u16,
    pub message: String,
    pub label: String,
    pub notes: Vec<String>,
    pub help: String,
}

// Equality is equality of the four model fields, including the exact
// detail. A diagnostic hint is local to a check and absent after replay.
impl PartialEq for CoreError {
    fn eq(&self, other: &Self) -> bool {
        self.rule == other.rule
            && self.decl == other.decl
            && self.path == other.path
            && self.detail == other.detail
    }
}

impl CoreError {
    pub fn new(rule: Rule, detail: impl Into<String>) -> Self {
        CoreError {
            decl: String::new(),
            rule,
            path: vec![],
            detail: detail.into(),
            cause: None,
            why: None,
        }
    }

    pub(super) fn because(mut self, cause: Cause) -> Self {
        self.cause = Some(cause);
        self
    }

    /// The error seen from the statement before: one further along the chain.
    pub fn next(mut self) -> Self {
        if let Some(n) = self.path.first_mut() {
            *n += 1;
        }
        self
    }

    /// The error seen from the statement whose child `i` raised it.
    pub fn child(mut self, i: u32) -> Self {
        self.path.splice(0..0, [0, i]);
        self
    }

    /// An error raised by a statement itself.
    pub fn here(mut self) -> Self {
        if self.path.is_empty() {
            self.path.push(0);
        }
        self
    }

    /// The error as one of the function `f`'s.
    pub fn in_decl(mut self, f: &str) -> Self {
        self.decl = f.to_string();
        self
    }

    /// The error as the declaration `d`'s, unless a declaration already
    /// owns it (`CoreError.orDecl`).
    pub fn or_decl(mut self, d: &str) -> Self {
        if self.decl.is_empty() {
            self.decl = d.to_string();
        }
        self
    }
}

impl fmt::Display for CoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.decl.is_empty() {
            write!(f, "{}: ", self.decl)?;
        }
        write!(f, "{}: {}", self.rule, self.detail)
    }
}

impl std::error::Error for CoreError {}
