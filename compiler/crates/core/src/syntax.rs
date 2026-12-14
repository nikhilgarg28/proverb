//! The core calculus (chapter 13 of the specification), as data.
//!
//! This is the fragment the Lean model covers, constructor for constructor.
//! The serialized form is described in `SCHEMA.md`.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub enum Mode {
    #[default]
    Val,
    Shr,
    Mut,
}

/// The discriminator is observed before the selected arm can transfer any payload.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CaseAccess {
    MoveBound,
    /// Bind the selected payload fields by shared reference.
    ShareBound,
    #[serde(untagged)]
    Borrow(Mode),
}

/// A logical term.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Term {
    Var(String),
    Nat(u64),
    /// Logical naturals beyond the compact representation, serialized as decimal.
    BigNat(#[serde(with = "decimal_nat")] num_bigint::BigUint),
    Bool(bool),
    Const(String),
    /// A byte sequence stored compactly as UTF-8 text.
    Bytes(String),
    App(Box<Term>, Box<Term>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Ty {
    /// Bound ordinary parameter; never a forgeable empty struct.
    Param(String),
    Apply(String, Vec<Ty>, Vec<Term>),
    Assoc(String, Box<Ty>, Vec<Ty>, Vec<Term>, String, Vec<Term>),
    Int(u32),
    SInt(u32),
    /// Resolved usize/isize: fixed width and retained source identity.
    TargetInt(u32, bool),
    Char,
    Float(u32),
    Bool,
    Unit,
    Ptr(Box<Ty>),
    Named(String),
    Indexed(String, Vec<Term>),
    Array(Box<Ty>, u64),
    Slice(Box<Ty>),
    Str,
    FnPtr(Vec<(Mode, Ty)>, Box<Ty>),
    ExternFn(Vec<Ty>, Box<Ty>),
    /// A permission type `K(index)`.
    Perm(String, Term),
    /// `Ref<k, T>`, or with `true`, `RefMut<k, T>`.
    Ref(Term, bool, Box<Ty>),
}

impl Ty {
    /// The declaration a named or indexed type refers to.
    pub fn decl_name(&self) -> Option<&str> {
        match self {
            Self::Named(n) | Self::Indexed(n, _) => Some(n),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Place {
    Loc(String),
    Field(String, String),
    Elem(Root, Ix),
    Range(Root, Ix, Ix),
    Stat(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Root {
    Loc(String),
    Stat(String),
}
impl Root {
    pub fn name(&self) -> &str {
        match self {
            Self::Loc(x) | Self::Stat(x) => x,
        }
    }
    pub fn place(&self) -> Place {
        match self {
            Self::Loc(x) => Place::Loc(x.clone()),
            Self::Stat(x) => Place::Stat(x.clone()),
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Ix {
    Loc(String),
    Lit(u64),
}

impl Place {
    pub fn is_static(&self) -> bool {
        matches!(
            self,
            Self::Stat(_) | Self::Elem(Root::Stat(_), _) | Self::Range(Root::Stat(_), _, _)
        )
    }
    pub fn root(&self) -> &str {
        match self {
            Place::Loc(x) | Place::Field(x, _) => x,
            Place::Stat(x) => x,
            Place::Elem(r, _) | Place::Range(r, _, _) => r.name(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    Nat(u64),
    /// Width, signedness, canonical decimal mathematical value.
    Integer(u32, bool, String),
    TargetInteger(u32, bool, String),
    Char(u32),
    FnAddr(String),
    FnInstance(CallTarget),
    Bool(bool),
    Unit,
}

/// A mathematical runtime integer, including values above i128::MAX.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(untagged)]
pub enum IntegerValue {
    Signed(i128),
    Unsigned(u128),
}

impl IntegerValue {
    pub fn parse(text: &str, signed: bool) -> Option<Self> {
        if signed {
            text.parse().ok().map(Self::Signed)
        } else {
            text.parse().ok().map(Self::Unsigned)
        }
    }

    pub fn signed_min(bits: u32) -> i128 {
        i128::MIN >> (128 - bits)
    }

    pub fn unsigned_max(bits: u32) -> u128 {
        u128::MAX >> (128 - bits)
    }

    pub fn fits(self, bits: u32, signed: bool) -> bool {
        match self {
            Self::Signed(n) if signed => {
                (Self::signed_min(bits)..=!Self::signed_min(bits)).contains(&n)
            }
            Self::Unsigned(n) if !signed => n <= Self::unsigned_max(bits),
            _ => false,
        }
    }

    pub fn bits(self) -> u128 {
        match self {
            Self::Signed(n) => n as u128,
            Self::Unsigned(n) => n,
        }
    }
}

impl std::fmt::Display for IntegerValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Signed(n) => n.fmt(f),
            Self::Unsigned(n) => n.fmt(f),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Arg {
    Val(Operand),
    Shr(Place),
    Mut(Place),
}

/// A permission argument: a variable of the logical context.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum LArg {
    Own(String),
    Shr(String),
    Mut(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnaryOp {
    CharCode,
    CharFrom,
    FloatFromBits,
    FloatToBits,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum RVal {
    Use(Operand),
    Prim(String, Operand, Operand),
    Unary(UnaryOp, Operand),
    /// function, arguments, permission arguments, names for the permissions given
    Call(String, Vec<Arg>, Vec<LArg>, Vec<String>),
    Instance(CallTarget, Vec<Arg>, Vec<LArg>, Vec<String>),
    Construct(Ty, Vec<(String, Operand)>),
    Variant(Ty, String, Vec<Operand>),
    Struct(String, Vec<(String, Operand)>),
    Enum(String, String, Vec<Operand>),
    Array(Vec<Operand>),
    EmptyArray(Ty),
    ArrayRepeat(Operand, u64),
    Len(Place),
    CallPtr(Operand, Vec<Arg>),
    /// read through a reference; the second name is the lifetime's deed
    Deref(String, String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Arm {
    pub variant: String,
    pub binds: Vec<String>,
    pub body: Stmt,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum DeedFamily {
    Closed(crate::proof_kernel::Term),
    Captured {
        predicate: crate::proof_kernel::Term,
        captures: Vec<String>,
    },
}

impl DeedFamily {
    pub(crate) fn parts(&self) -> (&crate::proof_kernel::Term, &[String]) {
        match self {
            Self::Closed(predicate) => (predicate, &[]),
            Self::Captured {
                predicate,
                captures,
            } => (predicate, captures),
        }
    }

    pub(crate) fn predicate_mut(&mut self) -> &mut crate::proof_kernel::Term {
        match self {
            Self::Closed(predicate) | Self::Captured { predicate, .. } => predicate,
        }
    }
}

pub type DeedProof = DeedFamily;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum DeedInput {
    Term(crate::proof_kernel::Term),
    /// An obligation in the runtime certificate, checked against the
    /// ledger's required proposition under the exact capture identities.
    Required {
        required: String,
        proof: DeedProof,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DeedStep {
    /// Read a scalar local at this point and bind its logical snapshot.
    Snapshot(String, Ty),
    /// Give an observation an identity for a later exported proof.
    CaptureSnapshot(String, Ty, String),
    /// Carrier, stake, validity proof, and fresh result names.
    Create(Ty, crate::proof_kernel::Term, DeedInput, String, String),
    /// Consume one deed and bind two stakes at its asset.
    Split(
        String,
        crate::proof_kernel::Term,
        crate::proof_kernel::Term,
        String,
        String,
    ),
    /// Consume two deeds at one asset and bind their combined stake.
    Join(String, String, String),
    /// Move a deed, optionally checking equal new indices at the same carrier.
    Transfer(String, Option<Box<(DeedIndex, DeedIndex)>>, String),
    /// Erased permission storage for the deed fields of a local record.
    Record(DeedRecordStep),
    /// Shared borrow of a live deed and the result proof's name.
    Validate(String, String),
    /// Validate with a proof type exported over the generic witness telescope.
    ValidateProof(String, String, DeedProof),
    /// Supply ordinary certificate evidence after checking a proof in the ledger.
    ExportProof(String, crate::proof_kernel::Term, DeedProof),
    /// Share the exact ledger binder with the ordinary certificate.
    ExportValue(String, usize, DeedFamily),
    /// Require a checked certificate proof and bind it in the ledger.
    ImportProof(String, String, DeedProof),
    /// Consume an old deed, checking the replacement against every frame.
    Update(String, crate::proof_kernel::Term, DeedInput, String),
    /// Borrow two deeds at one asset, with proof of distinct stakes.
    ValidateTwo(String, String, DeedInput, String),
    /// ValidateTwo with a proof type exported over the generic witness telescope.
    ValidateTwoProof(String, String, DeedInput, String, DeedProof),
    /// Call a checked charter function with logical and permission arguments.
    Call(
        String,
        Vec<crate::proof_kernel::Term>,
        Vec<LArg>,
        Vec<String>,
    ),
    /// Instantiate a free charter function with its checked logical witnesses.
    CallInstance(
        CallTarget,
        Vec<crate::proof_kernel::Term>,
        Vec<LArg>,
        Vec<String>,
    ),
    /// Return typed logical results and owned deeds from a checked charter function.
    Return(Vec<crate::proof_kernel::Term>, Vec<String>),
    /// Destination, function, runtime arguments, logical arguments, deeds and deed results.
    RuntimeCall(
        Place,
        String,
        Vec<Arg>,
        Vec<crate::proof_kernel::Term>,
        Vec<LArg>,
        Vec<String>,
    ),
    /// The runtime and logical operands of a checked generic deed call.
    RuntimeCallInstance(
        Place,
        CallTarget,
        Vec<Arg>,
        Vec<crate::proof_kernel::Term>,
        Vec<LArg>,
        Vec<String>,
    ),
    /// Return ordinary data and checked logical results and deeds together.
    RuntimeReturn(Operand, Vec<crate::proof_kernel::Term>, Vec<String>),
}

impl DeedStep {
    pub fn required_proof(&self) -> Option<(&str, &DeedProof)> {
        match self {
            Self::ImportProof(site, _, predicate) => Some((site, predicate)),
            Self::Create(_, _, DeedInput::Required { required, proof }, _, _)
            | Self::Update(_, _, DeedInput::Required { required, proof }, _)
            | Self::ValidateTwo(_, _, DeedInput::Required { required, proof }, _)
            | Self::ValidateTwoProof(_, _, DeedInput::Required { required, proof }, _, _) => {
                Some((required, proof))
            }
            _ => None,
        }
    }

    pub(crate) fn exported_proof(&self) -> Option<(&str, &DeedProof)> {
        match self {
            Self::ValidateProof(_, name, predicate)
            | Self::ValidateTwoProof(_, _, _, name, predicate)
            | Self::ExportProof(name, _, predicate) => Some((name, predicate)),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeedIndex {
    pub value: crate::proof_kernel::Term,
    pub equality: Option<crate::proof_kernel::Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
pub struct DeedEquality {
    pub asset: Option<crate::proof_kernel::Term>,
    pub stake: Option<crate::proof_kernel::Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DeedRecordStep {
    Declare(String, Vec<(String, DeedType)>),
    /// Declare an erased record whose live contents must be consumed.
    DeclareLinear(String, Vec<(String, DeedType)>),
    End(String),
    Put(String, String, String),
    Take(String, String, String),
    Pack(String, Vec<(String, DeedEquality)>),
    /// Check a record against its declared erased fields and retain its type.
    PackAs(
        String,
        Ty,
        Vec<crate::proof_kernel::Term>,
        Vec<(String, DeedEquality)>,
    ),
    Unpack(String),
    Move(String, String),
    /// Share a packed field without moving its deed out of the record.
    Borrow(String, String, String),
    /// Exclusively borrow a packed field without changing its deed type.
    BorrowMut(String, String, String),
    /// Borrow a field of a packed record at an exact nominal permission type.
    BorrowAs(String, Ty, String, String, Mode),
    /// End a borrowed field binding before leaving its lexical scope.
    Release(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeedType {
    pub carrier: Ty,
    pub asset: crate::proof_kernel::Term,
    pub stake: crate::proof_kernel::Term,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PermissionRecordLayout {
    pub indices: Vec<crate::proof_kernel::Term>,
    pub values: Vec<(String, crate::proof_kernel::Term)>,
    pub fields: Vec<(String, DeedType)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeedParam {
    pub name: String,
    pub mode: Mode,
    pub ty: DeedType,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeedContract {
    pub domains: Vec<crate::proof_kernel::Term>,
    /// Prefix of the telescope bound by a generic call's checked indices.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub index_inputs: Vec<String>,
    pub needs: Vec<DeedParam>,
    /// Whole shared permissions follow the primitive inputs in the call operands.
    /// Their logical fields extend the input telescope in declaration order.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub shared_records: Vec<(String, Ty)>,
    /// Packed nominal records transferred to the callee after any shared inputs.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub owned_records: Vec<(String, Ty)>,
    /// Packed permissions borrowed exclusively after any owned inputs.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mutable_records: Vec<(String, Ty)>,
    /// Explicit inputs whose types can refer to logical record fields.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub post_record_domains: Vec<crate::proof_kernel::Term>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub results: Vec<crate::proof_kernel::Term>,
    pub gives: Vec<DeedType>,
    /// Packed permissions transferred to the caller after primitive results.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub record_gives: Vec<Ty>,
    /// Names of logical result binders used by the returned records.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub record_result_indices: Vec<(String, usize)>,
}

impl DeedContract {
    pub(crate) fn logical_arity(&self) -> usize {
        self.domains.len() + self.post_record_domains.len()
    }

    pub(crate) fn has_record_inputs(&self) -> bool {
        !self.shared_records.is_empty()
            || !self.owned_records.is_empty()
            || !self.mutable_records.is_empty()
    }

    pub(crate) fn has_record_ports(&self) -> bool {
        self.has_record_inputs() || !self.record_gives.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Stmt {
    Skip,
    Block(Vec<Stmt>),
    Var(String, Ty),
    Assign(Place, RVal),
    Step(String, Vec<LArg>, Vec<String>),
    StepInstance(CallTarget, Vec<LArg>, Vec<String>),
    DeedStep(Box<DeedStep>),
    /// A terminal Boolean case split in a typed erased charter body.
    LogicalIf(crate::proof_kernel::Term, Box<Stmt>, Box<Stmt>),
    Take(String, Place),
    Put(Place, String),
    Unpack(String),
    Destruct(String),
    Pack(String),
    Ite(Operand, Box<Stmt>, Box<Stmt>),
    CaseE(Operand, Vec<Arm>),
    /// Inspect a borrowed enum discriminator without taking its payload.
    CasePlace(CaseAccess, Place, Vec<Arm>),
    Loop(String, Box<Stmt>),
    Brk(String),
    Cont(String),
    Ret(Operand, Vec<String>),
    ReturnPlace(Place, Vec<String>),
    /// The body certificate proves False at this program point.
    EliminateFalse,
    Abort,
    End(String),
    Drop(Place),
    Prove(Term),
    Assert(Operand),
    /// reference, lent local, deed, exclusive
    Lend(String, String, String, bool),
    Unlend(String, String),
    Store(String, Operand, String),
    Let(String, Term),
    Hold(String, Mode, Place),
    HoldCall(String, String, Vec<Arg>, Vec<LArg>, Vec<String>),
    HoldCallInstance(String, CallTarget, Vec<Arg>, Vec<LArg>, Vec<String>),
    Release(String),
    Enter(String, String, String, Vec<String>),
    /// Value, checked enter and exit instances, held place, and result names.
    EnterInstance(String, CallTarget, CallTarget, String, Vec<String>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModelOrigin {
    pub name: String,
    #[serde(default)]
    pub arguments: Vec<crate::proof_kernel::Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructDecl {
    pub name: String,
    /// A layout used by a validated runtime binding. Its fields are not
    /// available to ordinary Core construction or field operations.
    #[serde(default, skip_serializing_if = "StructRepresentation::is_ordinary")]
    pub representation: StructRepresentation,
    /// Checked logical identity retained across physical layout renaming.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub model_origin: Option<ModelOrigin>,
    #[serde(default, skip_serializing_if = "Linkage::is_internal")]
    pub linkage: Linkage,
    pub fields: Vec<(String, Ty)>,
    pub copy: bool,
    pub plain: bool,
    #[serde(default)]
    pub linear: bool,
    #[serde(default)]
    pub invariants: Vec<Term>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum StructRepresentation {
    #[default]
    Ordinary,
    SharedReference,
    MutableReference,
}

impl StructRepresentation {
    fn is_ordinary(&self) -> bool {
        *self == Self::Ordinary
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnumDecl {
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub model_origin: Option<ModelOrigin>,
    #[serde(default, skip_serializing_if = "Linkage::is_internal")]
    pub linkage: Linkage,
    pub variants: Vec<(String, Vec<Ty>)>,
    pub copy: bool,
    pub plain: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Param {
    pub name: String,
    pub mode: Mode,
    pub ty: Ty,
}

/// Source visibility is resolved before core: private/module/package externs
/// become C; only unrestricted pub extern becomes Export.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Linkage {
    #[default]
    Internal,
    C,
    Export(String),
}
impl Linkage {
    pub fn is_internal(&self) -> bool {
        matches!(self, Self::Internal)
    }
}

/// Private arguments for a body certificate, independent of its public predicate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofArguments {
    pub models: Vec<Ty>,
    pub evidence: Vec<TraitApplication>,
}

/// A typed predicate and certificate for a runtime function body.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedPostcondition {
    /// Runtime types whose models instantiate the closed predicate/certificate.
    /// Retained and substituted with declaration identity through specialization.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub models: Vec<Ty>,
    /// Full trait applications supplying checked logical witnesses. Model type
    /// equality never substitutes for declaration/application identity.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub evidence: Vec<TraitApplication>,
    /// Optional closed requirement over entry parameter models.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requirement: Option<crate::proof_kernel::Term>,
    /// Concrete integer parameter positions used for entry facts in this
    /// body certificate. Specialization preserves the selected positions.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub entry_range_parameters: Vec<u32>,
    /// Entry parameter positions with nonempty paths of physical record fields.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub entry_range_fields: Vec<(u32, Vec<u32>)>,
    /// Parameter entry models, mutable parameter finals, then the result model.
    /// An exclusive accessor also binds the final model of its yielded place.
    pub condition: crate::proof_kernel::Term,
    /// Proof of the obligation derived independently from the actual body.
    pub proof: crate::proof_kernel::Term,
    /// None reuses the predicate arguments. Every instantiated proof is still
    /// checked against the obligation derived from the actual runtime body.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof_arguments: Option<ProofArguments>,
}

/// A function. `body: None` is a trusted primitive, never a typed certificate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FnDecl {
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trusted: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub intrinsic: Option<Intrinsic>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub permission_step: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub deed_contract: Option<DeedContract>,
    #[serde(default, skip_serializing_if = "Linkage::is_internal")]
    pub linkage: Linkage,
    pub params: Vec<Param>,
    pub lparams: Vec<String>,
    pub needs: Vec<Param>,
    pub needs_p: Vec<Term>,
    pub ret: Ty,
    pub gives: Vec<(String, Ty)>,
    pub gives_p: Vec<Term>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub typed_postcondition: Option<TypedPostcondition>,
    pub body: Option<Stmt>,
    #[serde(default)]
    pub lresults: Vec<String>,
    #[serde(default)]
    pub ret_mode: Mode,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Intrinsic {
    ReadSharedRef,
    BorrowSharedRef,
    BeginSharedLifetime,
    EndSharedLifetime,
    BorrowMutableRef,
    BeginMutableLifetime,
    EndMutableLifetime,
    FreezeMutableRef,
}

impl Intrinsic {
    pub fn lifetime_accessor(self) -> Option<Mode> {
        match self {
            Self::BorrowSharedRef => Some(Mode::Shr),
            Self::BorrowMutableRef => Some(Mode::Mut),
            _ => None,
        }
    }

    pub fn lifetime_entry(self) -> bool {
        matches!(self, Self::BeginSharedLifetime | Self::BeginMutableLifetime)
    }

    pub fn lifetime_exit(self) -> bool {
        matches!(self, Self::EndSharedLifetime | Self::EndMutableLifetime)
    }
}

impl FnDecl {
    pub fn requires_caller_proof(&self) -> bool {
        !self.needs_p.is_empty()
            || self
                .typed_postcondition
                .as_ref()
                .is_some_and(|p| p.requirement.is_some())
    }

    pub(crate) fn check_trust(&self) -> Result<(), String> {
        if let Some(reason) = &self.trusted {
            if reason.trim().is_empty() || self.body.is_some() || self.typed_postcondition.is_some()
            {
                return Err(format!(
                    "{}: a trusted declaration needs a reason and no checked body",
                    self.name
                ));
            }
        } else if self.body.is_none() && self.linkage == Linkage::Internal {
            return Err(format!(
                "{}: a function with no body must be marked trusted",
                self.name
            ));
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StaticDecl {
    pub name: String,
    pub ty: Ty,
    pub init: Term,
    #[serde(default, rename = "mut")]
    pub is_mut: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeParameter {
    pub name: String,
    #[serde(default)]
    pub copy: bool,
    #[serde(default = "default_discard")]
    pub discard: bool,
}
fn default_discard() -> bool {
    true
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TraitApplication {
    pub name: String,
    pub receiver: Ty,
    #[serde(default)]
    pub types: Vec<Ty>,
    #[serde(default)]
    pub indices: Vec<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CallTarget {
    Function(String, Vec<Ty>, Vec<Term>),
    Member(Box<TraitApplication>, String, Vec<Ty>, Vec<Term>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenericFnDecl {
    #[serde(default)]
    pub parameters: Vec<TypeParameter>,
    #[serde(default)]
    pub bounds: Vec<TraitApplication>,
    #[serde(default)]
    pub equalities: Vec<(Ty, Ty)>,
    pub definition: FnDecl,
    #[serde(default)]
    pub logical: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenericStructDecl {
    /// In source class queries the fields can be the payloads of an
    /// untagged union. Implicit discard then requires every payload plain.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub union: bool,
    pub parameters: Vec<TypeParameter>,
    #[serde(default)]
    pub indices: Vec<String>,
    #[serde(default)]
    pub bounds: Vec<TraitApplication>,
    pub definition: StructDecl,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenericEnumDecl {
    pub parameters: Vec<TypeParameter>,
    #[serde(default)]
    pub indices: Vec<String>,
    #[serde(default)]
    pub bounds: Vec<TraitApplication>,
    #[serde(default)]
    pub linear: bool,
    pub definition: EnumDecl,
}

/// A nominal erased record used in evidence and associated type queries.
/// Its fields are represented by the deed ledger.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenericPermissionDecl {
    pub name: String,
    #[serde(default)]
    pub parameters: Vec<TypeParameter>,
    #[serde(default)]
    pub indices: Vec<String>,
    #[serde(default)]
    pub discard: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bounds: Vec<TraitApplication>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub layout: Option<PermissionRecordLayout>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AssociatedDecl {
    pub name: String,
    #[serde(default)]
    pub indices: Vec<String>,
    #[serde(default)]
    pub copy: bool,
    #[serde(default = "default_discard")]
    pub discard: bool,
    #[serde(default)]
    pub bounds: Vec<TraitApplication>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraitDecl {
    pub name: String,
    /// Declares the checked witness family used by primitive permission steps.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub charter: bool,
    /// Opaque logical family for the assets issued by this Charter interface.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub charter_asset: Option<String>,
    /// Checked logical interface; erased before runtime dictionary construction.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub logical_interface: Option<crate::proof_kernel::Term>,
    /// Model telescope: Self or names of this trait's ordinary parameters.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub logical_models: Vec<String>,
    /// Pass the structural snapshot type of Self after the model telescope.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub logical_self_snapshot: bool,
    #[serde(default)]
    pub parameters: Vec<TypeParameter>,
    #[serde(default)]
    pub indices: Vec<String>,
    #[serde(default)]
    pub bounds: Vec<TraitApplication>,
    #[serde(default)]
    pub associated: Vec<AssociatedDecl>,
    #[serde(default)]
    pub members: Vec<GenericFnDecl>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AssociatedDefinition {
    pub name: String,
    #[serde(default)]
    pub indices: Vec<String>,
    pub value: Ty,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImplDecl {
    pub name: String,
    /// Ordinary kernel-checked value implementing the logical interface.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub logical_witness: Option<crate::proof_kernel::Term>,
    #[serde(default)]
    pub parameters: Vec<TypeParameter>,
    #[serde(default)]
    pub indices: Vec<String>,
    pub application: TraitApplication,
    #[serde(default)]
    pub bounds: Vec<TraitApplication>,
    #[serde(default)]
    pub equalities: Vec<(Ty, Ty)>,
    #[serde(default)]
    pub associated: Vec<AssociatedDefinition>,
    #[serde(default)]
    pub members: Vec<GenericFnDecl>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenericDeclarations {
    #[serde(default)]
    pub functions: Vec<GenericFnDecl>,
    #[serde(default)]
    pub structs: Vec<GenericStructDecl>,
    #[serde(default)]
    pub enums: Vec<GenericEnumDecl>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub permissions: Vec<GenericPermissionDecl>,
    #[serde(default)]
    pub traits: Vec<TraitDecl>,
    #[serde(default)]
    pub impls: Vec<ImplDecl>,
}
impl GenericDeclarations {
    pub fn is_empty(&self) -> bool {
        self.functions.is_empty()
            && self.structs.is_empty()
            && self.enums.is_empty()
            && self.permissions.is_empty()
            && self.traits.is_empty()
            && self.impls.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Program {
    /// Typed pure logical definitions, admitted before runtime core checking.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub logical_definitions: Vec<crate::proof_kernel::Definition>,
    #[serde(default, skip_serializing_if = "GenericDeclarations::is_empty")]
    pub generics: GenericDeclarations,
    /// Assumptions of source checking; omitted only by target-independent core fixtures.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<proverb_target::Target>,
    /// Published aliases with already-resolved target types.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_exports: Vec<(String, Ty)>,
    pub structs: Vec<StructDecl>,
    pub enums: Vec<EnumDecl>,
    /// permission type names, with whether each is linear
    pub perms: Vec<(String, bool)>,
    pub fns: Vec<FnDecl>,
    #[serde(default)]
    pub scopes: Vec<(String, String)>,
    #[serde(default)]
    pub statics: Vec<StaticDecl>,
}

impl Program {
    pub fn static_(&self, name: &str) -> Option<&StaticDecl> {
        self.statics.iter().find(|s| s.name == name)
    }
    pub fn is_enter(&self, name: &str) -> bool {
        self.scopes.iter().any(|(e, _)| e == name)
    }
    pub fn is_exit(&self, name: &str) -> bool {
        self.scopes.iter().any(|(_, e)| e == name)
    }
    pub fn fn_(&self, name: &str) -> Option<&FnDecl> {
        self.fns.iter().find(|f| f.name == name)
    }
    pub fn struct_(&self, name: &str) -> Option<&StructDecl> {
        self.structs.iter().find(|d| d.name == name)
    }
    pub fn enum_(&self, name: &str) -> Option<&EnumDecl> {
        self.enums.iter().find(|d| d.name == name)
    }
}

mod decimal_nat {
    use num_bigint::BigUint;
    use serde::{Deserialize, Deserializer, Serializer, de::Error};
    pub fn serialize<S: Serializer>(n: &BigUint, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&n.to_str_radix(10))
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<BigUint, D::Error> {
        let s = String::deserialize(d)?;
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return Err(D::Error::custom("a logical natural must be decimal digits"));
        }
        s.parse().map_err(D::Error::custom)
    }
}

impl Stmt {
    /// The accessor call that creates a hold, including its logical arguments.
    pub fn held_call(&self) -> Option<(&str, RVal)> {
        match self {
            Self::HoldCall(alias, f, args, needs, gives) => Some((
                alias,
                RVal::Call(f.clone(), args.clone(), needs.clone(), gives.clone()),
            )),
            Self::HoldCallInstance(alias, f, args, needs, gives) => Some((
                alias,
                RVal::Instance(f.clone(), args.clone(), needs.clone(), gives.clone()),
            )),
            _ => None,
        }
    }
}
