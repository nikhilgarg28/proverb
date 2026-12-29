import Reference.Validity.ConstForm
import Reference.Validity.Traversal

/-! The input is a resolved generic declaration. Class resolution supplies
evidence for Literal and Structural separately. Type traversal supplies
the paths to proof components and the generic names in the parameter type.
An empty occurrence list means absence, including in nested components. -/
namespace Reference.Validity.ConstParameter

open ConstForm

-- spec: types.param.const
inductive Owner where
  | function | method | structureType | enumeration | unionType
  | trait | implementation | logicFunction | alias
  deriving DecidableEq

-- spec: types.param.const
inductive Evidence where
  | literal | structural
  deriving DecidableEq

-- spec: types.param.const
structure Profile where
  ty : Ty
  evidence : List Evidence
  proofs : List (List Nat) := []
  generics : List Nat := []

-- spec: types.param.const
def EligibleType (p : Profile) : Prop :=
  .literal ∈ p.evidence ∧ .structural ∈ p.evidence ∧
  (∀ path, path ∉ p.proofs) ∧ (∀ id, id ∉ p.generics)

-- spec: types.param.const
inductive Fault where
  | notLiteral | notStructural | containsProof | dependent
  deriving DecidableEq

-- spec: types.param.const
def Problem (p : Profile) : Fault → Prop
  | .notLiteral => .literal ∉ p.evidence
  | .notStructural => .literal ∈ p.evidence ∧ .structural ∉ p.evidence
  | .containsProof => .literal ∈ p.evidence ∧ .structural ∈ p.evidence ∧ p.proofs ≠ []
  | .dependent => .literal ∈ p.evidence ∧ .structural ∈ p.evidence ∧
      p.proofs = [] ∧ p.generics ≠ []

/-- Every generic declaration has the same const parameter gate. The
reported reason follows one fixed order when several tests would fail. -/
-- spec: types.param.const
def admit (_owner : Owner) (p : Profile) : Except Fault Ty :=
  if .literal ∉ p.evidence then .error .notLiteral
  else if .structural ∉ p.evidence then .error .notStructural
  else if !p.proofs.isEmpty then .error .containsProof
  else if !p.generics.isEmpty then .error .dependent
  else .ok p.ty

-- spec: types.param.const
theorem admitted (owner : Owner) (p : Profile) (t : Ty) :
    admit owner p = .ok t ↔ EligibleType p ∧ t = p.ty := by
  simp [EligibleType, admit, ← List.eq_nil_iff_forall_not_mem]
  grind

-- spec: types.param.const
theorem errors (owner : Owner) (p : Profile) (e : Fault) :
    admit owner p = .error e ↔ Problem p e := by
  cases e <;> simp [admit, Problem] <;> grind

-- spec: types.param.const
def stage (owner : Owner) : Stage Profile Ty Fault :=
  ⟨fun p t => EligibleType p ∧ t = p.ty, Problem, admit owner, admitted owner, errors owner⟩

-- spec: types.param.const
theorem group (owner : Owner) (ps : List Profile) (ts : List Ty) :
    ps.mapM (admit owner) = .ok ts ↔ Each (fun p t => EligibleType p ∧ t = p.ty) ps ts :=
  traverse _ _ ps (fun p _ => admitted owner p) ts

-- spec: types.param.const const.proof
theorem proof_rejected (owner : Owner) (p : Profile) (occurs : path ∈ p.proofs) (t : Ty) :
    admit owner p ≠ .ok t := by
  intro ok
  exact (admitted .. |>.mp ok).1.2.2.1 path occurs

-- spec: types.param.const
theorem generic_rejected (owner : Owner) (p : Profile) {i : Nat} (occurs : i ∈ p.generics) (t : Ty) :
    admit owner p ≠ .ok t := by
  intro ok
  exact (admitted .. |>.mp ok).1.2.2.2 i occurs

/-- A single use of an admitted declaration at a supplied generic argument.
The type demanded by the second stage comes only from the declaration. -/
-- spec: types.param.const types.arg.const
def argument (owner : Owner) (braced sig : Bool) (scope : List Nat) (actual : Ty) (e : Expr) :
    Stage Profile Expr (Sum Fault Unit) :=
  (stage owner).thenDo (Stage.ofDecision
    (fun t => check ⟨.generic t braced,sig,scope,actual,e⟩)
    (fun t => Valid ⟨.generic t braced,sig,scope,actual,e⟩)
    (fun _ => formation _))

-- spec: types.param.const types.arg.const
theorem application (owner : Owner) (p : Profile) (braced sig : Bool)
    (scope : List Nat) (actual : Ty) (e out : Expr) :
    (argument owner braced sig scope actual e).check p = .ok out ↔
      EligibleType p ∧ actual = p.ty ∧ Spelling (.generic p.ty braced) out ∧
      Eligible scope out ∧ (sig = true → ¬ Contains .configuration out) ∧ out = e := by
  rw [Stage.accepts]
  change (∃ t, (EligibleType p ∧ t = p.ty) ∧ Valid _ out) ↔ _
  constructor
  · rintro ⟨_,⟨ok,rfl⟩,valid⟩
    exact ⟨ok,valid⟩
  · rintro ⟨ok,valid⟩
    exact ⟨_,⟨ok,rfl⟩,valid⟩

/-- Examples use local identities for bool, char, i8, u32, Static<str>
and f32. The class judgments are inputs to this parameter decision. -/
-- spec: types.param.const types.param.const.value
def supported (t : Ty) : Profile := ⟨t,[.literal,.structural],[],[]⟩

-- spec: types.param.const types.param.const.value
theorem examples :
    [supported (.other 0), supported (.other 1), supported (.other 2)].mapM
      (admit .structureType) = .ok [.other 0,.other 1,.other 2] ∧
    admit .function (supported (.other 3)) = .ok (.other 3) ∧
    admit .structureType (supported (.other 4)) = .ok (.other 4) ∧
    admit .structureType ⟨.other 5,[.literal],[],[]⟩ = .error .notStructural := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- spec: types.param.const types.param.const.value
theorem places (owner : Owner) :
    admit owner (supported .usize) = .ok .usize ∧
    admit .trait (supported (.other 3)) = .ok (.other 3) ∧
    admit .alias (supported .usize) = .ok .usize := ⟨rfl,rfl,rfl⟩

-- spec: types.param.const const.proof
theorem nonzero :
    admit .structureType ⟨.other 6,[.literal,.structural],[[1]],[]⟩ = .error .containsProof :=
  rfl

end Reference.Validity.ConstParameter
