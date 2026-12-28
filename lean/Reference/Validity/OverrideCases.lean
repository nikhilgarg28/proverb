import Reference.Validity.OverrideMember
import Reference.Validity.LawCases

/-! The two overrides-agree fixtures change kind in opposite directions.
Both required-member-breaks-cycle fixtures inherit the first body and
supply the second. Also exercise actual overriding in both modes, with
the same written body judged under different goals. -/
namespace Reference.Validity.OverrideCases
open OverrideContract OverrideMember SignatureEntry EquationPattern
open LawCases (job ordinary pair)

-- spec: gen.trait.default.override gen.trait.contract
def u32 : Expr := .leaf (.typeName 32)

-- spec: gen.trait.default.override gen.trait.contract
def natTy : Expr := .leaf (.typeName 0)

-- spec: gen.trait.default.override gen.trait.contract
def runtime : Contract :=
  ⟨⟨.runtime,[],[],[]⟩,[⟨⟨.output 0,u32⟩,[]⟩]⟩

-- spec: gen.trait.default.override gen.trait.contract
def logical : Contract :=
  ⟨⟨.logical,[],[],[]⟩,[⟨⟨.logicalResult,natTy⟩,[]⟩]⟩

-- spec: gen.trait.default.override gen.trait.contract
def reflexive : Contract :=
  let n := Expr.leaf (.localId 0)
  ⟨logical.header,[⟨⟨.parameter 0,natTy⟩,[]⟩,
    ⟨⟨.logicalResult,.app (.app (.leaf (.form 1)) n) n⟩,[]⟩]⟩

-- spec: gen.trait.default.override gen.trait.contract
def candidate (c : Contract) (body : Nat) : Option (Submission Nat) :=
  some ⟨job 3 1,c,body⟩

-- spec: gen.trait.default.override gen.trait.contract
def ordinaryBody (expected : Contract) (body : Nat) : Stage (Job Nat) Unit Unit :=
  CheckedCases.gate fun j =>
    decide (j.body = body ∧ j.header = expected.header ∧
      j.contract = SignatureView.view expected.fields ∧ j.key = job 3 1)

-- spec: gen.trait.default.override gen.trait.contract.restate
theorem change_to_logic :
    check (ordinaryBody logical 8) runtime (some (job 1 1)) (candidate logical 8) =
      .error .mismatch := rfl

-- spec: gen.trait.default.override gen.trait.contract.restate
theorem change_to_runtime :
    check (ordinaryBody runtime 7) logical none (candidate runtime 7) =
      .error .mismatch := rfl

-- spec: gen.trait.default.override gen.trait.default core.check.generic-logic
theorem required :
    check (ordinaryBody reflexive 0) reflexive (some (job 0 1)) none =
      .ok (.inherited (job 0 1)) ∧
    check (ordinaryBody reflexive 0) reflexive none (candidate reflexive 0) =
      .ok (.defined (job 3 1) ()) ∧
    LawReview.review ordinary (pair true false) = .ok true :=
  ⟨rfl,rfl,LawCases.required.1⟩

-- spec: gen.trait.default.override gen.trait.default
theorem replace :
    check (ordinaryBody runtime 8) runtime (some (job 1 1)) (candidate runtime 8) =
      .ok (.defined (job 3 1) ()) ∧
    check (ordinaryBody logical 8) logical (some (job 1 1)) (candidate logical 8) =
      .ok (.defined (job 3 1) ()) ∧
    check (ordinaryBody runtime 8) runtime none none = .error .missing :=
  ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.default.override gen.trait.contract
theorem invalid :
    check (ordinaryBody logical 8) logical (some (job 1 1)) (candidate logical 7) =
      .error (.body ()) ∧
    check (ordinaryBody logical 8) logical (some (job 1 1)) (candidate runtime 7) =
      .error .mismatch := ⟨rfl,rfl⟩

-- spec: gen.trait.default.override gen.trait.contract
def withField (pos : SignatureCall.Position) (ty : Expr) : Contract :=
  {runtime with fields := runtime.fields ++ [⟨⟨pos,ty⟩,[]⟩]}

-- spec: gen.trait.default.override gen.trait.contract
theorem exact_fields :
    agree runtime {runtime with header.modes := [u32]} = .error () ∧
    agree runtime {runtime with header.bounds := [natTy]} = .error () ∧
    agree runtime {runtime with header.binders := [natTy]} = .error () ∧
    agree runtime {runtime with fields := [⟨⟨.output 0,natTy⟩,[]⟩]} = .error () ∧
    agree (withField (.need 0) natTy) runtime = .error () ∧
    agree runtime (withField .gives (.leaf (.form 7))) = .error () ∧
    agree (withField (.proofParameter 0) u32) (withField (.parameter 0) u32) = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.OverrideCases
