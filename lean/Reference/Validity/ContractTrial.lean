import Reference.Validity.ContractLifetime
import Reference.Validity.ContractPlan
import Reference.Validity.ContractOutputs
import Reference.Validity.PermissionPlanCases

/-! Small contexts for the examples. Goal 0 is known. An explicitly
supplied proof is represented by its stated proposition. Caller places
are whole and distinct except at equal identifiers. The scalar example
has two live permissions of the same type, both available for reading,
and only the most recent available for writing. -/
namespace Reference.Validity.ContractTrial
open ContractColumns ContractList ContractFrame ContractRequest ContractCall
open PermissionType PermissionPlan UnitOperand

-- spec: fn.contract.explicit.named fn.contract.unit fn.contract.discharge
def goals : Stage (List (Nat × Option Nat)) Unit Unit :=
  Stage.ofDecision
    (fun xs => if xs.all (fun x => decide (x.2.getD 0 = x.1))
      then .ok () else .error ())
    (fun xs _ => ∀ x ∈ xs, x.2.getD 0 = x.1)
    (by
      intro xs o; cases o
      simp only [List.all_eq_true,decide_eq_true_eq]
      split
      · rename_i yes; exact iff_of_true rfl yes
      · rename_i no; exact iff_of_false (by intro e; cases e) no)

-- spec: fn.contract.explicit.named fn.contract.unit
def rights : Rights :=
  ⟨fun _ => true,PermissionPlanCases.limited.compatible⟩

-- spec: fn.contract.explicit.named fn.contract.unit
def scalar : Ty := .atom (.permission 0)

-- spec: fn.contract.explicit.named fn.contract.unit
def write : Need := ⟨scalar,.write⟩

-- spec: fn.contract.explicit.named fn.contract.unit
def edit : Argument := .place scalar .exclusive 2

-- spec: fn.contract.explicit.named fn.contract.unit
def written : ContractPlan.Written :=
  Stage.ofDecision
    (fun p => match p with
      | (⟨.atom (.permission 0),.write⟩,.place (.atom (.permission 0)) .exclusive 2) =>
        .ok ⟨2,.write⟩
      | _ => .error ())
    (fun p u => p = (write,edit) ∧ u = ⟨2,.write⟩)
    (by
      intro p u
      constructor
      · split
        · intro e; cases e; exact ⟨rfl,rfl⟩
        · intro e; cases e
      · rintro ⟨rfl,rfl⟩; rfl)

-- spec: fn.contract.explicit.named fn.contract.unit
def ordinary : ContractPlan.Input :=
  ⟨written,rights,PermissionPlanCases.limited,rfl⟩

-- spec: fn.contract.explicit.named fn.contract.unit
def ctx : ContractFrame.Context Unit (List Use) :=
  ⟨rights,goals,ContractPlan.stage ordinary⟩

-- spec: fn.contract.explicit.named fn.contract.unit
def verify (d : Signature Kind) (xs : Args Actual) :=
  (ContractCall.stage ctx .written d .direct).check xs

-- spec: fn.contract.explicit.named fn.contract.unit
theorem result (d : Signature Kind) (xs : Args Actual) (rs : List Row) (ts : Tasks)
    (shape : bind d .direct xs = .ok rs) (schedule : make 0 rs = .ok ts) :
    verify d xs = ((ContractFrame.check ctx ts).mapError
      (fun e => Sum.inr (Sum.inr e))) := by
  simp only [verify,ContractCall.stage,ContractColumns.pipeline,
    ContractCall.prepare,Stage.thenDo,ContractColumns.stage,ContractRequest.stage,
    ContractFrame.stage,Stage.ofDecision,shape,schedule,Except.mapError]
  cases ContractFrame.check ctx ts <;> rfl

-- spec: fn.contract.explicit.named fn.contract.unit
theorem bad_arguments (d : Signature Kind) (xs : Args Actual)
    (shape : bind d .direct xs = .error ()) :
    verify d xs = .error (.inl ()) := by
  simp only [verify,ContractCall.stage,ContractColumns.pipeline,
    Stage.thenDo,ContractColumns.stage,Stage.ofDecision,shape]; rfl

-- spec: fn.contract.unit
def unit : Ty := .tuple []

-- spec: fn.contract.unit
def req (m : Mode) : Kind := .permission ⟨unit,m⟩

-- spec: fn.contract.unit
def name (k : Nat) := Label.exposed (some k)

-- spec: fn.contract.unit
def temp (i : Nat) (k : Borrow) := ContractRequest.Task.ready (.borrow unit k (.localSlot i ()))

-- spec: fn.contract.unit
def actual (k : Borrow) (p : Nat) : Actual := .permission (.place unit k p)

-- spec: fn.contract.unit
def external (k : Borrow) (p : Nat) := ContractRequest.Task.ready (.borrow unit k (.caller p))

end Reference.Validity.ContractTrial
