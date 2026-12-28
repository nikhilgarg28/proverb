import Reference.Validity.ContractRequest

/-! Validate a frame before executing or erasing it. Explicit borrows of
caller places participate in the ordinary access checks. Fresh slots are
disjoint by construction. The permission judgment sees the reservations
from the zero-part entries along with all other arguments. -/
namespace Reference.Validity.ContractFrame
open ContractRequest UnitOperand PermissionPlan

-- spec: fn.contract.unit fn.contract.modes
def held : ContractRequest.Task → Option Use
  | .ready (.borrow _ k (.caller p)) => some ⟨p,mode k⟩
  | _ => none

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
def fact : ContractRequest.Task → Option (Nat × Option Nat)
  | .proof goal term => some (goal,term)
  | _ => none

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
def demand : ContractRequest.Task → Option (Need × Option Argument)
  | .permission q a => some (q,a)
  | _ => none

-- spec: fn.contract.unit fn.contract.modes
structure Rights where
  available : Use → Bool
  compatible : Use → Use → Bool

-- spec: fn.contract.unit fn.contract.modes
def Permitted (r : Rights) (xs : List Use) :=
  (∀ x ∈ xs, r.available x = true) ∧ xs.Pairwise (fun a b => r.compatible b a = true)

-- spec: fn.contract.unit fn.contract.modes
def free (r : Rights) : List Use → Bool
  | [] => true
  | u :: us => r.available u && us.all (fun v => r.compatible v u) && free r us

-- spec: fn.contract.unit fn.contract.modes
theorem permitted (r : Rights) (xs : List Use) : free r xs = true ↔ Permitted r xs := by
  induction xs with
  | nil => simp [free,Permitted]
  | cons u us ih =>
    rw [free,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true,ih]
    simp only [Permitted,List.pairwise_cons,List.forall_mem_cons]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
abbrev Tasks := List ContractRequest.Task

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
abbrev Demands := List Use × List (Need × Option Argument)

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
structure Context (P V : Type) where
  rights : Rights
  proofs : Stage (List (Nat × Option Nat)) P Unit
  permissions : Stage Demands V Unit

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
structure Frame (P V : Type) where
  entries : Tasks
  evidence : P
  uses : V

variable {P V : Type} (c : Context P V)

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
def check (xs : Tasks) : Except Unit (Frame P V) :=
  if free c.rights (xs.filterMap held) then do
    let h ← c.proofs.check (xs.filterMap fact)
    let us ← c.permissions.check (xs.filterMap held,xs.filterMap demand)
    return ⟨xs,h,us⟩
  else .error ()

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
def Ready (xs : Tasks) (o : Frame P V) :=
  o.entries = xs ∧ Permitted c.rights (xs.filterMap held) ∧
    c.proofs.valid (xs.filterMap fact) o.evidence ∧
    c.permissions.valid (xs.filterMap held,xs.filterMap demand) o.uses

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
theorem checked (xs : Tasks) (o : Frame P V) :
    check c xs = .ok o ↔ Ready c xs o := by
  unfold Ready check
  rw [← permitted,← c.proofs.accepts,← c.permissions.accepts]
  constructor
  · split
    · rename_i f
      cases h : c.proofs.check (xs.filterMap fact) with
      | error => intro e; cases e
      | ok p =>
        cases k : c.permissions.check (xs.filterMap held,xs.filterMap demand) <;>
          intro eq <;> cases eq
        exact ⟨rfl,f,rfl,rfl⟩
    · intro eq; cases eq
  · rintro ⟨eq,f,h,k⟩
    rw [ite_eq_left f,h,k,← eq]
    rfl

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
def stage : Stage Tasks (Frame P V) Unit :=
  Stage.ofDecision (check c) (Ready c) (checked c)

-- spec: fn.contract.unit fn.contract.modes
theorem no_alias (xs : Tasks) (a b : Use)
    (pair : xs.filterMap held = before ++ a :: middle ++ b :: after)
    (conflict : c.rights.compatible b a = false) :
    check c xs = .error () := by
  cases e : check c xs with
  | error err => cases err; rfl
  | ok o =>
    have safe := ((checked ..).mp e).2.1.2
    rw [pair,List.append_assoc,List.cons_append,List.pairwise_append] at safe
    have h := (List.pairwise_cons.mp safe.2.1).1 b (by simp)
    rw [conflict] at h; cases h

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
theorem proof_required (xs : Tasks) (bad : c.proofs.rejects (xs.filterMap fact) ()) :
    check c xs = .error () := by
  cases e : check c xs with
  | error err => cases err; rfl
  | ok o => exact False.elim (c.proofs.exclusive ((checked ..).mp e).2.2.1 bad)

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
theorem requests_required (xs : Tasks)
    (bad : c.permissions.rejects (xs.filterMap held,xs.filterMap demand) ()) :
    check c xs = .error () := by
  cases e : check c xs with
  | error err => cases err; rfl
  | ok o => exact False.elim (c.permissions.exclusive ((checked ..).mp e).2.2.2 bad)

end Reference.Validity.ContractFrame
