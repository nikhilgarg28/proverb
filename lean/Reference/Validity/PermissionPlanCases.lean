import Reference.Validity.PermissionPlan

/-! Calls after entry types and place permissions have been determined.
These examples use disjoint whole places and allow sharing by readers. -/
namespace Reference.Validity.PermissionPlanCases
open PermissionType PermissionPlan

-- spec: perm.find fn.contract.find fn.contract.find.choice
def item (p : Nat) (named := true) (key := 0) : PermissionChoice.Candidate :=
  ⟨p,named,.atom (.permission key)⟩

-- spec: perm.find fn.contract.find fn.contract.find.choice
def ctx (xs : List PermissionChoice.Candidate)
    (free : Mode → PermissionChoice.Candidate → Bool := fun _ _ => true) : Context :=
  ⟨fun k => .atom (.permission k),xs,free,fun a b =>
    decide (a.place ≠ b.place) || (decide (a.mode = .read) && decide (b.mode = .read))⟩

-- spec: perm.find fn.contract.find fn.contract.find.choice perm.lookup.normalize
def need (m : Mode) (k := 0) : Entry := .omitted ⟨m,.atom (.associated k)⟩

-- spec: fn.contract.find fn.contract.find.choice
def pair := ctx [item 2, item 1]

-- spec: fn.contract.find fn.contract.find.choice
def limited := ctx [item 2, item 1] (fun m x => decide (m = .read) || decide (x.place = 2))

local macro "check_plan" : tactic =>
  `(tactic| (simp only [PermissionPlan.stage,Stage.ofDecision,fill,pick,need,pair,limited,ctx,item,
    PermissionChoice.pipeline,before,PermissionChoice.stage,PermissionChoice.search,
    PermissionChoice.choose,PermissionChoice.unnamedTest,PermissionChoice.test,scope,
    List.find?_cons, PermissionNotation.code] <;> rfl))

-- spec: fn.contract.find fn.contract.find.choice
theorem latest :
    (PermissionPlan.stage pair []).check [need .take] = .ok [⟨2,.take⟩] := by check_plan

-- spec: fn.contract.find fn.contract.find.choice
theorem unnamed :
    (PermissionPlan.stage (ctx [item 2,item 1 false,item 3 false]) []).check [need .take] =
      .ok [⟨1,.take⟩] := by check_plan

-- spec: fn.contract.find fn.contract.find.choice
theorem priority :
    (PermissionPlan.stage pair []).check [need .take] = .ok [⟨2,.take⟩] ∧
    (PermissionPlan.stage (ctx [item 2,item 1 false]) []).check [need .take] = .ok [⟨1,.take⟩] ∧
    (PermissionPlan.stage pair [⟨2,.read⟩]).check [need .take] = .ok [⟨1,.take⟩] := by
  exact ⟨latest,by check_plan,by check_plan⟩

-- spec: fn.contract.find fn.contract.find.choice
theorem held :
    (PermissionPlan.stage pair [⟨2,.write⟩]).check [need .write] = .ok [⟨1,.write⟩] := by
  check_plan

-- spec: fn.contract.find fn.contract.find.choice
theorem reserved :
    (PermissionPlan.stage limited []).check [need .read,.passed ⟨2,.write⟩] =
      .ok [⟨1,.read⟩,⟨2,.write⟩] := by check_plan

-- spec: fn.contract.find fn.contract.find.choice
theorem shared :
    (PermissionPlan.stage pair []).check [need .read,.passed ⟨2,.read⟩] =
      .ok [⟨2,.read⟩,⟨2,.read⟩] := by check_plan

-- spec: fn.contract.find fn.contract.find.choice
theorem competing :
    (PermissionPlan.stage limited []).check [need .read,need .write] = .error () ∧
    (PermissionPlan.stage limited []).check [need .read,need .take] = .error () ∧
    (PermissionPlan.stage limited []).check [.passed ⟨1,.read⟩,need .take] =
      .ok [⟨1,.read⟩,⟨2,.take⟩] := by
  exact ⟨by check_plan,by check_plan,by check_plan⟩

-- spec: fn.contract.find fn.contract.find.choice
theorem spent :
    (PermissionPlan.stage pair []).check [need .take] = .ok [⟨2,.take⟩] ∧
    (∀ m, (scope pair [⟨2,.take⟩] m).eligible (item 2) = false) ∧
    (PermissionPlan.stage pair []).check [need .take,need .take] = .ok [⟨2,.take⟩,⟨1,.take⟩] := by
  exact ⟨latest,by intro m; cases m <;> rfl,by check_plan⟩

-- spec: perm.find fn.contract.find fn.contract.find.choice perm.lookup.normalize
theorem different :
    (PermissionPlan.stage (ctx [item 2 false 3,item 1]) []).check [need .read] =
      .ok [⟨1,.read⟩] ∧
    (PermissionPlan.stage pair []).check [need .read 3] = .error () := by
  exact ⟨by check_plan,by check_plan⟩

/- Three examples tagged for lookup concern ordinary name resolution.
Only their interface with lookup is used here. -/
variable {I E : Type} (pre : Stage I (List Entry) E) (i : I) (c : Context) (rs : List Use)

-- spec: fn.contract.find fn.contract.find.choice
theorem no_requests (h : pre.check i = .ok []) :
    (pre.thenDo (PermissionPlan.stage c rs)).check i = .ok [] := by
  simp only [Stage.thenDo,h]; rfl

-- spec: fn.contract.find fn.contract.find.choice
theorem earlier (h : pre.check i = .error e) :
    (pre.thenDo (PermissionPlan.stage c rs)).check i = .error (.inl e) := by
  simp only [Stage.thenDo,h]

end Reference.Validity.PermissionPlanCases
