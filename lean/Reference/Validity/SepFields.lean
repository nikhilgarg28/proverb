import Reference.Validity.SepHoles

/-! Deleting a comparison of distinct fields changes neither
the plan nor either stage's result, including failures elsewhere.
This is about access conflicts. Dependent repacking, mutability
and restrictions on writes in guards remain independent checks. -/
namespace Reference.Validity.SepFields
open SepPath SepPair SepPlan
open PermissionPlan (Mode)

-- spec: core.check.apart values.exclusive.fields
def project (p : Place) (i : Nat) (rest : Path) (m : Mode) : Use :=
  ⟨⟨p.root,p.path ++ .field i :: rest⟩,m⟩

-- spec: core.check.apart values.exclusive.fields
theorem skip (left right : List Pair) (a : Requires p none) :
    run (left ++ p :: right) = run (left ++ right) := by
  induction left with
  | nil =>
    simp only [List.nil_append,run,(resolved ..).mpr a]
    cases run right <;> rfl
  | cons q qs ih => simp only [List.cons_append,run,ih]

variable (p : Place) (xs ys : Path) (a b : Mode) (left right : List Pair)

-- spec: core.check.apart values.exclusive.fields
theorem inert (diff : i ≠ j) :
    run (left ++ (project p i xs a,project p j ys b) :: right) = run (left ++ right) :=
  skip _ _ ((Stage.accepts ..).mp (fields p.root p.path xs ys a b diff))

-- spec: core.check.apart values.exclusive.fields
theorem source (s : SepHoles.Solver) (diff : i ≠ j) :
    (SepHoles.stage s).check (left ++ (project p i xs a,project p j ys b) :: right) =
      (SepHoles.stage s).check (left ++ right) := by
  simp only [SepHoles.stage,Stage.thenDo,SepPlan.stage,Stage.ofDecision,inert p xs ys a b left right diff]

-- spec: core.check.apart values.exclusive.fields
theorem core (k : SepProof.Kernel) (ts : List Nat) (diff : i ≠ j) :
    (SepProof.stage k ts).check (left ++ (project p i xs a,project p j ys b) :: right) =
      (SepProof.stage k ts).check (left ++ right) := by
  simp only [SepProof.stage,Stage.thenDo,SepPlan.stage,Stage.ofDecision,inert p xs ys a b left right diff]

-- spec: core.check.apart values.exclusive.fields
theorem never_touch (v : SepFootprint.Valuation) (diff : i ≠ j) :
    ¬ SepFootprint.Share v (project p i xs a).place (project p j ys b).place :=
  SepFootprint.safe v (.inr ⟨rfl,(classified ..).mp (SepTyped.siblings _ _ _ diff)⟩) trivial

end Reference.Validity.SepFields
