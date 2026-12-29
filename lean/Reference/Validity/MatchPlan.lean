import Reference.Validity.MatchMove

/-! Commit only on the selected arm. Retain the identities of bound
parts and plan implicit drops of the rest at arm exit. A failed guard
does not transfer a payload. -/
namespace Reference.Validity.MatchPlan
open MatchMove ArrivalShape ScopeEnd

-- spec: values.match.move
structure Out where
  source : Shape
  bound : List Nat
  atExit : List (FieldCleanup.Site Nat)

-- spec: values.match.move
def names (a : Pattern) : List Nat := ((fields a).filter Part.bound).map Part.key

-- spec: values.match.move
def ignored (a : Pattern) := (fields a).filter (fun f => !f.bound)

-- spec: values.match.move
theorem named (a : Pattern) (k : Nat) :
    k ∈ names a ↔ ∃ f ∈ fields a, f.bound = true ∧ f.key = k := by
  simp [names,and_assoc]

-- spec: values.match.move
theorem missed (a : Pattern) (f : Part) :
    f ∈ ignored a ↔ f ∈ fields a ∧ f.bound = false := by simp [ignored]

-- spec: values.match.move
def leftovers (a : Pattern) : Tree Nat :=
  .opened .supplied none (fun _ => 0) ((ignored a).map fun f => .whole f.duty f.key)

-- spec: values.match.move
def release (a : Pattern) : Except Unit (List (FieldCleanup.Site Nat)) :=
  FieldCleanup.prepare (leftovers a)

-- spec: values.match.move
theorem released (a : Pattern) (xs : List (FieldCleanup.Site Nat)) :
    release a = .ok xs ↔ FieldCleanup.Plan (leftovers a) xs :=
  FieldCleanup.prepared ..

variable (r : Reading) (o : Origin) (arms : List Pattern)

-- spec: values.match.move
def Action (a : Pattern) (out : Out) :=
  out.bound = names a ∧
    ((Moves r o arms a ∧ out.source = .moved ∧ FieldCleanup.Plan (leftovers a) out.atExit) ∨
    (¬ Moves r o arms a ∧ out.source = .whole ∧ out.atExit = []))

-- spec: values.match.move
def commit (a : Pattern) : Except Unit Out :=
  if moves r o arms a then do
    let ds ← release a
    return ⟨.moved,names a,ds⟩
  else .ok ⟨.whole,names a,[]⟩

-- spec: values.match.move
theorem committed (a : Pattern) (out : Out) : commit r o arms a = .ok out ↔ Action r o arms a out := by
  rcases out with ⟨s,ns,xs⟩
  rw [commit,Action,← moved]
  split
  · next yes =>
    simp only [yes,not_true_eq_false,false_and,or_false,true_and,bind_ok,released,pure,
      Except.pure,Except.ok.injEq,Out.mk.injEq]
    constructor
    · rintro ⟨_,h,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,h⟩
    · rintro ⟨rfl,rfl,h⟩; exact ⟨_,h,rfl,rfl,rfl⟩
  · next no => simp [no,eq_comm,and_comm,and_assoc]

-- spec: values.match.move
def stage : Stage Pattern Out Unit :=
  Stage.ofDecision (commit r o arms) (Action r o arms) (committed r o arms)

-- spec: values.match.move
def all (xs : List Pattern) := xs.mapM (commit r o xs)

-- spec: values.match.move
theorem every (xs : List Pattern) (os : List Out) :
    all r o xs = .ok os ↔ Each (Action r o xs) xs os :=
  traverse _ _ _ (fun a _ => committed r o xs a) _

-- spec: values.match.move
def allStage : Stage (List Pattern) (List Out) Unit :=
  Stage.ofDecision (all r o) (fun xs => Each (Action r o xs) xs) (every r o)

end Reference.Validity.MatchPlan
