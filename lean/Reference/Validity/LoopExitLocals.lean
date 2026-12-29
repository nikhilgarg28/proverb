import Reference.Validity.LoopExitEarlier

/-! Some cases linked to the loop rule are local assignment tests.
Freshness of a proof variable is distinct from provability of its
proposition, even for reflexivity. Local identities are resolved before
testing the versions. -/
namespace Reference.Validity.LoopExitLocals
open LoopExitKept LoopExitEarlier JoinFactExamples JoinFactFresh VersionRead VersionPath

-- spec: logic.kept.loop logic.kept
def reflexive := both 53 (name 1) (name 1)
-- spec: logic.kept.loop logic.kept
def oneClaim := both 53 (name 1) (.rigid 1)

-- spec: logic.kept.loop logic.kept
def useProof (p : Fact) (before after : List Place) :=
  fits p ⟨zero,before ++ after,read (run zero before) p⟩

-- spec: logic.kept logic.version
theorem current (p : Fact) (before after : List Place) :
    useProof p before after = true ↔ Stable after p := by
  have split (v : Versions) : run v (before ++ after) = run (run v before) after := by
    induction before generalizing v with
    | nil => rfl
    | cons _ _ ih => simp only [List.cons_append,run]; apply ih
  rw [useProof,fits_iff,Current,split,eq_comm,← JoinFactFresh.versions,stable]

-- spec: logic.kept.loop logic.kept
theorem replaced : useProof reflexive [place 1] [] = true := rfl

-- spec: logic.kept.loop logic.kept
theorem in_block : useProof reflexive [place 1] [] = true ∧
    useProof reflexive [] [place 1] = false := ⟨rfl,rfl⟩

-- spec: logic.kept.loop logic.kept
theorem shadow_proof :
    useProof reflexive [] [] = true ∧ useProof reflexive [place 1] [] = true :=
  ⟨rfl,rfl⟩

-- spec: logic.kept.loop logic.kept
theorem branches (i : Nat) (h : i = 1 ∨ i = 3) :
    fits reflexive ⟨fun _ => i,[place 1],read (write (place 1) (fun _ => i)) reflexive⟩ =
      true := by
  rcases h with rfl|rfl <;> rfl

-- spec: logic.kept.loop logic.kept
theorem shadow_place : useProof reflexive [] [place 2] = true := rfl

-- spec: logic.kept.loop logic.kept
theorem wrong_value :
    useProof oneClaim [] [place 1] = false ∧ ¬((2 : Nat) = 1) := ⟨rfl,by decide⟩

-- spec: logic.kept.loop logic.kept
theorem old_copy :
    useProof reflexive [place 1] [] = true ∧ useProof reflexive [] [place 1] = false :=
  ⟨rfl,rfl⟩

-- spec: logic.kept.loop logic.kept
theorem forgotten :
    useProof reflexive [] [place 1] = false ∧ ((2 : Nat) = 2) := ⟨rfl,rfl⟩

end Reference.Validity.LoopExitLocals
