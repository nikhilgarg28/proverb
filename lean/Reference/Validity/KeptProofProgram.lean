import Reference.Validity.KeptProofJoin

/-! From an initializer and a finite collection of histories to the
usable named proof at a join. Each history starts at the same declaration.
The back-edge judgment of LoopExitKept can consume a finished history
without reinterpreting the stored proposition. -/
namespace Reference.Validity.KeptProofProgram
open KeptProofInit KeptProofJoin KeptProofWalk VersionRead VersionPath JoinFactFresh

-- spec: logic.kept
structure Input where
  decl : Decl
  paths : List Arm
  tail : List Action

-- spec: logic.kept
def whole (p : Fact) (tail : List Action) : Request p := ⟨tail,p,.whole⟩

variable (v : Versions)

-- spec: logic.kept
def run (i : Input) : Except Unit (Option Fact) := do
  let p ← declare v i.decl
  join p ⟨v,v⟩ (whole p i.tail) i.paths

-- spec: logic.kept
def Valid (i : Input) (out : Option Fact) :=
  ∃ p, Admitted v i.decl p ∧
    KeptProofJoin.Valid p ⟨v,v⟩ (whole p i.tail) i.paths out

-- spec: logic.kept
theorem ran (i : Input) (out : Option Fact) : run v i = .ok out ↔ Valid v i out := by
  simp only [run,bind_ok,declared,joined,Valid]

-- spec: logic.kept
def stage := Stage.ofDecision (run v) (Valid v) (ran v)

-- spec: logic.kept
theorem order (i : Input) (xs : List Arm) (same : ∀ a, a ∈ i.paths ↔ a ∈ xs) :
    run v i = run v {i with paths := xs} := by
  simp only [run]
  cases declare v i.decl with
  | error => rfl
  | ok p => exact KeptProofJoin.order p ⟨v,v⟩ _ _ _ same

-- spec: logic.kept
theorem every (i : Input) (ok : run v i = .ok (some p)) :
    Admitted v i.decl p ∧
      ∀ a ∈ i.paths, a.arrives = true →
        Stable (KeptProofHistory.pending (KeptProofHistory.pending [] a.actions) i.tail) p := by
  obtain ⟨q,adm,arms,ans⟩ := (ran ..).mp ok
  obtain ⟨h,eq⟩ := ans.resolve_right (by simp)
  cases eq
  exact ⟨adm,fun a m yes => history q ⟨v,v⟩ (whole q i.tail) [] rfl
    ((joined ..).mpr ⟨arms,.inl ⟨h,rfl⟩⟩) a m yes⟩

-- spec: logic.kept logic.kept.loop
def supply (p : Fact) (t : Frame) : LoopExitKept.Supply :=
  ⟨t.now,[],read t.saved p⟩

-- spec: logic.kept logic.kept.loop
theorem back (p : Fact) (xs : List Action) (t : Frame) (tr : Trace p ⟨v,v⟩ xs t) :
    LoopExitKept.Current p (supply p t) ↔ walk p ⟨v,v⟩ (xs ++ [.useCurrent]) = .ok t := by
  rw [KeptProofHistory.apply_again tr [] rfl]
  exact KeptProofHistory.usable tr [] rfl p

end Reference.Validity.KeptProofProgram
