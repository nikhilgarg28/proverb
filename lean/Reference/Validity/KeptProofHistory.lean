import Reference.Validity.KeptProofWalk

/-! The list of writes after the last successful assignment is enough
to characterize exactly when the proof still applies. This includes
nonempty histories at a branch point and writes of earlier values. -/
namespace Reference.Validity.KeptProofHistory
open KeptProofWalk KeptProofSupply VersionPath VersionRead JoinFactFresh

-- spec: logic.kept
def record (old : List Place) : Action → List Place
  | .write w => old ++ [w]
  | .refresh _ => []
  | .useCurrent => old

-- spec: logic.kept
def pending (old : List Place) (xs : List Action) := xs.foldl record old

-- spec: logic.kept logic.version
theorem snoc (ws : List Place) (v : Versions) (w : Place) :
    run v (ws ++ [w]) = write w (run v ws) := by
  induction ws generalizing v with
  | nil => rfl
  | cons _ _ ih => exact ih _

variable {p : Fact} {s t : Frame} {a : Action} {xs : List Action}

-- spec: logic.kept logic.version
theorem change (step : Step p s a t) (ws : List Place) (start : s.now = run s.saved ws) :
    t.now = run t.saved (record ws a) := by
  cases step with
  | write h => rw [← (written ..).mpr h,record,snoc,← start]
  | refresh => rfl
  | use => exact start

-- spec: logic.kept logic.version
theorem clock (trace : Trace p s xs t) (ws : List Place) (start : s.now = run s.saved ws) :
    t.now = run t.saved (pending ws xs) := by
  induction trace generalizing ws with
  | nil => exact start
  | cons step _ ih => exact ih _ (change step ws start)

-- spec: logic.kept logic.version
theorem usable (trace : Trace p s xs t) (ws : List Place) (start : s.now = run s.saved ws)
    (q : Fact) : read t.saved q = read t.now q ↔ Stable (pending ws xs) q := by
  rw [clock trace ws start,eq_comm,← versions,stable]

-- spec: logic.kept
theorem apply_again (trace : Trace p s xs t) (ws : List Place)
    (start : s.now = run s.saved ws) :
    walk p s (xs ++ [.useCurrent]) = .ok t ↔ Stable (pending ws xs) p := by
  rw [split,(walked ..).mpr trace,← usable trace ws start]
  change (act p t .useCurrent >>= fun u => walk p u []) = .ok t ↔ _
  rw [act]
  split <;> simp_all only [Bind.bind,Except.bind,walk,reduceCtorEq]

-- spec: logic.kept
theorem needed (trace : Trace p s xs t) (ws : List Place) (start : s.now = run s.saved ws)
    (atEnd : walk p s (xs ++ [.useCurrent]) = .ok t)
    (a : Place) (r : a ∈ refs p) (w : Place) (overlap : Overlap w a) :
    w ∉ pending ws xs :=
  fun m => (apply_again trace ws start).mp atEnd a r w m overlap

-- spec: logic.kept logic.version
theorem kept (p : Fact) (s : Frame) (ws : List Place) :
    walk p s (ws.map Action.write) = .ok ⟨run s.now ws,s.saved⟩ := by
  induction ws generalizing s with
  | nil => rfl
  | cons w _ ih => exact ih ⟨write w s.now,s.saved⟩

-- spec: logic.kept
theorem refreshed (p : Fact) (s : Frame) (e : Evidence) (ws : List Place)
    (h : Valid p s.now e (read s.now p)) :
    walk p s (.refresh e :: ws.map Action.write) = .ok ⟨run s.now ws,s.now⟩ := by
  rw [walk,act,(assigned ..).mpr h]
  exact kept p ⟨s.now,s.now⟩ ws

end Reference.Validity.KeptProofHistory
