import Reference.Validity.CarryLayout

/-! Check each argument in its own incoming store. A proof saved on
a path must survive all later writes on that path. A write to any
referenced place suffices to prevent a stale continue. -/
namespace Reference.Validity.CarryHistory
open CarryParameter CarryGate CarryLayout KeptProofWalk KeptProofHistory
open JoinFactFresh LoopExitBindings VersionRead VersionPath

variable {K V : Type} (p : K → Fact) (t : CarryParameter.Top) (i : Input K V)

-- spec: elab.kept logic.kept.loop
theorem each_argument (ok : emit p t i = .ok cs) (k : K) (m : k ∈ cs.map Column.key) :
    Fits p k i.entry ∧ ∀ a ∈ i.edges, a.exit = .back → Fits p k a.site := by
  obtain ⟨_,h,cols⟩ := (agrees ..).mp ok
  rw [← (columns ..).mpr cols,List.map_map] at m
  change k ∈ List.map id _ at m
  rw [List.map_id_fun] at m
  exact (LoopExitBindings.body _ _ h).2 k m

-- spec: elab.kept logic.kept logic.version
theorem from_trace (k : K) (site : Site K V) (v : Versions) (xs : List Action)
    (f : Frame) (path : Trace (p k) ⟨v,v⟩ xs f) (now : site.now = f.now)
    (stored : (site.locals k).type = read f.saved (p k)) :
    Fits p k site ↔ Stable (pending [] xs) (p k) := by
  rw [Fits,stored,now]
  exact usable path [] rfl (p k)

-- spec: elab.kept logic.kept logic.version
theorem stale (entry : Entry p i) (k : K) (m : k ∈ i.bindings)
    (assigned : Assigned i.edges k) (a : Arm K (Site K V)) (edge : a ∈ i.edges)
    (back : a.exit = .back) (v : Versions) (xs : List Action) (f : Frame)
    (path : Trace (p k) ⟨v,v⟩ xs f) (now : a.site.now = f.now)
    (stored : (a.site.locals k).type = read f.saved (p k))
    (r w : Place) (reads : r ∈ refs (p k)) (wrote : w ∈ pending [] xs)
    (overlap : Overlap w r) :
    emit p t i = .error .notReestablished := by
  refine (failed ..).mpr ⟨entry,fun valid => ?_⟩
  have kept := valid k m assigned a edge back
  exact (from_trace p k a.site v xs f path now stored).mp kept r reads w wrote overlap

-- spec: elab.kept logic.kept
theorem on_return (k : K) (a : Arm K (Site K V)) (away : a.exit ≠ .back) :
    argument k a = none :=
  (sent ..).mpr ⟨fun h => (away h).elim,fun _ => rfl⟩

end Reference.Validity.CarryHistory
