import Reference.Validity.JoinFactMerge

/-! The same written edges determine both the start of a pass and the join. A continue to this top is a back edge. A break to this exit contributes to the join. Targets and complete write footprints, including crossed cleanups, are already resolved. -/
namespace Reference.Validity.JoinFactLoop
open JoinFactFresh JoinFactPath JoinFactMerge VersionPath

-- spec: logic.facts.exits elab.loop.writes
def backEdges : List Edge → List (List Place) :=
  List.filterMap fun e => match e.exit with
    | .back => some (footprint e.events)
    | _ => none

-- spec: logic.facts.exits elab.loop.writes
theorem back_edge (xs : List Edge) (ws : List Place) :
    ws ∈ backEdges xs ↔ ∃ e ∈ xs, e.exit = .back ∧ footprint e.events = ws := by
  rw [backEdges,List.mem_filterMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  cases e.exit <;> simp

-- spec: logic.facts.exits
structure Context where
  before : List Fact
  kept : List Fact
  scope : Scope

variable (c : Context)

-- spec: logic.facts.exits elab.loop.writes
def top (xs : List Edge) : Top := ⟨c.before,backEdges xs,c.kept⟩

-- spec: logic.facts.exits elab.loop.writes
theorem starts (xs : List Edge) (p : Fact) :
    available (top c xs) p = true ↔ p ∈ c.kept ∨
      (p ∈ c.before ∧ ∀ e ∈ xs, e.exit = .back → Stable (footprint e.events) p) := by
  rw [known]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · exact fun h e m b => h _ ((back_edge ..).mpr ⟨_,m,b,rfl⟩)
  · intro h ws k
    obtain ⟨e,m,b,rfl⟩ := (back_edge ..).mp k
    exact h e m b

-- spec: logic.facts.exits elab.loop.writes logic.version
theorem versions (v : Versions) (xs : List Edge) (p : Fact)
    (ordinary : p ∉ c.kept) (before : p ∈ c.before) :
    available (top c xs) p = true ↔ ∀ e ∈ xs, e.exit = .back →
      VersionRead.read (run v (footprint e.events)) p = VersionRead.read v p := by
  rw [starts,or_iff_right ordinary,and_iff_right before]
  simp only [← JoinFactFresh.versions,stable]

-- spec: logic.facts.exits elab.join
def stage : Stage (List Edge) (Option Table) Unit :=
  Stage.ofDecision (fun xs => Except.ok (ε := Unit) (merge (top c xs) c.scope xs))
    (fun xs out => Valid (top c xs) c.scope xs out)
    (by intro xs out; rw [Except.ok.injEq,merged])

-- spec: logic.facts.exits elab.join
theorem after (xs : List Edge) (t : Table) :
    (stage c).check xs = .ok (some t) ↔ Live xs ∧
      ∀ p, t p = true ↔ Common (top c xs) c.scope xs p := (stage c).accepts ..

-- spec: logic.facts.exits elab.join
theorem none_left (xs : List Edge) :
    (stage c).check xs = .ok none ↔ ¬ Live xs := (stage c).accepts ..

-- spec: logic.facts.exits elab.join elab.loop.writes
theorem independent (same : ∀ e, e ∈ xs ↔ e ∈ ys) :
    (stage c).check xs = (stage c).check ys := by
  have h (p : Fact) : Known (top c xs) p ↔ Known (top c ys) p := by
    simp only [← known,starts,same]
  have eq : collect (top c xs) c.scope xs = collect (top c ys) c.scope ys := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [collected,Common,same,Has,h]
  have history : Live xs ↔ Live ys := by simp only [Live,same]
  have both : merge (top c xs) c.scope xs = merge (top c ys) c.scope ys := by
    have reach (es : List Edge) : es.any (fun e => reaches e.exit) = true ↔ Live es := by
      simp only [List.any_eq_true,arrives,Live]
    have b := Bool.eq_iff_iff.mpr ((reach xs).trans (history.trans (reach ys).symm))
    simp only [merge,b,eq]
  change Except.ok (ε := Unit) (merge (top c xs) c.scope xs) = Except.ok _
  rw [both]

end Reference.Validity.JoinFactLoop
