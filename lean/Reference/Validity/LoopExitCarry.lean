import Reference.Validity.LoopExitKept

/-! The assignment test ranges over all paths in the written loop,
including those that return. Only edges targeting this top must reestablish
the template. A path supplies its last checked assignment, if any, at the
versions just before the remaining writes. -/
namespace Reference.Validity.LoopExitCarry
open LoopExitKept JoinFactFresh JoinFactPath JoinFactMerge JoinFactLoop VersionRead VersionPath

-- spec: logic.kept.loop logic.kept
structure Path where
  exit : End
  prior : Option (List Place)
  later : List Place

-- spec: logic.kept.loop logic.kept
def history (r : Path) : List Place := r.prior.getD [] ++ r.later

-- spec: logic.kept.loop logic.kept
def edge (r : Path) : Edge := ⟨r.exit,(history r).reverse.map Action.write⟩

-- spec: logic.kept.loop logic.kept
theorem recorded (r : Path) : (footprint (edge r).events).reverse = history r := by
  suffices h : ∀ ws : List Place, footprint (ws.map Action.write) = ws by
    simp only [edge,h,List.reverse_reverse]
  intro ws
  induction ws <;> simp_all [footprint,writes]

variable (p : Fact) (v : Versions)

-- spec: logic.kept.loop logic.kept
def route (r : Path) : Route :=
  ⟨edge r,v,read (VersionPath.run v (r.prior.getD [])) p⟩

-- spec: logic.kept.loop logic.kept logic.version
theorem latest (r : Path) :
    Current p (route p v r).supply ↔ Stable r.later p := by
  have seq (as bs : List Place) (w : Versions) :
      VersionPath.run w (as ++ bs) = VersionPath.run (VersionPath.run w as) bs := by
    induction as generalizing w with
    | nil => rfl
    | cons _ _ ih => simp only [List.cons_append,VersionPath.run]; apply ih
  simp only [Current,route,Route.supply,recorded,history,seq]
  rw [eq_comm,← JoinFactFresh.versions,stable]

-- spec: logic.kept.loop logic.kept
def assigns (rs : List Path) := rs.any fun r => r.prior.isSome

-- spec: logic.kept.loop logic.kept
def input (entry : Supply) (rs : List Path) : Input :=
  ⟨entry,rs.map (route p (VersionPath.run entry.start entry.writes))⟩

-- spec: logic.kept.loop logic.kept
def Required (entry : Supply) (rs : List Path) :=
  (∃ r ∈ rs, r.prior ≠ none) →
    Current p entry ∧ ∀ r ∈ rs, r.exit = .back → Stable r.later p

-- spec: logic.kept.loop logic.kept
def check (entry : Supply) (rs : List Path) : Except Unit Unit :=
  if assigns rs && !validate p (input p entry rs) then .error () else .ok ()

-- spec: logic.kept.loop logic.kept
theorem assigned (rs : List Path) : assigns rs = true ↔ ∃ r ∈ rs, r.prior ≠ none := by
  simp only [assigns,List.any_eq_true]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  cases r.prior <;> simp

-- spec: logic.kept.loop logic.kept
theorem paths (entry : Supply) (rs : List Path) :
    validate p (input p entry rs) = true ↔
      Current p entry ∧ ∀ r ∈ rs, r.exit = .back → Stable r.later p := by
  rw [validated]
  simp only [Invariant,input,List.forall_mem_map,latest]
  rfl

-- spec: logic.kept.loop logic.kept
theorem checked (entry : Supply) (rs : List Path) (u : Unit) :
    check p entry rs = .ok u ↔ Required p entry rs := by
  cases u
  rw [check,exclude_success,and_iff_left rfl,Required,← assigned,← paths]
  cases assigns rs <;> cases validate p (input p entry rs) <;> decide

-- spec: logic.kept.loop logic.kept
def stage (entry : Supply) :=
  Stage.ofDecision (check p entry) (fun rs _ => Required p entry rs) (checked p entry)

-- spec: logic.kept.loop logic.kept logic.facts.exits
theorem body (entry : Supply) (rs : List Path) (c : Context)
    (h : check p entry rs = .ok ()) (a : assigns rs = true) :
    ∃ t, install p c (input p entry rs) = .ok t ∧ available t p = true := by
  have ready := (paths ..).mpr (((checked ..).mp h) ((assigned ..).mp a))
  have issued : install p c (input p entry rs) = .ok
      (top {c with kept := p :: c.kept} ((input p entry rs).paths.map Route.edge)) := by
    rw [install,ite_eq_left ready]
  exact ⟨_,issued,assume_at_top _ _ _ _ issued⟩

-- spec: logic.kept.loop logic.kept
theorem order (entry : Supply) (same : ∀ r, r ∈ rs ↔ r ∈ ss) :
    check p entry rs = .ok () ↔ check p entry ss = .ok () := by
  simp only [checked,Required,same]

end Reference.Validity.LoopExitCarry
