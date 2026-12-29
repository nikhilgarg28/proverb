import Reference.Validity.LawComponent

/-! Every reported index has a real chain of references back to
itself. A path into a cycle alone cannot cause a second report. -/
namespace Reference.Validity.LawReport
open EvidenceOrder LawComponent LawOrder
open StrategyCycle (Edge)

-- spec: core.check.generic-logic
def reports (ds : List Edge) (size : Nat) := (List.range size).filter (first ds)

-- spec: core.check.generic-logic
theorem reported (ds : List Edge) (size i : Nat) :
    i ∈ reports ds size ↔ i < size ∧ First ds i := by
  simp [reports,selected]

-- spec: core.check.generic-logic
theorem once (ds : List Edge) (size i : Nat) (inside : i < size) (bad : InCycle ds i) :
    ∃ j ∈ reports ds size, Related ds i j ∧
      ∀ k ∈ reports ds size, Related ds i k → k = j := by
  obtain ⟨j,rel,win⟩ := exists_first _ _ bad
  have bound := Nat.lt_of_le_of_lt (win.2 _ ⟨rel.2,rel.1⟩) inside
  refine ⟨j,(reported ..).mpr ⟨bound,win⟩,rel,?_⟩
  intro k mem connected
  exact LawComponent.unique ds k j ((reported ..).mp mem).2 win
    (together ds k i j ⟨connected.2,connected.1⟩ rel)

-- spec: core.check.generic-logic
theorem exact_reports (q : Prepared) :
    reports q.edges q.plan.keys.length = [] ↔ ∃ r, Ordered q.plan r := by
  rw [← LawOrder.feasible,← Bool.not_eq_true,detected]
  constructor
  · rintro none ⟨e,mem,strict,back⟩
    have inside : e.source < q.plan.keys.length := by
      obtain ⟨k,_,_,need,rfl⟩ := (LawTrace.generated _ _ q.complete e).mp mem
      exact List.idxOf_lt_length_of_mem need.1
    obtain ⟨j,h,_⟩ := once q.edges _ _ inside ⟨e,mem,strict,.same,back⟩
    rw [none] at h; contradiction
  · intro no
    cases he : reports q.edges q.plan.keys.length with
    | nil => rfl
    | cons i is =>
      have hit : i ∈ reports q.edges q.plan.keys.length := by rw [he]; exact .head _
      obtain ⟨e,mem,strict,left,right⟩ := ((reported ..).mp hit).2.1
      exact (no ⟨e,mem,strict,LawComponent.trans _ _ _ _ right left⟩).elim

-- spec: core.check.generic-logic
inductive Chain (ds : List Edge) : Nat → Nat → List Edge → Prop where
  | here : Chain ds i i []
  | next : e ∈ ds → Chain ds e.target j es → Chain ds e.source j (e :: es)

-- spec: core.check.generic-logic
theorem path (ds : List Edge) (i j : Nat) (h : EvidenceOrder.Path ds i j) :
    ∃ es, Chain ds i j es := by
  induction h with
  | same => exact ⟨[],.here⟩
  | step mem _ _ ih =>
    obtain ⟨es,yes⟩ := ih
    exact ⟨_,.next mem yes⟩

-- spec: core.check.generic-logic
theorem explain (q : Prepared) (i : Nat) (hit : i ∈ reports q.edges q.plan.keys.length) :
    ∃ k, q.plan.keys[i]? = some k ∧ ∃ e ∈ q.edges, e.kind ≠ .call ∧
      ∃ before after, Chain q.edges i e.source before ∧ Chain q.edges e.target i after := by
  obtain ⟨inside,⟨e,mem,strict,left,right⟩,_⟩ := (reported ..).mp hit
  obtain ⟨xs,pre⟩ := path _ _ _ left
  obtain ⟨ys,post⟩ := path _ _ _ right
  exact ⟨_,List.getElem?_eq_getElem inside,e,mem,strict,xs,ys,pre,post⟩

end Reference.Validity.LawReport
