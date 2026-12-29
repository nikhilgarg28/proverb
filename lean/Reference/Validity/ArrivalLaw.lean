import Reference.Validity.ArrivalCalls

/-! No disagreement can be masked by changing traversal order. At a
split the continuation has no content variable for this local. All
other shapes require unanimity on the entire field tree. -/
namespace Reference.Validity.ArrivalLaw
open ArrivalShape ArrivalMerge ArrivalPlan

variable (p : Policy)

-- spec: values.open.join
theorem order (xs ys : List Shape) (h : ∀ s, s ∈ xs ↔ s ∈ ys) :
    merge p xs = merge p ys := by
  have nonempty : xs = [] ↔ ys = [] := by
    cases xs <;> cases ys <;> simp
    · rename_i y ys
      exact False.elim (by simpa using (h y).mpr List.mem_cons_self)
    · rename_i x xs
      exact False.elim (by simpa using (h x).mp List.mem_cons_self)
  have valid (o) : Rule p xs o ↔ Rule p ys o := by
    simp only [Rule,Same,CanSplit,Mixed,ne_eq,h,nonempty]
  have fail (e) : Reject p xs e ↔ Reject p ys e := by
    cases e <;> simp only [Reject,Same,CanSplit,Mixed,ne_eq,h,nonempty]
  cases e : merge p xs with
  | ok o => exact ((merged ..).mpr ((valid _).mp ((merged ..).mp e))).symm
  | error a => exact ((rejected ..).mpr ((fail _).mp ((rejected ..).mp e))).symm

-- spec: values.open.join
theorem agrees (xs : Edges) (q : Plan) (ok : check p xs = .ok q) (s : Shape)
    (notMoved : s ≠ .moved) :
    q.result = some s ↔ Same (arriving xs) s := by
  have h := ((checked ..).mp ok).1
  constructor
  · intro e
    rcases h with ⟨_,none⟩ | ⟨t,all,h⟩ | ⟨_,_,gone⟩
    · rw [none] at e; cases e
    · have eq := Option.some.inj (h.symm.trans e)
      exact eq ▸ all
    · exact False.elim (notMoved (Option.some.inj (e.symm.trans gone)))
  · intro a
    have identity : Rule p (arriving xs) (some s) := .inr (.inl ⟨_,a,rfl⟩)
    exact Except.ok.inj (((merged ..).mpr h).symm.trans ((merged ..).mpr identity))

-- spec: values.open.join
theorem lost (xs : Edges) (q : Plan) (ok : check p xs = .ok q)
    (m : Mixed (arriving xs)) :
    q.result = some .moved ∧ p.home = .freeLocal ∧ p.duty ≠ .linear := by
  rcases ((checked ..).mp ok).1 with ⟨z,_⟩ | ⟨_,a,_⟩ | ⟨k,d,h⟩
  · have full := m.1; rw [z] at full; contradiction
  · exact False.elim (disjoint a m)
  · exact ⟨h,k.2,d⟩

-- spec: values.open.join
theorem statically (xs : Edges) (q : Plan) (ok : check p xs = .ok q) :
    q.edges = xs.map (emit p.duty q.result) ∧ q.edges.length = xs.length := by
  have eq := ((per_edge ..).mpr ((checked ..).mp ok).2).symm
  exact ⟨eq,by rw [eq,List.length_map]⟩

-- spec: values.open.join ops.using.deed
theorem linear (xs : Edges) (q : Plan) (ok : check p xs = .ok q) (lin : p.duty = .linear)
    (has : some Shape.whole ∈ xs) : q.result = some .whole ∧
      ∀ s, some s ∈ xs → s = Shape.whole := by
  have m := (present ..).mpr has
  rcases ((checked ..).mp ok).1 with ⟨z,_⟩ | ⟨s,a,h⟩ | ⟨_,d,_⟩
  · rw [z] at m; contradiction
  · have eq := a.2 _ m
    exact ⟨h.trans (congrArg some eq.symm),fun _ k => (a.2 _ ((present ..).mpr k)).trans eq.symm⟩
  · exact False.elim (d lin)

end Reference.Validity.ArrivalLaw
