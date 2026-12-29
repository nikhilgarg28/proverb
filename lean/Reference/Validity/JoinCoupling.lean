import Reference.Validity.JoinSynthesis
import Reference.Validity.JoinTarget

/-! A source-generated list is nonoverlapping and stable under
reordering of the writes. Core observes each of the corresponding
fresh variables independently from the old store. -/
namespace Reference.Validity.JoinCoupling
open JoinTarget JoinCover JoinView JoinRegion JoinFrame VersionPath

-- spec: elab.join core.check.join core.check.loop
theorem roots (p : Place) : p ∈ listing order ws ↔
    p ∈ order ∧ Root (ws.map region) p := by
  rw [listing,emit,List.mem_filter,root]

-- spec: elab.join core.check.join core.check.loop
theorem separated (a : p ∈ listing order ws) (b : q ∈ listing order ws) (ne : p ≠ q) :
    ¬Overlap p q :=
  disjoint ((roots ..).mp a).2 ((roots ..).mp b).2 ne

-- spec: elab.join core.check.join core.check.loop
theorem exact_root (old : Store) (h : p ∈ listing order ws) :
    observe old (listing order ws) p = .projection p [] := by
  apply fresh h
  intro q m above
  exact ((roots ..).mp h).2.2 q ((roots ..).mp m).2.1 above

-- spec: elab.join core.check.join core.check.loop
theorem one {order : List Place} (unique : order.Nodup) (ws : List Write) :
    (listing order ws).Nodup := unique.filter _

-- spec: elab.join core.check.join core.check.loop
theorem preserved (old : Store) (p : Place)
    (unaffected : ∀ w ∈ ws, ¬Overlap (region w) p) (order : List Place) :
    observe old (listing order ws) p = .original (old.contents p) := by
  apply (untouched ..).mpr
  rintro ⟨q,m,hit⟩
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp ((roots ..).mp m).2.1
  exact unaffected w mem hit

-- spec: elab.join core.check.join core.check.loop
theorem permitted (order : List Place)
    (typed : ∀ w ∈ ws, ∃ ty, JoinHead.Allowed l (region w) ty)
    (m : p ∈ listing order ws) : ∃ ty, JoinHead.declare l p = .ok ty := by
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp ((roots ..).mp m).2.1
  obtain ⟨ty,ok⟩ := typed w mem
  exact ⟨ty,(JoinHead.declared ..).mpr ok⟩

-- spec: elab.join core.check.join core.check.loop
theorem scheduled (order : List Place) (coverage : ∀ p, p ∈ a ↔ p ∈ b) :
    listing order a = listing order b := by
  apply JoinCover.independent
  simp only [List.mem_map,coverage,implies_true]

end Reference.Validity.JoinCoupling
