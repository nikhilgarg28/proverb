import Surface
open Proverb.Machine Proverb.Machine.Charter Classical
namespace Twin
noncomputable section

-- A source ticket is data. Its live authority cannot be copied.
theorem noDuplicate (p : Ticket) (m : Mem vs) (frame : Rights) :
    ¬ Inv machine ⟨m,join (permit p) (join (permit p) frame)⟩ := by
  intro h
  have a := (openClose p).mp h
  rw [← assoc,comm (pending _ _ _ _),assoc] at a
  have k := (openClose p).mp a
  unfold pending at k
  have regroup (x y z : Rights) :
      join (join x y) (join (join x y) z) =
      join (join x x) (join y (join y z)) := by ac_rfl
  rw [regroup] at k
  let s := edit (stored primary p.left PFrac.one p.bit)
  have v := k.2 1
  have hv := (machine.C 1).books_valid _ _ v
  have dup : valid (join s s) := by
    have u := valid_part _ _ hv
    simp only [Holding.join_apply] at u
    have w := valid_part _ _ u
    change valid (join (issued s 1) (issued s 1)) at w
    unfold issued at w
    erw [Holding.single_same] at w
    exact w
  change valid (total (join s s)) at dup
  unfold s at dup
  rw [total_join,total_edit] at dup
  have bad := dup.2 (cellLoc p.left)
  simp only [HStake.join_cell, stored, cellS_cell, ite_true] at bad
  change CellPart.valid (CellPart.join _ _) at bad
  erw [CellPart.join_pp] at bad
  simp only [and_self, ite_true] at bad
  change (PFrac.one + PFrac.one).q ≤ 1 at bad
  rw [PFrac.add_q] at bad
  change (1 : Rat) + 1 ≤ 1 at bad
  grind

theorem noCopy (p : Ticket) : ¬ vs.copyable (pack ticket p).2 := by
  intro h
  have bad : [p] = [] := h.2
  contradiction

-- Actually store a Vec header containing an initialized Box<Ticket> range
-- inside another Heap box, then take the header and recover its exact rights.
theorem boxedVec (b : Bool) :
    ∃ i j k : Nat, ∃ m out : Mem vs, ∃ frame : Rights,
    let v : Vec (Box Ticket) := ⟨j,[⟨i,⟨0,1,b⟩⟩]⟩
    Step m (.take (Vec (Box Ticket)) (cellLoc k))
      (.val (pack (vec (box ticket)) v)) out ∧
    Inv machine ⟨out,join (resources (vec (box ticket)) v) frame⟩ := by
  let p : Ticket := ⟨0,1,b⟩
  obtain ⟨m0,o,h⟩ := newPair b
  rw [← ticket_owns] at h
  obtain ⟨m1,_,h1⟩ := build_box ticket p h
  let elem : Box Ticket := ⟨m0.next,p⟩
  obtain ⟨m2,_,h2⟩ := build_box (box ticket) elem h1
  let v : Vec (Box Ticket) := ⟨m1.next,[elem]⟩
  have same : resources (vec (box ticket)) v =
      resources (box (box ticket)) ⟨m1.next,elem⟩ := rfl
  rw [← same] at h2
  obtain ⟨m3,_,h3⟩ := build_box (vec (box ticket)) v h2
  rw [box_owns,assoc] at h3
  obtain ⟨out,st,ok⟩ := extract (vec (box ticket)) v m2.next h3
  exact ⟨m0.next,m1.next,m2.next,m3,out,_,st,ok⟩

theorem different_encoding (b : Bool) : primary.byte b ≠ backup.byte (code b) := by
  cases b <;> decide

end
end Twin
#print axioms Twin.noDuplicate
#print axioms Twin.noCopy
#print axioms Twin.boxedVec
#print axioms Twin.reject_partial
#print axioms Proverb.Machine.adequacy
#print axioms Proverb.Machine.no_fault
