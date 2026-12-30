import Live
open Proverb.Machine Proverb.Machine.Charter Classical
namespace Twin
noncomputable section

-- Lifting the small claim across the Heap's container interface.
theorem migrateTickets (xs : List (Box Ticket)) (i j : Nat) (m : Mem vs) (o : Rights)
    (ok : Inv machine ⟨m,join (runCells (box ticket) i xs)
      (join (holes (Box Ticket) j xs.length) o)⟩) :
    ∃ out, Moved (box ticket) i j xs m out ∧
      Inv machine ⟨out,join (runCells (box ticket) j xs)
        (join (holes (Box Ticket) i xs.length) o)⟩ :=
  grow _ _ _ _ _ _ ok

-- Create two different cells. Store their combined authority inside a
-- Heap box. Store the box in a vector element, grow, pop, unbox, mutate.
-- The public theorem exposes the actual steps and the observable result.
theorem run (b : Bool) :
    ∃ i j k : Nat, ∃ m moved popped opened mid out : Mem vs,
    ∃ frame : Rights,
      Moved (box ticket) i j [⟨k,⟨0,1,b⟩⟩] m moved ∧
      Step moved (.take (Box Ticket) (cellLoc j))
        (.val (pack (box ticket) ⟨k,⟨0,1,b⟩⟩)) popped ∧
      Step popped (.take Ticket (cellLoc k)) (.val (pack ticket ⟨0,1,b⟩)) opened ∧
      Replace (S := machine) opened Bool (cellLoc 0) (pack primary (!b)) (pack primary b) mid ∧
      (∀ c rest, ¬ Inv machine ⟨mid,join (permit ⟨0,1,c⟩) rest⟩) ∧
      Replace (S := machine) mid UInt8 (cellLoc 1) (pack backup (code (!b))) (pack backup (code b)) out ∧
      Inv machine ⟨out,join (permit ⟨0,1,!b⟩) frame⟩ ∧
      observe out Bool (cellLoc 0) = some (pack primary (!b)) ∧
      observe out UInt8 (cellLoc 1) = some (pack backup (code (!b))) := by
  let p : Ticket := ⟨0,1,b⟩
  obtain ⟨start,o,h⟩ := newPair b
  rw [← ticket_owns] at h
  obtain ⟨inner,_,h1⟩ := build_box ticket p h
  let elem : Box Ticket := ⟨start.next,p⟩
  obtain ⟨src,_,h2⟩ := build_box (box ticket) elem h1
  have h3 := fresh (Box Ticket) h2
  rw [box_owns,← assoc (token _),comm (token _) (join _ _)] at h3
  let frame := join (token inner.next) (join (token src.next) o)
  have perm (a b c d e : Rights) :
      join a (join (join (join b c) d) e) = join b (join a (join c (join d e))) := by ac_rfl
  rw [perm] at h3
  obtain ⟨_,moved,_,tk,put,hm⟩ := move_one (box ticket) elem inner.next src.next _ frame h3
  obtain ⟨popped,t1,h4⟩ := extract (box ticket) elem src.next hm
  unfold elem at h4
  rw [box_owns,assoc] at h4
  obtain ⟨opened,t2,h5⟩ := extract ticket p start.next h4
  rw [ticket_owns] at h5
  obtain ⟨mid,out,st,pendingOk,st',ok⟩ := update p (!b) h5
  have ne : code b ≠ code (!b) := by cases b <;> decide
  exact ⟨inner.next,src.next,start.next,_,moved,popped,opened,mid,out,_,
    .next tk put (.done ..),t1,t2,st,reject_partial 0 1 (!b) (code b) ne pendingOk,
    st',ok,bothRead _ _ _ _ ((openClose _).mp ok)⟩

end
end Twin
#print axioms Twin.run
#print axioms Twin.migrateTickets
