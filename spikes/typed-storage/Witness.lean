import Spike
open Proverb.Machine Proverb.Machine.Charter Classical
namespace Spike
noncomputable section
variable {A : Type}

def token (i : Nat) : Rights := Holding.single 0 (tokS (Vs := vs) i 1 1)
theorem distribute (a b : HStake vs) :
    Holding.single (F := machine.F) 0 (join a b) =
      join (Holding.single 0 a) (Holding.single 0 b) := by
  funext i
  change Holding.single (F := machine.F) 0 (join a b) i = join (Holding.single (F := machine.F) 0 a i) (Holding.single (F := machine.F) 0 b i)
  by_cases hi : 0 = i
  · subst i; simp [Holding.single]
  · simp [Holding.single, hi, unit]

theorem fresh (A : Type) {m : Mem vs} {o : Rights} (h : Inv machine ⟨m,o⟩) :
    Inv machine ⟨m.grow (Block.fresh 0 1 1),
      join (vacant A m.next) (join (token m.next) o)⟩ := by
  have b := birth_step h (Step.birth m 0 1 1 (by decide))
  have e := exchange_step b (c := 0) (o := o) (x := hborn ⟨m.next,0⟩ 1 1)
    (comm _ _) (carve (Vs := vs) A m.next 1 1 (Nat.le_refl 1) (Nat.dvd_refl 1))
  erw [distribute, assoc] at e
  exact e

def resources (d : Desc A) (x : A) : Rights := machine.gst (pack d x).2

theorem build_box (d : Desc A) (x : A) {m : Mem vs} {o : Rights}
    (h : Inv machine ⟨m,join (resources d x) o⟩) :
    ∃ out : Mem vs, out.next = m.next + 1 ∧
      Inv machine ⟨out,join (resources (box d) ⟨m.next,x⟩) o⟩ := by
  have b := fresh A h
  rw [← assoc (token _), comm (token _), assoc] at b
  obtain ⟨nf,post⟩ := triple_step b (typed_init d m.next x) (o := join (token m.next) o) rfl
  obtain ⟨r,out,s⟩ := not_not.mp nf
  refine ⟨out, ?_, ?_⟩
  · cases s; rfl
  have k := post _ _ s
  change Inv machine ⟨out,join (full d m.next x) (join empty (join (token m.next) o))⟩ at k
  rw [unit_left, ← assoc] at k
  have eq : resources (box d) ⟨m.next,x⟩ = join (full d m.next x) (token m.next) := by
    change Holding.single (F := machine.F) 0
      (join (own (m.next, pack d x)) empty) = _
    erw [unit, distribute]
    rfl
  rw [eq]; exact k

theorem noRefs (x : A) : resources (ghost A) x = empty :=
  params.gst_copy _ rfl

-- Starting with no assumptions about the world, allocate and store an
-- arbitrary ghost, box the box, then move the outer grant as a vector element.
theorem witness (x : A) :
    ∃ i j : Nat, ∃ m out : Mem vs, ∃ frame : Rights,
      Moved (box (ghost A)) i j [⟨0,x⟩] m out ∧
      Inv machine ⟨out,join (full (box (ghost A)) j ⟨0,x⟩) frame⟩ := by
  have start : Inv machine ⟨Mem.empty,join (resources (ghost A) x) empty⟩ := by
    rw [noRefs,unit]; exact Inv.initial
  obtain ⟨m,_,h⟩ := build_box (ghost A) x start
  obtain ⟨n,_,k⟩ := build_box (box (ghost A)) ⟨0,x⟩ h
  have l := fresh (Box A) k
  have e : resources (box (box (ghost A))) ⟨m.next,⟨0,x⟩⟩ =
      join (full (box (ghost A)) m.next ⟨0,x⟩) (token m.next) := by
    change Holding.single (F := machine.F) 0
      (join (own (m.next, pack (box (ghost A)) ⟨0,x⟩)) empty) = _
    erw [unit, distribute]
    rfl
  rw [e,unit,← assoc,comm,assoc] at l
  rw [comm (token m.next), assoc (vacant _ _)] at l
  obtain ⟨_,out,_,take,put,post⟩ := move_one (box (ghost A)) ⟨0,x⟩ m.next n.next _
    (join (token n.next) (token m.next)) l
  exact ⟨_,_,_,out,_,.next take put (.done ..),post⟩
end
end Spike
#print axioms Spike.witness
