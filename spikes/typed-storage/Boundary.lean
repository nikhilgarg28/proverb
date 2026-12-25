import Spike
open Proverb.Machine Proverb.Machine.Charter
namespace Spike
noncomputable section

-- The counterexample uses a particular ordinary whole cell at location 0.
theorem distinct {A : Type} (x y : A)
    (e : stored (ghost A) 0 PFrac.one x = stored (ghost A) 0 PFrac.one y) : x = y := by
  have h := congrArg (fun s : HStake vs => s.cell (cellLoc 0)) e
  simp only [stored, cellS_cell, ite_true] at h
  injection h with _ _ hs
  exact pack_inj (ghost A) (Option.some.inj hs)

-- No small stake representation can denote every one of these typed
-- claims, even with a noncomputable interpretation and nonunique names.
theorem no_small_stake (S : Type) (meaning : S → HStake vs) :
    ¬ ∀ p : S → Prop, ∃ s, meaning s = stored (ghost (S → Prop)) 0 PFrac.one p := by
  intro cover
  let f := fun p => Classical.choose (cover p)
  have inj (p q) (e : f p = f q) : p = q :=
    distinct p q ((Classical.choose_spec (cover p)).symm.trans
      ((congrArg meaning e).trans (Classical.choose_spec (cover q))))
  let bad : S → Prop := fun s => ∃ p, f p = s ∧ ¬ p s
  have liar : ¬ bad (f bad) := by
    rintro ⟨p,h,hp⟩
    have e := inj p bad h
    subst p
    exact hp ⟨bad,rfl,hp⟩
  exact liar ⟨bad,rfl,liar⟩

-- Small *indexed* claims can instead be interpreted separately. No
-- restriction on the other stakes in the frame or on the Corp's books.
structure Claim (F : Family) (t : Nat) (A : Type) where
  meaning : A → F.S t

variable {S : Setting} {t : Nat} {A B : Type}
def Exchange (a : Claim S.F t A) (b : Claim S.F t B) (x : A) (y : B) :=
  ∀ v rest, interpret (S.C t) (join (a.meaning x) rest) v →
    interpret (S.C t) (join (b.meaning y) rest) v

theorem exchange {a : Claim S.F t A} {b : Claim S.F t B} {x : A} {y : B}
    (e : Exchange (S := S) a b x y) (m : Mem S.Vs) (frame : Holding S.F)
    (ok : Inv S ⟨m, join (Holding.single t (a.meaning x)) frame⟩) :
    Inv S ⟨m, join (Holding.single t (b.meaning y)) frame⟩ :=
  exchange_step ok (o := frame) rfl e

-- A value-independent permission cannot itself grant two exact reads.
theorem no_double (d : Desc A) (x y : A) (i : Nat) (m : Mem vs) (o p : Rights)
    (h : Inv machine ⟨m, join (full d i x) o⟩)
    (k : Inv machine ⟨m, join (full d i y) p⟩) : x = y :=
  pack_inj d (Option.some.inj ((exact_read d x i m o h).symm.trans (exact_read d y i m p k)))

theorem exclusive (d : Desc A) (x y : A) (f : PFrac) :
    ¬ ((CellPart.part (Vs := vs) A PFrac.one (some (pack d x))).join
      (.part A f (some (pack d y)))).valid := by
  intro h
  erw [CellPart.join_pp] at h
  split at h
  · change (PFrac.one + f).q ≤ 1 at h
    rw [PFrac.add_q] at h
    change 1 + f.q ≤ 1 at h
    have := f.pos
    grind
  · exact h

end
end Spike
#print axioms Spike.no_small_stake
#print axioms Spike.exchange
#print axioms Spike.exclusive

namespace Spike
-- An actual small PlaceImpl parameter: no snapshot contains a semantic stake.
noncomputable def smallPlace {A : Type} (d : Desc A) (i : Nat) (f : PFrac) :
    PlaceImpl machine 0 A (cellLoc i) A where
  stakes x := Holding.single 0 (stored d i f x)
  ready _ := True
  value x _ := pack d x
  load_ok x _ := (grantPlace params A (cellLoc i) f).load_ok (some (pack d x)) rfl

-- All vector elements may themselves carry ownership. The frame can include
-- the backing blocks and extra capacity. No equality test on History is used.
theorem stress_grow (xs : List (Box (Box History))) (i j : Nat) (m : Mem vs) (o : Rights)
    (h : Inv machine ⟨m, join (runCells (box (box (ghost History))) i xs)
      (join (holes (Box (Box History)) j xs.length) o)⟩) :
    ∃ out, Moved (box (box (ghost History))) i j xs m out ∧
      Inv machine ⟨out, join (runCells (box (box (ghost History))) j xs)
        (join (holes (Box (Box History)) i xs.length) o)⟩ :=
  grow _ _ _ _ _ _ h
end Spike
#print axioms Spike.smallPlace
#print axioms Spike.stress_grow
