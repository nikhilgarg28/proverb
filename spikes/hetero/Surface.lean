import EndToEnd
open Proverb.Machine Proverb.Machine.Charter Classical
namespace Twin
noncomputable section

-- The existing interface demands set_value for every semantic value,
-- even one whose tag is unrelated to the requested type.
theorem impossibleSmallMut {P : Type} {t : Type} {i : Nat} (s : P)
    (impl : PlaceMutImpl machine 1 t (cellLoc i) P) : False := by
  let d := ghost (P → Prop)
  let f := fun p => impl.set s (pack d p)
  have inj (p q) (e : f p = f q) : p = q := by
    let get := fun a : P => if h : impl.ready a then some (impl.value a h) else none
    have law (p) : get (f p) = some (pack d p) := by
      unfold get f
      rw [dite_eq_left (impl.set_ready _ _),impl.set_value]
    exact pack_inj d (Option.some.inj ((law p).symm.trans ((congrArg get e).trans (law q))))
  let bad : P → Prop := fun x => ∃ p, f p = x ∧ ¬ p x
  have no : ¬ bad (f bad) := by
    rintro ⟨p,h,hp⟩
    have e := inj p bad h
    subst p
    exact hp ⟨bad,rfl,hp⟩
  exact no ⟨bad,rfl,no⟩

-- The source interface need only accept typed replacements. This
-- specialization is for initialized places. The semantic implementation
-- is private to the proof, and the argument and result indices are small.
structure TypedMut (A P : Type) (d : Desc A) (i : Nat) where
  impl : PlaceMutImpl machine 1 A (cellLoc i) Value
  index : P → A
  ready : ∀ p, impl.ready (pack d (index p))
  load : ∀ p, impl.value (pack d (index p)) (ready p) = pack d (index p)
  set : P → A → P
  set_ok : ∀ p y, impl.set (pack d (index p)) (pack d y) = pack d (index (set p y))

def typed {A : Type} (d : Desc A) (i : Nat) : TypedMut A A d i where
  impl := place A (cellLoc i)
  index := id
  ready _ := trivial
  load _ := rfl
  set _ y := y
  set_ok _ _ := rfl

variable {A : Type} {m : Mem vs} {o : Rights}

-- A foreign Heap grant can itself live inside the second Corp. Ownership
-- of the replacement goes in, and exactly the old payload's rights come out.
theorem swap (d : Desc A) (i : Nat) (x y : A)
    (h : Inv machine ⟨m,join (cell d i x) (join (resources d y) o)⟩) :
    ∃ out, Replace (S := machine) m A (cellLoc i) (pack d y) (pack d x) out ∧
      Inv machine ⟨out,join (cell d i ((typed d i).set x y)) (join (resources d x) o)⟩ := by
  obtain ⟨⟨out,st⟩,post,_⟩ := via_write h (typed d i).impl
    (s := pack d x) (v := pack d y) (o := o) ((typed d i).ready x) rfl rfl
  exact ⟨out,st,(post _ _ st).2⟩

theorem deposit (d : Desc A) (x : A)
    (h : Inv machine ⟨m,join (resources d x) o⟩) :
    ∃ out : Mem vs, out.next = m.next+1 ∧
      Inv machine ⟨out,join (cell d m.next x) (join (retained m.next) o)⟩ := by
  have b := birth_step h (Step.birth m 1 1 1 (by decide))
  let slot := openCell A (cellLoc m.next) none
  let tok := edit (tokS (Vs := vs) m.next 1 1)
  have e := exchange_step b (c := 1) (o := join (resources d x) o)
    (x := edit (hborn ⟨m.next,0⟩ 1 1)) (y := join slot tok)
    (comm _ _) (by
      intro v rest hb
      change hbooks _ (total (join (edit _) rest)) at hb
      change hbooks _ (total (join (join slot tok) rest))
      erw [total_join,total_edit] at hb
      unfold slot tok openCell
      erw [total_join,total_join,total_edit,total_edit]
      exact carve (Vs := vs) A _ 1 1 (Nat.le_refl 1) (Nat.dvd_refl 1) _ _ hb)
  change Inv machine ⟨_,join (issued (join slot tok)) (join (resources d x) o)⟩ at e
  rw [issued_join,assoc] at e
  rw [← assoc (issued tok),comm (issued tok),assoc] at e
  obtain ⟨nf,post⟩ := triple_step e (initCell A (cellLoc m.next) (pack d x) rfl)
    (o := join (issued tok) o) rfl
  obtain ⟨r,out,st⟩ := not_not.mp nf
  refine ⟨out,?_,?_⟩
  · cases st; rfl
  have k := post _ _ st
  change Inv machine ⟨out,join (cell d m.next x) (join empty (join (retained m.next) o))⟩ at k
  rwa [unit_left] at k

-- This direction starts at empty too. A and its values are arbitrary,
-- including functions and predicates over snapshots.
theorem reverse (x y : A) :
    ∃ m out : Mem vs, ∃ frame : Rights,
      Replace (S := machine) m (Box A) (cellLoc 1)
        (pack (box (ghost A)) ⟨2,y⟩) (pack (box (ghost A)) ⟨0,x⟩) out ∧
      Inv machine ⟨out,join (cell (box (ghost A)) 1 ⟨2,y⟩)
        (join (resources (box (ghost A)) ⟨0,x⟩) frame)⟩ ∧
      observe out A (cellLoc 0) = some (pack (ghost A) x) := by
  have none (z : A) : resources (ghost A) z = empty := params.gst_copy _ ⟨rfl,rfl⟩
  have a : Inv machine ⟨Mem.empty,join (resources (ghost A) x) empty⟩ := by
    rw [none,unit]; exact Inv.initial
  obtain ⟨m1,n1,h1⟩ := build_box (ghost A) x a
  obtain ⟨m2,n2,h2⟩ := deposit (box (ghost A)) ⟨0,x⟩ h1
  have b : Inv machine ⟨m2,join (resources (ghost A) y)
      (join (cell (box (ghost A)) m1.next ⟨0,x⟩) (join (retained m1.next) empty))⟩ := by
    rw [none,unit_left]; exact h2
  obtain ⟨m3,_,h3⟩ := build_box (ghost A) y b
  rw [n2,n1,← assoc,comm (resources _ _),assoc] at h3
  obtain ⟨out,st,ok⟩ := swap (box (ghost A)) 1 ⟨0,x⟩ ⟨2,y⟩ h3
  refine ⟨m3,out,_,st,ok,?_⟩
  rw [box_owns,← assoc (cell _ _ _),comm (cell _ _ _),assoc,assoc] at ok
  exact exact_read _ _ _ _ _ ok
end
end Twin
#print axioms Twin.impossibleSmallMut
#print axioms Twin.reverse
