import Checks
open Proverb.Machine Proverb.Machine.Charter Classical

namespace Small
-- A generic alternative to PlaceMutImpl. Only A values can be written.
-- Arbitrary readable and unready states are allowed. Both A and P stay small.
structure Mut (S : Setting) (c : Nat) (t : S.Vs.Ty) (a : Loc) (A P : Type) where
  read : PlaceImpl S c t a P
  repr : A → S.Vs.V
  typed : ∀ x, S.Vs.hasTy (repr x) t
  set : P → A → P
  ready : ∀ p x, read.ready (set p x)
  result : ∀ p x, read.value (set p x) (ready p x) = repr x
  frame : ∀ p x d, d ≠ c → read.stakes (set p x) d = read.stakes p d
  write : ∀ p x, read.ready p →
    writes S c t (read.stakes p c) a (repr x) (read.stakes (set p x) c)

variable {S : Setting} {c : Nat} {t : S.Vs.Ty} {a : Loc} {A P : Type}
theorem via {w : World S} (h : Inv S w) (I : Mut S c t a A P) (p : P) (x : A)
    (hr : I.read.ready p) (o : Holding S.F)
    (own : w.own = join (I.read.stakes p) (join (S.gst (S.Vs.ghost (I.repr x))) o)) :
    (∃ m, Replace w.mem t a (I.repr x) (I.read.value p hr) m) ∧
    ∀ old m, Replace w.mem t a (I.repr x) old m →
      old = I.read.value p hr ∧
      Inv S ⟨m, join (I.read.stakes (I.set p x)) (join (S.gst (S.Vs.ghost old)) o)⟩ ∧
      observe m t a = some (I.repr x) := by
  have rd := via_read h I.read hr own
  obtain ⟨room,post⟩ := replace_step h (I.write p x hr) (I.frame p x) (I.typed x) own
  refine ⟨replace_exists rd room (I.typed x),?_⟩
  intro old m st
  have k := post _ _ st
  have back := via_read k I.read (I.ready p x) (o := join (S.gst (S.Vs.ghost old)) o) rfl
  rw [I.result] at back
  exact ⟨take_val st.choose_spec.1 rd,k,back⟩

-- Any semantic implementation can be restricted to a small indexed
-- representation closed under the selected writes. P need not be injective.
def restrict {Q : Type 1} (J : PlaceMutImpl S c t a Q)
    (embed : P → Q) (repr : A → S.Vs.V) (ty : ∀ x, S.Vs.hasTy (repr x) t)
    (set : P → A → P) (closed : ∀ p x, J.set (embed p) (repr x) = embed (set p x)) :
    Mut S c t a A P where
  read := {
    stakes := fun p => J.stakes (embed p)
    ready := fun p => J.ready (embed p)
    value := fun p h => J.value (embed p) h
    load_ok := fun p h => J.load_ok (embed p) h }
  repr := repr
  typed := ty
  set := set
  ready p x := by
    change J.ready (embed (set p x))
    rw [← closed]; exact J.set_ready _ _
  result p x := by
    change J.value (embed (set p x)) _ = _
    have val : ∀ h, J.value (embed (set p x)) h = repr x := by
      rw [← closed]; exact fun _ => J.set_value _ _
    exact val _
  frame p x d hd := by
    change J.stakes (embed (set p x)) d = _
    rw [← closed]
    exact J.frame_keeps _ _ (J.set_frame _ _) d hd
  write p x hr := by
    change writes _ _ _ _ _ _ (J.stakes (embed (set p x)) c)
    rw [← closed]
    exact J.store_ok _ _ hr (ty x)
end Small

namespace Twin
noncomputable section
def writer {A : Type} (d : Desc A) (i : Nat) :
    Small.Mut machine 1 A (cellLoc i) A A :=
  Small.restrict (place A (cellLoc i)) (pack d) (pack d) (fun _ => rfl)
    (fun _ y => y) (fun _ _ => rfl)

theorem typedReadback {A : Type} (d : Desc A) (i : Nat) (x y : A)
    (m : Mem vs) (o : Rights)
    (h : Inv machine ⟨m,join (cell d i x) (join (resources d y) o)⟩) :
    ∃ out, Replace (S := machine) m A (cellLoc i) (pack d y) (pack d x) out ∧
      Inv machine ⟨out,join (cell d i y) (join (resources d x) o)⟩ ∧
      observe out A (cellLoc i) = some (pack d y) := by
  obtain ⟨⟨out,k⟩,all⟩ := Small.via h (writer d i) x y trivial o rfl
  exact ⟨out,k,(all _ _ k).2⟩
end
end Twin
#print axioms Small.via
#print axioms Small.restrict
#print axioms Twin.typedReadback
