import Proverb.CoreSpec.NatLemmas

/-!
# Lengths of representable arrays (bytes.value)

These lemmas isolate the two decisions in Layout.make and the zero
case in Layout.array. The prelude applies them to its actual constructors
and checks the applications. No projection of an overflowing layout can
justify a size equation.
-/

namespace Proverb.CoreSpec.LayoutLemmas

noncomputable def select (α : Type) (b : Bool) (fail : α) (pass : b = true → α) : α :=
  Bool.rec (motive := fun v => b = v → α) (fun _ => fail) pass b rfl

theorem selected (α : Type) (p : α → Prop) (b : Bool) (fail : α) (pass : b = true → α)
    (bad : p fail) (good : ∀ h, p (pass h)) : p (select α b fail pass) := by
  cases b
  · exact bad
  · exact good rfl

theorem contradiction (p : Prop) (h : false = true) : p :=
  Eq.rec (motive := fun x _ => Bool.rec (motive := fun _ => Prop) True p x) True.intro h

theorem made (α : Type) (ok : α → Bool) (size : α → Nat) (a b : Bool) (fail : α)
    (pass : a = true → b = true → α) (n : Nat)
    (bad : ok fail = false) (good : ∀ x y, size (pass x y) = n) :
    let r := select α a fail fun x => select α b fail (pass x)
    ok r = true → size r = n := by
  let p := fun r => ok r = true → size r = n
  have empty : p fail := fun h => contradiction _ (bad.symm.trans h)
  exact selected α p a fail _ empty fun x =>
    selected α p b fail (pass x) empty fun y _ => good x y

noncomputable def repeatLayout (α : Type) (empty : α) (build : Nat → α) (n : Nat) : α :=
  Nat.rec (motive := fun _ => α) empty (fun k _ => build (Nat.succ k)) n

theorem extent (α : Type) (ok : α → Bool) (size : α → Nat) (empty : α) (build : Nat → α)
    (factor : Nat) (zero : size empty = 0)
    (step : ∀ k, ok (build k) = true → size (build k) = Nat.mul k factor)
    (count : Nat) :
    ok (repeatLayout α empty build count) = true →
    size (repeatLayout α empty build count) = Nat.mul count factor := by
  induction count with
  | zero => exact fun _ => zero.trans (NatLemmas.zero_mul' factor).symm
  | succ k _ => exact step (Nat.succ k)

theorem inherited (a b : Bool)
    (h : Bool.rec (motive := fun _ => Bool) false b a = true) : And (a = true) (b = true) := by
  cases a
  · exact contradiction _ h
  · exact And.intro rfl h

theorem array (α : Type) (ok : α → Bool) (size : α → Nat) (empty : α) (build : Nat → α)
    (factor : Nat) (zero : size empty = 0)
    (step : ∀ k, ok (build k) = true → size (build k) = Nat.mul k factor)
    (n m : Nat) (elem : Bool) :
    let r := repeatLayout α empty build (Nat.mul n m)
    Bool.rec (motive := fun _ => Bool) false (ok r) elem = true →
    And (elem = true) (size r = Nat.mul n (Nat.mul m factor)) :=
  fun h =>
    let hs := inherited elem _ h
    And.intro hs.left ((extent α ok size empty build factor zero step _ hs.right).trans
      (NatLemmas.mul_assoc' n m factor))

#export_definitions exported [
  "Layout.checked_size", made; "Layout.repeat_size", array]

def definitions : List ProofKernel.Definition := Exported.parse exported

end Proverb.CoreSpec.LayoutLemmas
