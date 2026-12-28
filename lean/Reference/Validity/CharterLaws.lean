import Reference.Validity.LawTotalOrder
import Reference.Validity.LawUses
import Reference.Validity.StakeDeclaration

/-! The three logical operations have fixed types. The remaining five
members use the ordinary trait-law telescope, including the third,
dependent parameter of valid_part. No equality on stakes is decided. -/
namespace Reference.Validity.CharterLaws
open LawApply LawMeaning LawTotalOrder

-- spec: perm.charter
structure Ops (R : Type) where
  join : R → R → R
  valid : R → Prop
  empty : R

-- spec: perm.charter
inductive Law where
  | comm | assoc | unit | validPart | validEmpty
  deriving DecidableEq

variable {R : Type} (o : Ops R)

-- spec: perm.charter gen.trait.laws
def signature : Law → Sig R
  | .comm => value fun a => value fun b =>
      .conclusion (o.join a b = o.join b a)
  | .assoc => value fun a => value fun b => value fun c =>
      .conclusion (o.join (o.join a b) c = o.join a (o.join b c))
  | .unit => value fun a => .conclusion (o.join a o.empty = a)
  | .validPart => value fun a => value fun b =>
      premise (o.valid (o.join a b)) (.conclusion (o.valid a))
  | .validEmpty => .conclusion (o.valid o.empty)

-- spec: perm.charter gen.trait.laws
def Proved (l : Law) := Proves typed id (signature o l)

-- spec: perm.charter gen.trait.laws
theorem agreement :
    (∀ l, Proved o l) ↔ LawUses.Charter o.join o.empty o.valid := by
  have each : (∀ l, Proved o l) ↔ Proved o .comm ∧ Proved o .assoc ∧
      Proved o .unit ∧ Proved o .validPart ∧ Proved o .validEmpty := by
    refine ⟨fun h => ⟨h _,h _,h _,h _,h _⟩,?_⟩
    rintro ⟨a,b,c,d,e⟩ l
    cases l <;> assumption
  rw [each]
  simp only [Proved,signature,all_values,implies]
  rfl

-- spec: perm.charter gen.trait.laws
theorem all_calls :
    (∀ l args p, Applies typed (signature o l) args p → p) ↔
      LawUses.Charter o.join o.empty o.valid := by
  rw [← agreement]
  exact forall_congr' fun l => (universal typed id (signature o l)).symm

-- spec: perm.charter gen.trait.laws
theorem part (a b : R) (h : o.valid (o.join a b)) (laws : ∀ l, Proved o l) :
    Applies typed (signature o .validPart) [some a,some b,none] (o.valid a) ∧ o.valid a := by
  have call : Applies typed (signature o .validPart) [some a,some b,none] (o.valid a) :=
    .next trivial (.next trivial (.next h .done))
  exact ⟨call,instantiate typed id (laws _) call⟩

-- spec: perm.charter gen.trait.laws
theorem needs_proof (a b : R) (p : Prop) :
    ¬ Applies typed (signature o .validPart) [some a,some b] p := by
  intro h
  cases h with
  | next _ h => cases h with
    | next _ h => cases h

-- spec: perm.charter gen.trait.laws perm.charter.empty
theorem empty (laws : ∀ l, Proved o l) : o.valid o.empty :=
  instantiate typed id (laws .validEmpty) (xs := []) (fact := o.valid o.empty) .done

end Reference.Validity.CharterLaws
