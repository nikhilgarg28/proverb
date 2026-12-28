import Reference.Validity.LawProgram
import Reference.Validity.OrderCases
import Reference.Validity.OrderMember
import Reference.Validity.LogicalScalar

/-! The order example interpreted in the generic signature judgment.
None at a proof position denotes an erased argument with a derivation
of the requested proposition. Value binders range over the full model. -/
namespace Reference.Validity.LawTotalOrder
open LawApply LawMeaning ModelOrder

variable {M : Type}

-- spec: gen.trait.laws
abbrev Sig (M : Type) := Telescope (Option M) (Option Prop) Prop

-- spec: gen.trait.laws
def typed : Option M → Option Prop → Prop
  | some _, none => True
  | none, some p => p
  | _, _ => False

-- spec: gen.trait.laws
def value (k : M → Sig M) : Sig M :=
  .binder none fun
    | some x => k x
    | none => .conclusion False

-- spec: gen.trait.laws
def premise (p : Prop) (s : Sig M) : Sig M := .binder (some p) fun _ => s

-- spec: gen.trait.laws
theorem all_values (k : M → Sig M) :
    Proves typed id (value k) ↔ ∀ x, Proves typed id (k x) := by
  constructor
  · exact fun h x => h (some x) trivial
  · intro h a ha
    cases a with
    | none => exact False.elim ha
    | some x => exact h x

-- spec: gen.trait.laws
theorem implies (p : Prop) (s : Sig M) :
    Proves typed id (premise p s) ↔ (p → Proves typed id s) := by
  constructor
  · exact fun h hp => h none hp
  · intro h a ha
    cases a with
    | none => exact h ha
    | some x => exact False.elim ha

variable (rel le : M → M → Prop)

-- spec: gen.trait.laws
def trans : Sig M :=
  value fun a => value fun b => value fun c =>
    premise (le a b) (premise (le b c) (.conclusion (le a c)))

-- spec: gen.trait.laws
theorem transitive :
    Proves typed id (trans le) ↔ ∀ a b c, le a b → le b c → le a c := by
  simp only [trans,all_values,implies]
  rfl

-- spec: gen.trait.laws
theorem apply_trans (a b c : M) (ab : le a b) (bc : le b c) :
    Applies typed (trans le) [some a,some b,some c,none,none] (le a c) :=
  .next trivial (.next trivial (.next trivial (.next ab (.next bc .done))))

-- spec: gen.trait.laws gen.std.logical
def Members :=
  Proves typed id (value fun a => .conclusion (le a a)) ∧
  Proves typed id (trans le) ∧
  Proves typed id (value fun a => value fun b => .conclusion (le a b ∨ le b a)) ∧
  Proves typed id (value fun a => value fun b =>
    premise (le a b) (premise (le b a) (.conclusion (rel a b)))) ∧
  Proves typed id (value fun a => value fun b =>
    premise (rel a b) (.conclusion (le a b ∧ le b a))) ∧
  Proves typed id (value fun a => value fun b => .conclusion (le a b ∨ ¬ le a b))

-- spec: gen.trait.laws gen.std.logical
theorem order (h : Total rel le) : Members rel le := by
  simp only [Members,all_values,implies,transitive]
  exact ⟨h.reflexive,h.transitive,h.total,fun a b ab ba => (h.tie a b).mp ⟨ab,ba⟩,
    fun a b => (h.tie a b).mpr,h.le_decidable⟩

-- spec: gen.trait.laws gen.std.logical
theorem full_order (parent : Reference.Validity.Equivalence.EquivLaws rel) :
    Members rel le ↔ Total rel le := by
  refine ⟨?_,order rel le⟩
  simp only [Members,all_values,implies,transitive]
  rintro ⟨refl,tr,total,antisym,of_equiv,dec⟩
  exact ⟨⟨parent,refl,tr,total,fun a b =>
    ⟨fun h => antisym a b h.1 h.2,of_equiv a b⟩⟩,dec⟩

-- spec: gen.trait.laws gen.std.logical
theorem runtime {R S : Type} (v : Structural.View R S M) (cmp : R → R → Ordering)
    (h : Ordered v le cmp) (a b : R) :
    Members v.rel le ∧ (cmp a b ≠ .gt ↔ le (v.model (v.snap a)) (v.model (v.snap b))) ∧
      (cmp a b = .eq ↔ v.eq a b = true) :=
  ⟨order _ _ h.model,(comparison v le cmp h a b).2,(comparison v le cmp h a b).1⟩

-- spec: gen.trait.laws gen.std.logical
theorem cases_required (h : Members rel le) : Cases le := by
  have term := h.2.2.2.2.2
  simp only [all_values] at term
  exact term

-- spec: gen.trait.laws gen.std.logical
theorem word (a b : OrderCases.Word) :
    Members Eq Nat.le ∧
    (OrderCases.cmp a b ≠ .gt ↔ a.val ≤ b.val) ∧
    (OrderCases.cmp a b = .eq ↔ a.val = b.val) := by
  refine ⟨order _ _ LogicalScalar.natural,?_⟩
  unfold OrderCases.cmp
  split
  · rename_i lt
    simp [Nat.le_of_lt lt,Nat.ne_of_lt lt]
  · rename_i nlt
    split
    · rename_i gt
      simp [Nat.not_le_of_lt gt,(Nat.ne_of_lt gt).symm]
    · rename_i ngt
      have h := Nat.le_of_not_lt ngt
      simp [Nat.le_antisymm h (Nat.le_of_not_lt nlt)]

end Reference.Validity.LawTotalOrder
