import Reference.Validity.LawTotalOrder
import Reference.Validity.LawApplications
import Reference.Validity.LawExamples

/-! Semantic projections of the attributed programs. A generic proof
uses only the instantiated facts it has called for, even when the
implementation has established a universally quantified theorem. -/
namespace Reference.Validity.LawUses
open LawApply LawMeaning LawTotalOrder

variable {M R : Type}

-- spec: gen.trait.laws
def law (p : M → Prop) := Proves typed id (value fun x => .conclusion (p x))

-- spec: gen.trait.laws
theorem use_at {p : M → Prop} (h : law p) (x : M) : p x :=
  instantiate typed id h (xs := [some x]) (.next trivial .done)

-- spec: gen.trait.laws
theorem wrap (p q : Nat → Prop) (bound : law p) (opened : ∀ n, q n ↔ p n) : law q :=
  (all_values _).mpr fun n => (opened n).mpr (use_at bound n)

-- spec: gen.trait.laws
theorem shifted_target (n : Nat) : ¬ (∀ p : Nat → Prop, p n → p (n + 1)) :=
  fun use => Nat.ne_of_lt (Nat.lt_succ_self n) (use (fun k => n = k) rfl)

-- spec: gen.trait.laws
theorem shifted_call (n : Nat) : ¬ (∀ p : Nat → Prop, p (n + 1) → p n) :=
  fun use => Nat.ne_of_lt (Nat.lt_succ_self n) (use (fun k => k = n + 1) rfl)

-- spec: gen.trait.laws
theorem identity (x : R) (p : M → Prop) (a : M) (h : law p) :
    ∃ r : R, r = x ∧ p a := ⟨x,rfl,use_at h a⟩

-- spec: gen.trait.laws
theorem forward (x : R) (model : R → M) (rel : M → M → Prop)
    (h : law (fun a => rel a a)) (b : Bool) :
    let identityCall := fun a : R => a
    let forwardCall := fun a => identityCall a
    let r := if b then forwardCall x else identityCall x
    r = x ∧ rel (model x) (model r) := by
  cases b <;> exact ⟨rfl,use_at h (model x)⟩

-- spec: gen.trait.laws
theorem related (rel related : M → M → Prop) (x : M)
    (opened : related x x ↔ rel x x) (h : law (fun a => rel a a)) : related x x :=
  opened.mpr (use_at h x)

-- spec: gen.trait.laws
theorem no_call (x : M) :
    ¬ (∀ p q : M → M → Prop, (p x x ↔ q x x) → p x x) :=
  fun h => h (fun _ _ => False) (fun _ _ => False) Iff.rfl

-- spec: gen.trait.laws
theorem maximum (a b : M) (rel : M → M → Prop) (h : law (fun x => rel x x))
    (c : Bool) (cmp : (c = true → rel a b) ∧ (c = false → rel b a)) :
    let r := if c then b else a
    rel a r ∧ rel b r := by
  cases c with
  | false => exact ⟨use_at h a,cmp.2 rfl⟩
  | true => exact ⟨cmp.1 rfl,use_at h b⟩

-- spec: gen.trait.laws
theorem best (owns : M → Prop) (bestKey k : M) (eq : bestKey = k) (h : owns k) :
    owns bestKey := eq.symm ▸ h

-- spec: gen.trait.laws
theorem own_order : law (fun a : Nat => a ≤ a) :=
  (all_values _).mpr Nat.le_refl

-- spec: gen.trait.laws
theorem weaken (x y : Nat) : (x < y → x ≤ y) ∧ (x > y → x ≥ y) :=
  ⟨Nat.le_of_lt,Nat.le_of_lt⟩

/- In the permission examples only the Charter members are logical
laws. The erased runtime method same requires its own evidence. -/

-- spec: gen.trait.laws
def Charter (join : M → M → M) (empty : M) (valid : M → Prop) :=
  (∀ a b, join a b = join b a) ∧
  (∀ a b c, join (join a b) c = join a (join b c)) ∧
  (∀ a, join a empty = a) ∧
  (∀ a b, valid (join a b) → valid a) ∧ valid empty

-- spec: gen.trait.laws
theorem piece : Charter (fun a _ : Unit => a) () (fun _ => (0 : Nat) = 0) :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl,fun _ _ h => h,rfl⟩

-- spec: gen.trait.laws
theorem invalid_empty : ¬ Charter (fun a _ : Unit => a) () (fun _ => (0 : Nat) = 1) :=
  fun h => Nat.zero_ne_add_one 0 h.2.2.2.2

-- spec: gen.trait.laws
theorem ledger (join : M → M → M) (x y : M) (ok : M → Prop)
    (opened : ∀ a, ok a ↔ a = a) (_premise : ok (join x y)) : ok x :=
  (opened x).mpr rfl

-- spec: gen.trait.laws
theorem right (copy : Prop) :
    let charter := Charter (fun a _ : Unit => a) () (fun _ => (0 : Nat) = 0)
    (copy ∧ charter) ↔ copy := ⟨And.left,fun h => ⟨h,piece⟩⟩

-- spec: gen.trait.laws
theorem no_copy :
    let charter := Charter (fun a _ : Unit => a) () (fun _ => (0 : Nat) = 0)
    ¬ (∀ copy : Prop, charter → copy ∧ charter) :=
  fun h => (h False piece).1

end Reference.Validity.LawUses
