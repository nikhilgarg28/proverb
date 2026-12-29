import Reference.Validity.PointerSpace
import Reference.Validity.OrderCall

/-! These instances are independent of the pointee. The snapshot
keeps the whole logical pointer, even if distinct snapshots compare
equal. The runtime comparison factors through the two words. -/
namespace Reference.Validity.PointerOrder
open PointerSpace ModelOrder

variable (w : Placement)

-- spec: gen.std.pointer mem.addr
def word (p : Ptr w) : Word := addr w p.val

-- spec: gen.std.pointer gen.std
def view : Structural.View (Ptr w) (Ptr w) (Ptr w) :=
  ⟨id,id,fun p q => word w p = word w q,fun p q => decide (word w p = word w q)⟩

-- spec: gen.std.pointer
def le (p q : Ptr w) := (word w p).val ≤ (word w q).val

-- spec: gen.std.pointer gen.std.logical
theorem total : Total (view w).rel (le w) where
  symm _ _ h := Eq.symm h
  trans _ _ _ h k := Eq.trans h k
  refl _ := rfl
  reflexive _ := Nat.le_refl _
  transitive _ _ _ := Nat.le_trans
  total _ _ := Nat.le_total _ _
  tie a b := by
    change _ ∧ _ ↔ word w a = word w b
    unfold le
    rw [Fin.ext_iff]
    exact ⟨fun h => Nat.le_antisymm h.1 h.2,fun h => ⟨Nat.le_of_eq h,Nat.le_of_eq h.symm⟩⟩
  le_decidable a b := Decidable.em ((word w a).val ≤ (word w b).val)

-- spec: gen.std.pointer mem.model
def compare (a b : Word) : Ordering :=
  if a.val < b.val then .lt else if b.val < a.val then .gt else .eq

-- spec: gen.std.pointer
def cmp (p q : Ptr w) := compare (word w p) (word w q)

-- spec: gen.std.pointer gen.std
theorem ordered : Ordered (view w) (le w) (cmp w) where
  parent := ⟨(total w).toEquivLaws,fun _ _ => decide_eq_true_iff⟩
  model := total w
  agrees a b := by
    change Describes (le w) a b _
    unfold cmp compare
    split
    · rename_i lt
      exact ⟨Nat.le_of_lt lt,Nat.not_le_of_lt lt⟩
    · rename_i ab
      split
      · rename_i lt
        exact ⟨Nat.le_of_lt lt,Nat.not_le_of_lt lt⟩
      · rename_i ba
        exact ⟨Nat.le_of_not_lt ba,Nat.le_of_not_lt ab⟩

-- spec: gen.std.pointer gen.std
def method (g : OrderRelation.Grade) : OrderRelation.Method (view w) g :=
  match g with
  | .ord => OrderRelation.ofOrd (ordered w)
  | .partialOrd => ⟨le w,fun a b => some (cmp w a b),
      Equality.inherited _ (ordered w).parent,OrderRelation.inherited (total w),
      (ordered w).agrees⟩

-- spec: gen.std.pointer gen.std
theorem methods (g : OrderRelation.Grade) (p q : Ptr w) :
    Equality.Needs (view w) .partialEq ∧ Equality.Needs (view w) .eq ∧
    (method w g).cmp p q = some (cmp w p q) ∧
    (cmp w p q = .eq ↔ (view w).eq p q = true) :=
  ⟨Equality.inherited _ (ordered w).parent,(ordered w).parent,by cases g <;> rfl,
    (ModelOrder.comparison _ _ _ (ordered w) p q).1⟩

-- spec: gen.std.pointer mem.model
theorem addresses (p q : Ptr w) :
    ((view w).eq p q = true ↔ word w p = word w q) ∧
    (cmp w p q = .lt ↔ (word w p).val < (word w q).val) ∧
    (cmp w p q = .gt ↔ (word w q).val < (word w p).val) := by
  refine ⟨decide_eq_true_iff,?_⟩
  unfold cmp compare
  split
  · rename_i lt
    simp [lt,Nat.not_lt_of_ge (Nat.le_of_lt lt)]
  · rename_i ab
    split
    · rename_i ba
      simp [ab,ba]
    · rename_i ba
      simp [ab,ba]

end Reference.Validity.PointerOrder
