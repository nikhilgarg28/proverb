import Reference.Validity.LogicalComparison
import Reference.Validity.BooleanOrder

/-! The primitive logical carriers, including both families of bounded
integers. Their implementations are available in an empty generic context. -/
namespace Reference.Validity.LogicalScalar
open Reference.Validity.Equivalence EquivalenceLibrary ModelOrder LogicalComparison

-- spec: gen.std.logical logic.eq.equiv
inductive Scalar where
  | natural | integer | boolean
  | bounded (signed : Bool) (width : Nat)

-- spec: gen.std.logical logic.eq.equiv
def carrier : Scalar → Type
  | .natural => Nat
  | .integer => Int
  | .boolean => Bool
  | .bounded signed width => (Atom.bounded signed width).ty

-- spec: gen.std.logical logic.eq.equiv
def le : (s : Scalar) → carrier s → carrier s → Prop
  | .natural => fun a b : Nat => a ≤ b
  | .integer => fun a b : Int => a ≤ b
  | .boolean => BooleanOrder.before
  | .bounded false n => fun (a b : Fin (2^n)) => a.val ≤ b.val
  | .bounded true _ => fun a b => a.val ≤ b.val

-- spec: gen.std.logical logic.eq.equiv
theorem natural : Total Eq (fun a b : Nat => a ≤ b) where
  toEquivLaws := (equality_laws Nat).toEquivLaws
  reflexive := Nat.le_refl
  transitive := fun _ _ _ => Nat.le_trans
  total := Nat.le_total
  tie _ _ := ⟨fun h => Nat.le_antisymm h.1 h.2,fun h => ⟨Nat.le_of_eq h,Nat.le_of_eq h.symm⟩⟩
  le_decidable := fun a b => Decidable.em (a ≤ b)

-- spec: gen.std.logical logic.eq.equiv
theorem integer : Total Eq (fun a b : Int => a ≤ b) where
  toEquivLaws := (equality_laws Int).toEquivLaws
  reflexive := Int.le_refl
  transitive := fun _ _ _ => Int.le_trans
  total := Int.le_total
  tie _ _ := ⟨fun h => Int.le_antisymm h.1 h.2,fun h => ⟨Int.le_of_eq h,Int.le_of_eq h.symm⟩⟩
  le_decidable := fun a b => Decidable.em (a ≤ b)

-- spec: gen.std.logical logic.eq.equiv
theorem laws (s : Scalar) : Total Eq (le s) := by
  cases s with
  | natural => exact natural
  | integer => exact integer
  | boolean => exact BooleanOrder.total
  | bounded signed n =>
    cases signed with
    | false =>
      exact TupleOrder.pull (fun a : Fin (2^n) => a.val) natural
        (fun _ _ => ⟨congrArg Fin.val,Fin.ext⟩)
    | true =>
      exact TupleOrder.pull (fun a : (Atom.bounded true n).ty => a.val) integer
        (fun _ _ => ⟨congrArg Subtype.val,Subtype.ext⟩)

variable (s : Scalar)

-- spec: gen.std.logical logic.eq.equiv
def builtin : Evidence Eq (le s) := .order (OrderRelation.inherited (laws s))

-- spec: gen.std.logical logic.eq.equiv
theorem same (a b : carrier s) :
    resolve (builtin s) a b .equiv = .ok (.related Eq a b) ∧
    resolve (builtin s) a b .different = .ok (.neg (.related Eq a b)) ∧
    (holds (.related Eq a b) ↔ a = b) ∧ (holds (.neg (.related Eq a b)) ↔ a ≠ b) :=
  ⟨rfl,rfl,Iff.rfl,Iff.rfl⟩

-- spec: logic.eq.equiv
theorem wrong (a : carrier s) :
    ¬ (∀ x y : carrier s, holds (.related Eq x y) → x ≠ y) :=
  fun bad => bad a a rfl rfl

-- spec: gen.std.logical logic.eq.equiv
def compare (x y : carrier s) (op : Op) : Prop :=
  ∃ t, resolve (builtin s) x y op = .ok t ∧ holds t

-- spec: gen.std.logical logic.eq.equiv
theorem nat_order (a b : Nat) :
    (compare .natural a b .lt ↔ a < b) ∧ (compare .natural a b .le ↔ a ≤ b) ∧
    (compare .natural a b .gt ↔ a > b) ∧ (compare .natural a b .ge ↔ a ≥ b) := by
  simp [compare,builtin,resolve,Evidence.ordering,holds,le]
  change (a ≤ b ∧ a ≠ b ↔ a < b) ∧ (b ≤ a ∧ b ≠ a ↔ b < a)
  omega

-- spec: gen.std.logical logic.eq.equiv
theorem int_order (a b : Int) :
    (compare .integer a b .lt ↔ a < b) ∧ (compare .integer a b .le ↔ a ≤ b) ∧
    (compare .integer a b .gt ↔ a > b) ∧ (compare .integer a b .ge ↔ a ≥ b) := by
  simp [compare,builtin,resolve,Evidence.ordering,holds,le]
  change (a ≤ b ∧ a ≠ b ↔ a < b) ∧ (b ≤ a ∧ b ≠ a ↔ b < a)
  omega

end Reference.Validity.LogicalScalar
