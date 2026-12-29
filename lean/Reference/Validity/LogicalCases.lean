import Reference.Validity.LogicalScalar
import Reference.Validity.EqualityCases

/-! Resolved comparison obligations from the logical equality examples.
A missing entry is an input fact about the enclosing environment. -/
namespace Reference.Validity.LogicalCases
open Reference.Validity.Equivalence LogicalComparison Structural

variable {A R S M : Type}

-- spec: logic.eq.equiv logic.eq
theorem unbound (a b : A) :
    let e := Evidence.absent (r := (Eq : A → A → Prop)) (p := Eq)
    resolve e a b .equiv = .error .partialEquiv ∧
    resolve e a b .different = .error .partialEquiv ∧
    resolve e a b .same = .ok (.identity a b) ∧
    (holds (.identity a b) ↔ a = b) := ⟨rfl,rfl,rfl,Iff.rfl⟩

-- spec: logic.eq.equiv logic.eq
theorem proposition (q : Prop) :
    let e := Evidence.absent (r := (Eq : Prop → Prop → Prop)) (p := Eq)
    resolve e q q .same = .ok (.identity q q) ∧ holds (.identity q q) ∧
    resolve e q q .equiv = .error .partialEquiv := ⟨rfl,rfl,rfl⟩

-- spec: logic.eq.equiv gen.std gen.std.logical
theorem from_parent (v : View R S M) (h : Equality.Needs v .partialEq) (a b : M) :
    resolve (.equivalence (p := Eq) h.1) a b .equiv = .ok (.related v.rel a b) := rfl

-- spec: logic.eq.equiv gen.std
theorem options (a b : Option Nat) :
    let v := EqualityCases.u32
    let h := Equality.inherited v (StructuralLibrary.primitive 32).1.toParent
    let lifted := Equality.optional_partial v h
    resolve (.equivalence (p := Eq) lifted.1) a b .equiv =
      .ok (.related (Equality.optional v).rel a b) := rfl

-- spec: logic.eq.equiv
inductive Flag where
  | on | off

-- spec: logic.eq.equiv
def flagRel (_ _ : Flag) : Prop := (0 : Nat) = 0

-- spec: logic.eq.equiv gen.std.logical.laws
theorem flagLaws : PartialLaws flagRel :=
  ⟨fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

-- spec: logic.eq.equiv
theorem flag (a b : Flag) :
    let e := Evidence.equivalence (p := Eq) flagLaws
    resolve e a b .equiv = .ok (.related flagRel a b) ∧
    resolve e a b .different = .ok (.neg (.related flagRel a b)) ∧
    (holds (.related flagRel a b) ↔ flagRel a b) ∧
    (holds (.neg (.related flagRel a b)) ↔ ¬ flagRel a b) :=
  selected (p := Eq) a b flagLaws

-- spec: logic.eq.equiv logic.eq
theorem distinct : ¬ (∀ x y : Flag, holds (.related flagRel x y) → x = y) := by
  intro bad
  cases bad .on .off rfl

-- spec: logic.eq.equiv gen.std.logical.laws
theorem key_laws {r : A → A → Prop} (h : PartialLaws r) :
    PartialLaws (fun x y : A × Nat => r x.1 y.1) :=
  ⟨fun _ _ => h.symm _ _,fun _ _ _ => h.trans _ _ _⟩

-- spec: logic.eq.equiv gen.std.logical.laws
theorem record (v : View R S M) (h : Equality.Needs v .partialEq) (a b : M × Nat) :
    let key := fun x y : M × Nat => v.rel x.1 y.1
    let e := Evidence.equivalence (p := Eq) (key_laws h.1)
    resolve e a b .equiv = .ok (.related key a b) ∧
    (holds (.related key a b) ↔ v.rel a.1 b.1) :=
  ⟨rfl,Iff.rfl⟩

-- spec: logic.eq.equiv
def members (xs ys : List Nat) : Prop := ∀ n, n ∈ xs ↔ n ∈ ys

-- spec: logic.eq.equiv logic.eq
theorem sets :
    EquivLaws members ∧
    ∃ xs ys : List Nat, xs.Pairwise (· ≤ ·) ∧ ys.Pairwise (· ≤ ·) ∧ members xs ys ∧
      xs ≠ ys ∧ ¬ (∀ q : List Nat → Prop, q xs → q ys) := by
  refine ⟨⟨⟨fun _ _ e n => (e n).symm,fun _ _ _ h k n => (h n).trans (k n)⟩,
    fun _ _ => Iff.rfl⟩,[0],[0,0],by simp,by simp,?_,by simp,?_⟩
  · simp [members]
  · intro all
    have impossible := all (fun xs => xs.length = 1) rfl
    cases impossible

end Reference.Validity.LogicalCases
