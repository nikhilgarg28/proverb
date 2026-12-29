import Reference.Validity.CheckedDerive
import Reference.Validity.StructuralLibrary

/-! Component comparisons at both levels of runtime equality. In
particular a PartialEq implementation can compare non-reflexive values.
Nothing in the execution of equality requires the stronger Eq law. -/
namespace Reference.Validity.Equality
open Reference.Validity.Equivalence EquivalenceLibrary Structural StructuralLibrary CheckedDerive

-- spec: gen.std.equality gen.std
inductive Grade where
  | partialEq | eq

variable {R S M X Y Z : Type} (v : View R S M) (w : View X Y Z)

-- spec: gen.std.equality gen.std
def Needs : Grade → Prop
  | .partialEq => Partial v
  | .eq => Parent v

-- spec: gen.std.equality gen.std
theorem method (l : Grade) (ok : Needs v l) : Agrees v := by
  cases l with
  | partialEq => exact ok.2
  | eq => exact ok.contract

-- spec: gen.std.equality gen.std
theorem inherited (ok : Needs v .eq) : Needs v .partialEq :=
  ⟨ok.relation.toPartialLaws,ok.contract⟩

-- spec: gen.std.equality gen.std.logical.laws
theorem elements_partial (h : PartialLaws v.rel) : PartialLaws (Elements v.rel) := by
  constructor
  · intro xs ys xy
    induction xy with
    | nil => exact .nil
    | cons ab _ ih => exact .cons (h.symm _ _ ab) ih
  · intro xs ys zs xy yz
    induction xy generalizing zs with
    | nil => exact yz
    | cons ab _ ih =>
      cases yz with
      | cons bc tail => exact .cons (h.trans _ _ _ ab bc) (ih _ tail)

-- spec: gen.std.equality
theorem sequence_needs (l : Grade) (bound : Nat → Prop) (ok : Needs v l) :
    Needs (sequence v bound) l := by
  cases l with
  | partialEq => exact ⟨elements_partial v ok.1,fun a b => components v ok.2 a.val b.val⟩
  | eq => exact sequence_parent v ok bound

-- spec: gen.std.equality
def optional : View (Option R) (Option S) (Option M) :=
  ⟨Option.map v.snap,Option.map v.model,(option ⟨M,v.rel⟩).rel,fun
    | none,none => true
    | some x,some y => v.eq x y
    | _,_ => false⟩

-- spec: gen.std.equality
def outcome : View (Sum R X) (Sum S Y) (Sum M Z) :=
  ⟨Sum.map v.snap w.snap,Sum.map v.model w.model,(result ⟨M,v.rel⟩ ⟨Z,w.rel⟩).rel,fun
    | .inl x,.inl y => v.eq x y
    | .inr x,.inr y => w.eq x y
    | _,_ => false⟩

-- spec: gen.std.equality gen.std.logical.laws
theorem optional_partial (h : Partial v) : Partial (optional v) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a b
    cases a <;> cases b <;> simp [optional, option]
    exact h.1.symm _ _
  · intro a b c
    cases a <;> cases b <;> cases c <;> simp [optional,option]
    exact h.1.trans _ _ _
  · intro a b
    cases a <;> cases b <;> simp [optional,option]
    exact h.2 _ _

-- spec: gen.std.equality gen.std.logical.laws
theorem outcome_partial (h : Partial v) (k : Partial w) : Partial (outcome v w) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a b
    cases a <;> cases b <;> simp [outcome,result]
    · exact h.1.symm _ _
    · exact k.1.symm _ _
  · intro a b c
    cases a <;> cases b <;> cases c <;> simp [outcome,result]
    · exact h.1.trans _ _ _
    · exact k.1.trans _ _ _
  · intro a b
    cases a <;> cases b <;> simp [outcome,result]
    · exact h.2 _ _
    · exact k.2 _ _

-- spec: gen.std.equality gen.std.logical.refl
theorem optional_needs (l : Grade) (h : Needs v l) : Needs (optional v) l := by
  cases l with
  | partialEq => exact optional_partial v h
  | eq =>
    have p := optional_partial v (inherited v h)
    refine ⟨⟨p.1,?_⟩,p.2⟩
    intro a
    cases a with
    | none => exact True.intro
    | some x => exact h.relation.refl x

-- spec: gen.std.equality gen.std.logical.refl
theorem outcome_needs (l : Grade) (h : Needs v l) (k : Needs w l) : Needs (outcome v w) l := by
  cases l with
  | partialEq => exact outcome_partial v w h k
  | eq =>
    have p := outcome_partial v w (inherited v h) (inherited w k)
    refine ⟨⟨p.1,?_⟩,p.2⟩
    intro a
    cases a with
    | inl x => exact h.relation.refl x
    | inr y => exact k.relation.refl y

-- spec: gen.std.equality
theorem variants (a b : R) (x y : X) :
    (optional v).eq none none = true ∧
    (optional v).eq (some a) none = false ∧ (optional v).eq none (some b) = false ∧
    (optional v).eq (some a) (some b) = v.eq a b ∧
    (outcome v w).eq (.inl a) (.inr y) = false ∧ (outcome v w).eq (.inr x) (.inl b) = false ∧
    (outcome v w).eq (.inl a) (.inl b) = v.eq a b ∧
    (outcome v w).eq (.inr x) (.inr y) = w.eq x y :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {n : Nat} {A B C : Fin n → Type} (parts : ∀ i, View (A i) (B i) (C i))

-- spec: gen.std.equality gen.std.tuple-impl
theorem tuple_needs (l : Grade) (h : ∀ i, Needs (parts i) l) : Needs (product parts) l := by
  cases l with
  | partialEq =>
    exact ⟨⟨fun _ _ p i => (h i).1.symm _ _ (p i),
      fun _ _ _ p q i => (h i).1.trans _ _ _ (p i) (q i)⟩,
      fieldwise parts (fun i => (h i).2)⟩
  | eq => exact product_parent parts h

end Reference.Validity.Equality
