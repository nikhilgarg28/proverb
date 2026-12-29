import Reference.Validity.ViewLength

/-! Covering depends only on already resolved content terms. The
interpretation of a term as a number witnesses read semantics, and
does not participate in the syntactic test. None denotes a slice. -/
namespace Reference.Validity.PartCover
open BundleIndex
open BundleAlias (Length upper)
open ViewSnapshot

-- spec: core.check.element core.check.call.part core.check.alias
def Whole (n : Option Length) (a b : Term) :=
  ∃ k, n = some k ∧ a = .literal 0 ∧ b = upper k

-- spec: core.check.element core.check.call.part core.check.alias
def covers (n : Option Length) (a b : Term) : Bool :=
  n.any fun k => decide (a = .literal 0 ∧ b = upper k)

-- spec: core.check.element core.check.call.part core.check.alias
theorem covering (n : Option Length) (a b : Term) :
    covers n a b = true ↔ Whole n a b := by
  cases n <;> simp [Whole,covers]

-- spec: core.check.element core.check.call.part core.check.alias
theorem alias (e : Env) (n : Option Length) (i j : Nat) :
    covers n (e i) (e j) = BundleAlias.covers e n i j ∧
    (Whole n (e i) (e j) ↔ BundleAlias.Covers e n i j) := ⟨rfl,Iff.rfl⟩

-- spec: core.check.element core.check.call.part
structure Values (w : Nat) where
  parameters : ViewLength.Parameters w
  others : Nat → Fin (2^w)

-- spec: core.check.element core.check.call.part
def value (e : Values w) : Term → Nat
  | .literal n => n
  | .parameter i => (e.parameters i).val
  | .other i => (e.others i).val

-- spec: core.check.element core.check.call.part
theorem size_term (e : Values w) (n : Length) :
    value e (upper n) = ViewLength.bound e.parameters n := by cases n <;> rfl

-- spec: core.check.element core.check.call.part
def Shaped (e : Values w) (n : Option Length) (s : Snap w A) :=
  ∀ k, n = some k → s.items.length = ViewLength.bound e.parameters k

-- spec: core.check.element core.check.call.part
theorem meaning (e : Values w) {n : Option Length} {s : Snap w A} {a b : Term}
    (shape : Shaped e n s) (h : Whole n a b) :
    value e a = 0 ∧ value e b = (size s).val ∧
    ViewRange.range s ⟨value e a,value e b⟩ = .ok s := by
  obtain ⟨k,rfl,rfl,rfl⟩ := h
  rw [size_term,← shape k rfl]
  exact ⟨rfl,rfl,ViewRange.whole s⟩

-- spec: core.check.element core.check.call.part types.slice
theorem unchanged (e : Values w) {n : Option Length} {s t : Snap w A}
    {a b : Term} {writes : List (List A)} (shape : Shaped e n s)
    (h : Whole n a b) (changes : History s writes t) :
    Shaped e n t ∧ ViewRange.range t ⟨value e a,value e b⟩ = .ok t := by
  have keep : Shaped e n t := fun k eq =>
    (congrArg Fin.val (stable changes).1).trans (shape k eq)
  exact ⟨keep,(meaning e keep h).2.2⟩

-- spec: core.check.element core.check.call.part
theorem intensional (e : Values w) (k : Nat) :
    let n := (e.others k).val
    value e (.other k) = value e (.literal n) ∧
    covers (some (.literal n)) (.literal 0) (.other k) = false ∧
    covers (some (.literal n)) (.literal 0) (.literal n) = true ∧
    covers none (.literal 0) (.literal n) = false := by
  intro n
  exact ⟨rfl,rfl,by simp [covers,upper],rfl⟩

end Reference.Validity.PartCover
