import Reference.Validity.BundleAlias
import Reference.Validity.ViewRange
import Reference.Validity.ViewText

/-! Core length observation. Const evaluation has turned a closed
array length into a literal. A parameter still has its identity, with
its numerical interpretation supplied by the current instantiation. -/
namespace Reference.Validity.ViewLength
open ViewOrigin ViewSnapshot
open BundleAlias (Length)

-- spec: core.check.len
abbrev Parameters (w : Nat) := Nat → Fin (2^w)

variable {w : Nat} {A : Type}

-- spec: core.check.len
def bound (env : Parameters w) : Length → Nat
  | .literal n => n
  | .parameter i => (env i).val

-- spec: core.check.len
inductive Input (w : Nat) (A : Type) where
  | array (n : Length)
  | slice (src : Source) (s : Snap w A)
  | text (src : Source) (s : ViewText.Text w)

-- spec: core.check.len
inductive Observes (env : Parameters w) : Input w A → Fin (2^w) → Prop where
  | fixed (h : v.val = bound env n) : Observes env (.array n) v
  | slice (p : Place .slice src a) (h : v.val = s.items.length) :
      Observes env (.slice src s) v
  | text (p : Place .text src a) (h : v.val = (ViewText.model s).length) :
      Observes env (.text src s) v

-- spec: core.check.len
def observe (env : Parameters w) : Input w A → Except Unit (Fin (2^w))
  | .array n =>
    if h : bound env n < 2^w then .ok ⟨bound env n,h⟩ else .error ()
  | .slice src s => do
    let _ ← run .slice src .len
    .ok (size s)
  | .text src s => do
    let _ ← run .text src .len
    .ok (size s.bytes.content)

-- spec: core.check.len
theorem observed (env : Parameters w) (i : Input w A) (v : Fin (2^w)) :
    observe env i = .ok v ↔ Observes env i v := by
  constructor
  · cases i with
    | array n =>
      rw [observe]
      split <;> intro e <;> cases e
      exact .fixed rfl
    | slice src s =>
      simp only [observe,bind_ok,used,Except.ok.injEq]
      rintro ⟨_,⟨p,_⟩,rfl⟩; exact .slice p rfl
    | text src s =>
      simp only [observe,bind_ok,used,Except.ok.injEq]
      rintro ⟨_,⟨p,_⟩,rfl⟩; exact .text p rfl
  · intro h
    cases h with
    | fixed eq =>
      rw [observe]
      split
      · apply congrArg Except.ok; exact Fin.ext eq.symm
      · have f := v.isLt; rw [eq] at f; contradiction
    | slice p e | text p e =>
      simp only [observe,bind_ok,used,Except.ok.injEq]
      exact ⟨_,⟨p,.size⟩,Fin.ext e.symm⟩

-- spec: core.check.len
def stage (env : Parameters w) (A : Type) : Stage (Input w A) (Fin (2^w)) Unit :=
  Stage.ofDecision (observe env) (Observes env) (observed env)

-- spec: core.check.len
theorem array (env : Parameters w) (i : Nat) (n : Fin (2^w)) :
    observe (A := A) env (.array (.parameter i)) = .ok (env i) ∧
    observe (A := A) env (.array (.literal n.val)) = .ok n :=
  ⟨(observed ..).mpr (.fixed rfl),(observed ..).mpr (.fixed rfl)⟩

-- spec: types.slice core.ctx.unsized core.check.len
theorem borrow (env : Parameters w) (s : Snap w A) (m : Access) :
    observe env (.slice (.parameter m) s) = .ok (size s) ∧
    observe env (.slice (.hold m) s) = .ok (size s) ∧
    observe env (.slice .staticGet s) = .ok (size s) :=
  ⟨(observed ..).mpr (.slice .param rfl),(observed ..).mpr (.slice .hold rfl),
    (observed ..).mpr (.slice .staticGet rfl)⟩

-- spec: text.str core.ctx.unsized core.check.len
theorem text (env : Parameters w) (s : ViewText.Text w) (m : Access) :
    observe (A := UInt8) env (.text (.parameter m) s) = .ok (size s.bytes.content) ∧
    observe (A := UInt8) env (.text (.hold m) s) = .ok (size s.bytes.content) ∧
    observe (A := UInt8) env (.text .staticGet s) = .ok (size s.bytes.content) :=
  ⟨(observed ..).mpr (.text .param rfl),(observed ..).mpr (.text .hold rfl),
    (observed ..).mpr (.text .staticGet rfl)⟩

-- spec: types.slice core.ctx.unsized core.check.len
theorem interval (env : Parameters w) {s t : Snap w A} {r : ViewRange.Span}
    (h : ViewRange.range s r = .ok t) (m : Access) :
    ∃ v, observe env (.slice (.interval m) t) = .ok v ∧
      v.val + r.lo = r.hi ∧ v.val ≤ r.hi ∧ r.hi < 2^w :=
  ⟨size t,(observed ..).mpr (.slice .interval rfl),ViewRange.length h⟩

end Reference.Validity.ViewLength
