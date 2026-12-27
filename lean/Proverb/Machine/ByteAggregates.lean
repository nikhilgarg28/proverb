import Proverb.Machine.ByteSequences

/-!
# Building the readers of `bytes.value`

A derive composes readers of the fields, then checks propositions in
declaration order. The value of a checked record carries their proofs.
Each variant can have its own type of payload. Only the selected reader
is run, and that reader need not consume padding.
-/

namespace Proverb.Machine.ByteAggregates

open ByteSequences (part)

variable {A B : Type}

/-- A rule on a representable type. The propositions give the meaning of
the generated check, separately from its implementation. -/
structure Rule (A : Type) where
  valid : List AByte → Prop
  read : List AByte → Option A
  correct : ∀ b, valid b ↔ ∃ x, read b = some x

theorem Rule.reads_one (r : Rule A) {b : List AByte} {x y : A}
    (hx : r.read b = some x) (hy : r.read b = some y) : x = y :=
  Option.some.inj (hx.symm.trans hy)

theorem Rule.check (r : Rule A) (b : List AByte) :
    (r.read b).isSome = true ↔ r.valid b := by
  rw [r.correct]
  cases r.read b <;> simp

/-- Restrict the input length before projecting fields. A slice can
use the bounded stride predicate in place of a fixed width. -/
def Rule.fits (r : Rule A) (p : Nat → Prop) [DecidablePred p] : Rule A where
  valid b := p b.length ∧ r.valid b
  read b := if p b.length then r.read b else none
  correct b := by by_cases h : p b.length <;> simp [h, r.correct]

def unit : Rule Unit where
  valid b := b = []
  read b := if b.isEmpty then some () else none
  correct b := by cases b <;> simp

def Rule.field (r : Rule A) (offset size : Nat) : Rule A where
  valid b := r.valid (part b offset size)
  read b := r.read (part b offset size)
  correct _ := r.correct _

/-- Both arguments see the original representation. Each field reader
projects its own part. There is no test for a gap between those parts. -/
def pair (a : Rule A) (b : Rule B) : Rule (A × B) where
  valid bs := a.valid bs ∧ b.valid bs
  read bs := do
    let x ← a.read bs
    let y ← b.read bs
    return (x, y)
  correct bs := by
    rw [a.correct, b.correct]
    cases a.read bs <;> cases b.read bs <;> simp

/-- A test runs on values already read. A later test receives the proofs
of all preceding tests as part of its input. -/
def Rule.guard (r : Rule A) (p : A → Prop) (test : A → Bool)
    (sound : ∀ x, test x = true ↔ p x) : Rule {x : A // p x} where
  valid b := ∃ x, r.read b = some x ∧ p x
  read b := do
    let x ← r.read b
    if h : test x then some ⟨x, (sound x).mp h⟩ else none
  correct b := by
    cases r.read b with
    | none => simp
    | some x =>
      by_cases h : test x = true
      · simp [h, (sound x).mp h]
      · simp [h, mt (sound x).mpr h]

/-- The tag reader rejects unassigned bit patterns. The payload rules
include the offset of the payload union in their field projections. -/
def tagged (tag : Rule A) {payload : A → Type} (variant : ∀ i, Rule (payload i)) :
    Rule (Sigma payload) where
  valid b := ∃ i, tag.read b = some i ∧ (variant i).valid b
  read b := do
    let i ← tag.read b
    let x ← (variant i).read b
    return ⟨i, x⟩
  correct b := by
    cases tag.read b with
    | none => simp
    | some i =>
      simp only [Option.bind_some, pure, Option.bind_eq_bind, Option.some.injEq, exists_eq_left']
      rw [(variant i).correct]
      cases (variant i).read b <;> simp

namespace Tests

def impossible := unit.guard (fun _ => False) (fun _ => false) (by simp)

/-- A field with an impossible proof takes zero bytes. Its caller still
checks it, at any offset in the outer record. -/
theorem guard_without_bytes (a : Rule A) (off : Nat) (bs : List AByte) :
    ¬(pair a (impossible.field off 0)).valid bs := by
  simp [pair, Rule.field, impossible, Rule.guard]

def payload : Bool → Type
  | false => Unit
  | true => {_x : Unit // False}

def variants : ∀ i, Rule (payload i)
  | false => unit.field 1 0
  | true => impossible.field 1 0

theorem guard_in_a_variant (tag : Rule Bool) (bs : List AByte)
    (h : tag.read bs = some true) :
    ¬(tagged tag variants).valid bs := by
  simp [tagged, h, variants, Rule.field, impossible, Rule.guard]

theorem other_variant (tag : Rule Bool) (bs : List AByte)
    (h : tag.read bs = some false) :
    (tagged tag variants).valid bs := by
  simp [tagged, h, variants, Rule.field, unit, part]

end Tests
end Proverb.Machine.ByteAggregates
