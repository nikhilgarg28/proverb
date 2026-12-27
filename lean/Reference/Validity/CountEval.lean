import Reference.Types
import Reference.Validity.Stage

/-! The finite evaluation of `usize` source expressions used as const
arguments. The arithmetic specification uses unbounded natural numbers. -/
namespace Reference.Validity.CountEval
open Reference.Types

/-- The mathematical result before imposing the target range. Subtraction
below zero and division or remainder by zero have no unsigned result. -/
-- spec: const.eval ops.int.bits
def value : CountOp → Nat → Nat → Option Nat
  | .add, a, b => some (a + b)
  | .sub, a, b => if b ≤ a then some (a - b) else none
  | .mul, a, b => some (a * b)
  | .div, a, b => if b = 0 then none else some (a / b)
  | .rem, a, b => if b = 0 then none else some (a % b)
  | .shl, a, b => some (a * 2 ^ b)
  | .shr, a, b => some (a / 2 ^ b)
  | .band, a, b => some (a &&& b)
  | .bor, a, b => some (a ||| b)
  | .xor, a, b => some (a ^^^ b)

-- spec: const.eval ops.int.bits
def result (bits : Nat) (op : CountOp) (a b : Nat) : Count Nat :=
  match value op a b with
  | some n => if n < 2 ^ bits then .ok n else .error (some "P0207")
  | none => .error (some "P0207")

/-- The source evaluator produces the mathematical result exactly when it
exists and fits. In particular both shift operators admit large counts. -/
-- spec: const.eval ops.int.bits
theorem operation (bits : Nat) (op : CountOp) (a b : Nat) (ha : a < 2^bits) (hb : b < 2^bits) :
    countBinary bits op a b = result bits op a b := by
  cases op
  case add | mul => rfl
  case sub =>
    have fit := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
    by_cases h : b ≤ a <;> simp [countBinary, result, value, fit, h]
  case div =>
    have fit := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
    by_cases h : b = 0 <;> simp [countBinary, result, value, fit, h]
  case rem =>
    have fit := Nat.lt_of_le_of_lt (Nat.mod_le a b) ha
    by_cases h : b = 0 <;> simp [countBinary, result, value, fit, h]
  case shl =>
    by_cases zero : a = 0
    · simp [countBinary, result, value, zero]
    by_cases small : b < bits
    · simp [countBinary, result, value, countFits, zero, small, Nat.shiftLeft_eq]
    · have power : 2^bits ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
      have mul : 1 * 2^b ≤ a * 2^b := Nat.mul_le_mul_right _ (by omega)
      have tooBig : ¬ a * 2^b < 2^bits := by omega
      simp [countBinary, result, value, zero, small, tooBig]
  case shr =>
    have fit := Nat.lt_of_le_of_lt (Nat.div_le_self a (2^b)) ha
    by_cases small : b < bits
    · simp [countBinary, result, value, fit, small, Nat.shiftRight_eq_div_pow]
    · have bound : a < 2^b := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
      simp [countBinary, result, value, small, Nat.div_eq_of_lt bound]
  case band => simp [countBinary, result, value, Nat.and_lt_two_pow a hb]
  case bor => simp [countBinary, result, value, Nat.or_lt_two_pow ha hb]
  case xor => simp [countBinary, result, value, Nat.xor_lt_two_pow ha hb]

-- spec: const.eval
theorem bounded (bits : Nat) (op : CountOp) (a b n : Nat) (ok : result bits op a b = .ok n) :
    n < 2 ^ bits := by
  unfold result at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  assumption

/-- Independent finite evaluation trees. File and node indices select the
written expression. A named constant enters its declaring file, and an error
in its initializer is left for the declaration to report. -/
-- spec: const.eval types.arg.const
inductive Evaluation (w : World) : Nat → Nat → List String → Count Nat → Prop where
  | invalid : countInput w fi n busy = .error d → Evaluation w fi n busy (.error d)
  | numeral : countInput w fi n busy = .ok (.value v) →
      Evaluation w fi n busy (if v < 2^w.pointerBits then .ok v else .error (some "P0207"))
  | reference : countInput w fi n busy = .ok (.named key file node) →
      Evaluation w file node (key :: busy) r → Evaluation w fi n busy (r.mapError fun _ => none)
  | leftError : countInput w fi n busy = .ok (.binary op a b) →
      Evaluation w fi a busy (.error d) → Evaluation w fi n busy (.error d)
  | rightError : countInput w fi n busy = .ok (.binary op a b) →
      Evaluation w fi a busy (.ok x) → Evaluation w fi b busy (.error d) →
      Evaluation w fi n busy (.error (if d = some "P0200" ∧ (op = "<<" ∨ op = ">>") then none else d))
  | applyOp : countInput w fi n busy = .ok (.binary op a b) → countOperator op = some operator →
      Evaluation w fi a busy (.ok x) → Evaluation w fi b busy (.ok y) →
      Evaluation w fi n busy (result w.pointerBits operator x y)
  | unsupported : countInput w fi n busy = .ok (.binary op a b) → countOperator op = none →
      Evaluation w fi a busy (.ok x) → Evaluation w fi b busy (.ok y) → Evaluation w fi n busy (.error none)

-- spec: const.eval types.arg.const
theorem in_range {w : World} (h : Evaluation w fi n busy r) :
    ∀ v, r = .ok v → v < 2^w.pointerBits := by
  induction h with
  | invalid | leftError | rightError | unsupported => simp
  | numeral _ => split <;> simp_all
  | reference _ _ ih =>
    intro v ok
    apply ih v
    have same {x : Count Nat} : x.mapError (fun _ => (none : Option String)) = .ok v → x = .ok v := by
      cases x <;> simp [Except.mapError]
    exact same ok
  | applyOp _ _ _ _ _ _ => exact fun _ ok => bounded _ _ _ _ _ ok

-- spec: const.eval types.arg.const
theorem runs {w : World} (h : Evaluation w fi n busy r) : evalCount w fi n busy = some r := by
  induction h with
  | invalid input => rw [evalCount.eq_def, input]; rfl
  | numeral input => rw [evalCount.eq_def, input]; rfl
  | reference input _ ih => rw [evalCount.eq_def]; simp [input, ih]
  | leftError input _ ih => rw [evalCount.eq_def]; simp [input, ih]
  | rightError input _ _ left right =>
    rw [evalCount.eq_def]
    simp [input, left, right, countRightError]
  | applyOp input op a b left right =>
    rw [evalCount.eq_def]
    simp [input, left, right, op, operation _ _ _ _ (in_range a _ rfl) (in_range b _ rfl)]
  | unsupported input op _ _ left right =>
    rw [evalCount.eq_def]
    simp [input, left, right, op]

/-- Every completed execution has a finite derivation. The partial
fixpoint induction hypothesis refers only to completed child calls. -/
-- spec: const.eval types.arg.const
theorem derives (w : World) (fi n : Nat) (busy : List String) (r : Count Nat) :
    evalCount w fi n busy = some r → Evaluation w fi n busy r := by
  apply evalCount.partial_correctness w (Evaluation w)
  intro recurse justified file node stack answer step
  cases input : countInput w file node stack with
  | error d =>
    simp [input] at step
    exact step ▸ .invalid input
  | ok shape =>
    cases shape with
    | value v =>
      simp [input] at step
      exact step ▸ .numeral input
    | named key f child =>
      cases sub : recurse f child (key :: stack) with
      | none => simp [input, sub] at step
      | some res =>
        simp [input, sub] at step
        exact step ▸ .reference input (justified _ _ _ _ sub)
    | binary op a b =>
      cases left : recurse file a stack with
      | none => simp [input, left] at step
      | some arg =>
        have l := justified _ _ _ _ left
        cases arg with
        | error d =>
          simp [input, left] at step
          exact step ▸ .leftError input l
        | ok x =>
          cases right : recurse file b stack with
          | none => simp [input, left, right] at step
          | some arg =>
            have h := justified _ _ _ _ right
            cases arg with
            | error d =>
              simp [input, left, right, countRightError] at step
              exact step ▸ .rightError input l h
            | ok y =>
              cases known : countOperator op with
              | none =>
                simp [input, left, right, known] at step
                exact step ▸ .unsupported input known l h
              | some operator =>
                simp [input, left, right, known, operation _ _ _ _ (in_range l _ rfl) (in_range h _ rfl)] at step
                exact step ▸ .applyOp input known l h

/-- A successful value from the public reader exists exactly when a finite
source derivation gives that value. A resource boundary cannot certify it. -/
-- spec: const.eval types.arg.const
theorem checked (w : World) (fi n : Nat) (busy : List String) (v : Nat) :
    countValue w fi n busy = .ok v ↔ Evaluation w fi n busy (.ok v) := by
  unfold countValue
  constructor
  · intro ok
    cases e : evalCount w fi n busy with
    | none => simp [e] at ok
    | some r =>
      simp [e] at ok
      exact ok ▸ derives w fi n busy r e
  · intro h
    simp [runs h]

/-- Each diagnostic from the public evaluator has exactly the same code
in the finite evaluation judgment. -/
-- spec: const.eval types.arg.const
theorem diagnostic (w : World) (fi n : Nat) (busy : List String) (code : String) :
    countValue w fi n busy = .error (some code) ↔ Evaluation w fi n busy (.error (some code)) := by
  unfold countValue
  constructor
  · intro err
    cases e : evalCount w fi n busy with
    | none => simp [e] at err
    | some r =>
      simp [e] at err
      exact err ▸ derives w fi n busy r e
  · intro h
    simp [runs h]

end Reference.Validity.CountEval
