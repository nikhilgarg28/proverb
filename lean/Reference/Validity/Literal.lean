import Reference.Validity.Constant
import Reference.Validity.Integer
import Proverb.CoreSpec.Run

/-! From an already resolved literal to the expected Core annotation.
These theorems compare the two real checkers via independent range and
operator conditions. They leave the correctness of lowering separate. -/
namespace Reference.Validity.Literal
open Proverb.CoreSpec Reference.Validity.Integer Reference.Types

variable {name : String} {w word : Nat} {s : Bool}

-- spec: core.syntax.types types.primitive
def wordSized (name : String) : Bool := name == "isize" || name == "usize"

-- spec: core.syntax.types types.primitive core.check.literal
theorem annotation (target : word = 32 ∨ word = 64) (h : Format word name s w) (x : Int) :
    Constant.Resolved word (.int x w s (wordSized name)) ∧ 0 < w := by
  cases h <;> constructor
  all_goals first
    | exact .sized target
    | exact .fixed (by decide)
    | omega

-- spec: types.literal.range core.check.literal
theorem fits {Tm LT : Type} {x : Int} {z : Bool} {T : CTy Tm LT} (hw : 0 < w) :
    ConstOk (.int x w s z) T ↔ InRange s w x ∧ T = .int w s z := by
  constructor
  · intro ok
    cases ok with
    | signed _ lo hi | unsigned lo hi => exact ⟨⟨lo, hi⟩, rfl⟩
  · rintro ⟨range, rfl⟩
    cases s
    · exact .unsigned range.1 range.2
    · exact .signed hw range.1 range.2

-- spec: core.check.literal core.syntax.types
def input (target : word = 32 ∨ word = 64) (h : Format word name s w) (m : Nat) (neg : Bool) :
    {c // Constant.Resolved word c} :=
  ⟨.int (value m neg) w s (wordSized name), (annotation target h _).1⟩

-- spec: core.check.literal core.syntax.types
theorem cells (target : word = 32 ∨ word = 64) (h : Format word name s w) (m : Nat) (neg : Bool) :
    Run.constCells (input target h m neg).val = [.int (value m neg)] := rfl

variable {Tm LT : Type} [DecidableEq Tm] [DecidableEq LT]
    (K : Logic Tm LT) (D : Decls Tm LT) (O : Oracle Tm LT) (S : State Tm LT) (g : Gen Tm LT)

/-- The source operator condition must survive the comparison. For
unsigned minus zero, the payload alone would permit the Core constant. -/
-- spec: types.literal.range core.check.literal ops.int.neg
theorem source (target : D.usize = 32 ∨ D.usize = 64) (h : Format D.usize name s w)
    (m : Nat) (neg : Bool) :
    let i := input target h m neg
    literalFits name m neg D.usize = true ↔
      (neg = true → s = true) ∧
      Constant.check K D O S g i = .ok ((.int w s (wordSized name), K.const i.val, S), g) := by
  have hw := (annotation target h 0).2
  simp [Integer.accepts h, Constant.accepts, Constant.Valid, input, fits hw]

-- spec: types.literal.range core.check.literal ops.int.neg
theorem range_error (target : D.usize = 32 ∨ D.usize = 64) (h : Format D.usize name s w)
    (m : Nat) (neg : Bool) :
    literalRangeError name m neg D.usize = true ↔
      (neg = true → s = true) ∧
      Constant.check K D O S g (input target h m neg) = .error "core.check.literal" := by
  have hw := (annotation target h 0).2
  simp [Integer.rangeError h, Constant.errors, Constant.Reason, input, fits hw]

end Reference.Validity.Literal
