import Reference.Validity.Arithmetic
import Proverb.CoreSpec.Run

/-! From mathematical integer operations to actual Chapter 13 interpreter
steps. The inputs are the already evaluated operand cells. The prover has
to supply the range premise only in proved mode. -/
namespace Reference.Validity.Integer
open Proverb.CoreSpec Proverb.CoreSpec.Run

/-- The mathematical result is independent of the width and mode. -/
-- spec: core.check.prim core.dyn.steps
inductive Calculation : (OpMode → Intrinsic) → List (List Cell) → Int → Prop where
  | add : Calculation (.arith .add) [[.int x], [.int y]] (x + y)
  | sub : Calculation (.arith .sub) [[.int x], [.int y]] (x - y)
  | mul : Calculation (.arith .mul) [[.int x], [.int y]] (x * y)
  | neg : Calculation .neg [[.int x]] (-x)
  | convert : Calculation .convert [[.int x]] x

-- spec: core.check.prim core.dyn.steps
def destination (w : Nat) (s size : Bool) : OpMode → Kernel.Ty
  | .overflowing => .tuple [.int w s size, .bool]
  | _ => .int w s size

/-- This relation specifies both the exact cell layout and the value.
The flag compares mathematical and returned values, independently of the
implementation's range test. -/
-- spec: core.check.prim core.dyn.steps
inductive Cells (s : Bool) (w : Nat) (x : Int) : OpMode → List Cell → Prop where
  | exact : InRange s w x → Cells s w x .proved [.int x]
  | wrapped : Represents s w x y → Cells s w x .wrapping [.int y]
  | pair {flag : Bool} : Represents s w x y → (flag = true ↔ y ≠ x) →
      Cells s w x .overflowing [.int y, .bool flag]

variable {op : OpMode → Intrinsic} {args : List (List Cell)} {x : Int}
  {s : Bool} {w : Nat}

/-- This is an equation for the existing interpreter. Each arithmetic
case calls the primitive selected by its intrinsic on the original cells. -/
-- spec: core.dyn.steps
private theorem dispatch (hcalc : Calculation op args x) (mode : OpMode)
    (w : Nat) (s size : Bool) (ins : List Kernel.Ty) :
    prim (op mode) (destination w s size mode) ins args =
      (do
        let value ← ofPrim (Prim.byMode (mode.mode false) w s x)
        if mode = .overflowing then
          pure (value ++ (← ofPrim (Prim.byMode .flag w s x)))
        else pure value) := by
  cases hcalc <;> cases mode <;> rfl

-- spec: core.check.prim core.dyn.steps
private theorem different (hw : 0 < w) (x y : Int) (h : Represents s w x y) :
    (!Prim.fits w s x) = true ↔ y ≠ x := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, fitsRange]
  exact not_congr ⟨fun fit => ((wrap_iff w hw s x y).mpr h).symm.trans
    (wrap_preserves w hw s x fit), fun eq => eq ▸ h.1⟩

/-- Every permitted step is executed and leaves all heap fields unchanged,
including fuel. The primitive evaluator is called directly, with no wrapper. -/
-- spec: core.check.prim core.dyn.steps
theorem executes (hcalc : Calculation op args x) (hw : 0 < w)
    (size : Bool) (ins : List Kernel.Ty) (heap : Heap) {mode cells}
    (step : Cells s w x mode cells) :
    prim (op mode) (destination w s size mode) ins args heap = .ok (cells, heap) := by
  rw [dispatch hcalc]
  cases step with
  | exact fit =>
    have h : Prim.byMode .proved w s x = .int x := by
      simp [Prim.byMode, (fitsRange ..).mpr fit]
      <;> rfl
    simp only [OpMode.mode, h]
    rfl
  | wrapped rep =>
    simp only [OpMode.mode, (wrapping w hw s x _).mpr rep]
    rfl
  | pair rep flag =>
    have b := Bool.eq_iff_iff.mpr ((different hw _ _ rep).trans flag.symm)
    have eq := (wrapping w hw s x _).mpr rep
    have f : Prim.byMode .flag w s x = .bool (!Prim.fits w s x) := rfl
    simp only [OpMode.mode, Bool.false_eq_true, ↓reduceIte, eq, f, b]
    rfl

-- spec: core.check.prim core.dyn.steps
theorem inhabited (hw : 0 < w) (mode : OpMode) (ok : mode = .proved → InRange s w x) :
    ∃ cells, Cells s w x mode cells := by
  have h := (wrap_iff w hw s x _).mp rfl
  cases mode with
  | proved => exact ⟨_, .exact (ok rfl)⟩
  | wrapping => exact ⟨_, .wrapped h⟩
  | overflowing => exact ⟨_, .pair h (different hw _ _ h)⟩

/-- Exact outcome on the admitted domain. In particular, an abort, stuck
state, exhausted fuel, extra result or changed heap cannot satisfy the RHS. -/
-- spec: core.check.prim core.dyn.steps
theorem execution_iff (hcalc : Calculation op args x) (hw : 0 < w)
    (mode : OpMode) (ok : mode = .proved → InRange s w x)
    (size : Bool) (ins : List Kernel.Ty) (heap : Heap) (out : Except Stop (List Cell × Heap)) :
    prim (op mode) (destination w s size mode) ins args heap = out ↔
      ∃ cells, Cells s w x mode cells ∧ out = .ok (cells, heap) := by
  constructor
  · rintro rfl
    obtain ⟨_, step⟩ := inhabited hw mode ok
    exact ⟨_, step, executes hcalc hw size ins heap step⟩
  · rintro ⟨_, step, rfl⟩
    exact executes hcalc hw size ins heap step

/-- The input modes and types are supplied by the checker. A comparison
of characters observes their Unicode scalar numbers. -/
-- spec: core.check.prim core.dyn.steps
inductive Operands : List (List Cell) → Int → Int → Prop where
  | ints : Operands [[.int a], [.int b]] a b
  | chars : Operands [[.char a], [.char b]] a b

-- spec: core.check.prim core.dyn.steps
theorem comparison {a b : Int} (h : Operands args a b) (cmp : CmpOp)
    (ins : List Kernel.Ty) (heap : Heap) (out : Except Stop (List Cell × Heap)) :
    prim (.cmp cmp) .bool ins args heap = out ↔
      ∃ bit, (bit = true ↔ Holds a b cmp) ∧ out = .ok ([.bool bit], heap) := by
  have step : prim (.cmp cmp) .bool ins args heap = .ok ([.bool (Prim.cmp cmp a b)], heap) := by
    cases h <;> rfl
  rw [step, ← compare]
  constructor
  · rintro rfl; exact ⟨_, Iff.rfl, rfl⟩
  · rintro ⟨bit, yes, rfl⟩
    rw [Bool.eq_iff_iff.mpr yes]

/-- Carry the Boolean operations specified by the prelude through the
interpreter's numerical encoding of comparisons. -/
-- spec: core.check.prim core.dyn.steps
inductive Boolean : Intrinsic → List (List Cell) → Bool → Prop where
  | neg : Boolean .not [[.bool lhs]] (!lhs)
  | and : Boolean (.arith .and .wrapping) [[.bool lhs], [.bool rhs]] (lhs && rhs)
  | or : Boolean (.arith .or .wrapping) [[.bool lhs], [.bool rhs]] (lhs || rhs)
  | xor : Boolean (.arith .xor .wrapping) [[.bool lhs], [.bool rhs]] (Bool.xor lhs rhs)
  | eq : Boolean (.cmp .eq) [[.bool lhs], [.bool rhs]] (!(Bool.xor lhs rhs))
  | ne : Boolean (.cmp .ne) [[.bool lhs], [.bool rhs]] (Bool.xor lhs rhs)
  | lt : Boolean (.cmp .lt) [[.bool lhs], [.bool rhs]] (!lhs && rhs)
  | le : Boolean (.cmp .le) [[.bool lhs], [.bool rhs]] (!lhs || rhs)
  | gt : Boolean (.cmp .gt) [[.bool lhs], [.bool rhs]] (!rhs && lhs)
  | ge : Boolean (.cmp .ge) [[.bool lhs], [.bool rhs]] (!rhs || lhs)

-- spec: core.check.prim core.dyn.steps
theorem boolean_result {i : Intrinsic} {b : Bool} (h : Boolean i args b)
    (ins : List Kernel.Ty) (heap : Heap) :
    prim i .bool ins args heap = .ok ([.bool b], heap) := by
  cases h <;> first | rfl | (rename_i x y; cases x <;> cases y <;> rfl)

/-- Both results follow from the operand types and the single source
obligation. Neither result needs an additional range premise. -/
-- spec: core.check.prim core.dyn.steps ops.int.div ops.by.prop
theorem division {w : Nat} {s : Bool} {a b : Int}
    (ha : InRange s w a) (hb : InRange s w b) (admit : DivFact s w a b)
    (size : Bool) (ins : List Kernel.Ty) (heap : Heap) :
    prim (.arith .div .proved) (.int w s size) ins [[.int a], [.int b]] heap =
      .ok ([.int (a.tdiv b)], heap) ∧
    prim (.arith .rem .proved) (.int w s size) ins [[.int a], [.int b]] heap =
      .ok ([.int (a.tmod b)], heap) := by
  have step (operation : ArithOp) (value : Int)
      (h : Prim.arith operation .proved w s a b = .int value) :
      prim (.arith operation .proved) (.int w s size) ins [[.int a], [.int b]] heap =
        .ok ([.int value], heap) := by
    have dispatch : prim (.arith operation .proved) (.int w s size) ins [[.int a], [.int b]] =
        (ofPrim (Prim.arith operation .proved w s a b) >>= fun v => pure v) := by
      cases operation <;> rfl
    rw [dispatch, h]
    rfl
  obtain ⟨d, m⟩ := divRem ha hb admit
  exact ⟨step _ _ d, step _ _ m⟩

/-- On the proved path every admitted calculation returns its mathematical
result. This is an observation about results, independent of how the
caller supplied fit or which instructions a backend emits. -/
-- spec: ops.no-test ops.split
theorem proved_result (hcalc : Calculation op args x) (hw : 0 < w) (fit : InRange s w x)
    (size : Bool) (ins : List Kernel.Ty) (heap : Heap) :
    prim (op .proved) (.int w s size) ins args heap = .ok ([.int x], heap) :=
  executes hcalc hw size ins heap (.exact fit)

/-- A value already in the destination range is unchanged in either
single-result mode. The signature determines which mode can be used. -/
-- spec: ops.as.value ops.no-test ops.int.convert
theorem cast_value {fromWidth : Nat} {fromSigned : Bool}
    (hw : 0 < w) (fit : InRange s w x)
    (sourceSize destSize : Bool) (heap : Heap) :
    let run := fun m => prim (.convert m) (.int w s destSize) [.int fromWidth fromSigned sourceSize]
        [[.int x]] heap
    run .proved = .ok ([.int x], heap) ∧ run .wrapping = .ok ([.int x], heap) :=
  ⟨proved_result .convert hw fit _ _ _,
   executes .convert hw destSize [.int fromWidth fromSigned sourceSize] heap
     (.wrapped (s := s) ⟨fit, rfl⟩)⟩

-- spec: ops.as.value
theorem char_code (scalar : Nat) (heap : Heap) :
    prim .charCode (.int 32 false false) [.char] [[.char scalar]] heap =
      .ok ([.int scalar], heap) := rfl

end Reference.Validity.Integer
