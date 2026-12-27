import Reference.Validity.Formula
import Reference.Validity.Obligation
import Reference.Validity.Shift

/-! From named snapshots through the actual Core bound generator to
the typed arithmetic and interpreter theorems. -/
namespace Reference.Validity.Formula
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Run
open Reference.Validity.Integer

/-- Names refer to the same values as the evaluated operand cells. -/
-- spec: core.check.prim ops.by.prop
inductive Input (σ : Env) (w : Nat) (a : String) : Bool → Int → Prop where
  | unsigned : σ a = some (.unsigned w n) → Input σ w a false n
  | signed : σ a = some (.signed w x) → Input σ w a true x

-- spec: core.check.prim ops.by.prop
inductive Aligned (σ : Env) (w : Nat) (s : Bool) :
    List String → List (List Cell) → Prop where
  | nil : Aligned σ w s [] []
  | cons {names : List String} {args : List (List Cell)} : Input σ w a s x → Aligned σ w s names args →
      Aligned σ w s (a :: names) ([.int x] :: args)

variable {σ : Env} {w d : Nat} {s t : Bool} {x y : Int} {n : Nat}
    {a b : String} {term : KTm} {op : OpMode → Intrinsic}
    {args : List (List Cell)} {names : List String} {P : Prop}

-- spec: core.check.prim ops.by.prop
private theorem signedRange (h : Z σ term x) (w : Nat) :
    Denotes σ (signedFits w term) (-(2 ^ (w - 1)) ≤ x ∧ x < 2 ^ (w - 1)) :=
  .and (.ile (integer _ _) h) (.ilt h (integer _ _))

-- spec: core.check.prim ops.by.prop
private theorem upper (h : N σ term n) (w : Nat) :
    Denotes σ (natLt term (.nat (2 ^ w))) ((n : Int) < 2 ^ w) := by
  have cast : (2 : Int) ^ w = ↑((2 : Nat) ^ w) := (Int.natCast_pow ..).symm
  rw [cast, Int.ofNat_lt]
  exact .le (.succ h) .lit

-- spec: core.check.prim ops.by.prop
def Generated (σ : Env) (bound : Option KTm) (P : Prop) : Prop :=
  ∃ t, bound = some t ∧ Denotes σ t P

-- spec: core.check.prim ops.by.prop
theorem generated_iff {bound : Option KTm} (h : Generated σ bound P) :
    Holds σ bound ↔ P := by
  obtain ⟨_, rfl, d⟩ := h
  exact holds_iff d

-- spec: core.check.prim ops.by.prop
def parameters (w : Nat) (s size : Bool) (names : List String) : List (String × Kernel.Ty) :=
  names.map fun name => (name, .int w s size)

/-- Every arithmetic row in Owes generates a formula on the named
operands. In particular the unsigned lower bound for subtraction uses
the original operands, before truncated subtraction can lose information. -/
-- spec: core.check.prim ops.by.prop
theorem generated_arithmetic (h : Owes w s op args x P)
    (env : Aligned σ w s names args) (size : Bool) :
    Generated σ (primBound (op .proved) (parameters w s size names) (.int w s size)) P := by
  cases h with
  | neg =>
    cases env
    rename_i left tail
    cases tail
    cases left
    rename_i ha
    exact ⟨_, rfl, .not (.eqZ (read_int ha) (integer _ _))⟩
  | uadd _ha _hb | usub _ha _hb | umul _ha _hb =>
    cases env
    rename_i left tail
    cases tail
    rename_i right rest
    cases rest
    cases left
    rename_i ha
    cases right
    rename_i hb
    simp only [parameters, List.map_cons, List.map_nil, primBound, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    first
    | rw [← Int.natCast_add]; exact upper (.add (read_nat ha) (read_nat hb)) w
    | rw [Int.ofNat_le]; exact .le (read_nat hb) (read_nat ha)
    | rw [← Int.natCast_mul]; exact upper (.mul (read_nat ha) (read_nat hb)) w
  | iadd | isub | imul =>
    cases env
    rename_i left tail
    cases tail
    rename_i right rest
    cases rest
    cases left
    rename_i ha
    cases right
    rename_i hb
    simp only [parameters, List.map_cons, List.map_nil, primBound, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    first
    | exact signedRange (.add (read_int ha) (read_int hb)) w
    | exact signedRange (.sub (read_int ha) (read_int hb)) w
    | exact signedRange (.mul (read_int ha) (read_int hb)) w

-- spec: core.check.prim ops.by.prop
theorem arithmetic (h : Owes w s op args x P) (env : Aligned σ w s names args)
    (hw : 0 < w) (size : Bool) (heap : Heap) :
    let ins := parameters w s size names
    let fact := Holds σ (primBound (op .proved) ins (.int w s size))
    (fact ↔ InRange s w x) ∧
      (fact → prim (op .proved) (.int w s size) (ins.map Prod.snd) args heap =
        .ok ([.int x], heap)) := by
  have ok := generated_iff (generated_arithmetic h env size)
  exact ⟨ok.trans (obligation_iff h), fun p => admitted_step h (ok.mp p) hw _ _ _⟩

/-- Both operators owe the same condition. Even when the remainder
itself fits, the signed exception is checked. -/
-- spec: core.check.prim ops.by.prop
theorem generated_division (ha : Input σ w a s x) (hb : Input σ w b s y)
    (size : Bool) :
    let ins := parameters w s size [a, b]
    let result := CTy.int (Tm := KTm) (LT := KTy) w s size
    Generated σ (primBound (.arith .div .proved) ins result) (DivFact s w x y) ∧
    Generated σ (primBound (.arith .rem .proved) ins result) (DivFact s w x y) := by
  cases ha with
  | unsigned l =>
    cases hb with
    | unsigned r =>
      simp only [parameters, List.map_cons, List.map_nil, primBound, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, DivFact, Int.natCast_ne_zero, false_implies, and_true]
      exact ⟨⟨_, rfl, .not (.eqN (read_nat r) .lit)⟩,
        ⟨_, rfl, .not (.eqN (read_nat r) .lit)⟩⟩
  | signed l =>
    cases hb with
    | signed r =>
      simp only [parameters, List.map_cons, List.map_nil, primBound, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, DivFact, true_implies]
      constructor <;> exact ⟨_, rfl, .and (.not (.eqZ (read_int r) (integer _ _)))
        (.not (.and (.eqZ (read_int l) (integer _ _)) (.eqZ (read_int r) (integer _ _))))⟩

-- spec: core.check.prim ops.by.prop
theorem division_and_remainder (ha : Input σ w a s x) (hb : Input σ w b s y)
    (hx : InRange s w x) (hy : InRange s w y) (size : Bool) (heap : Heap) :
    let ins := parameters w s size [a, b]
    let result := CTy.int (Tm := KTm) (LT := KTy) w s size
    let guard := fun op => Holds σ (primBound (.arith op .proved) ins result)
    let run := fun op => prim (.arith op .proved) result (ins.map Prod.snd) [[.int x], [.int y]] heap
    (guard .div ↔ guard .rem) ∧
    (guard .div ↔ y ≠ 0 ∧ InRange s w (x.tdiv y)) ∧
    (guard .div → run .div = .ok ([.int (x.tdiv y)], heap)) ∧
    (guard .rem → run .rem = .ok ([.int (x.tmod y)], heap)) := by
  obtain ⟨div, rem⟩ := generated_division ha hb size
  have d := generated_iff div
  have r := generated_iff rem
  exact ⟨d.trans r.symm, d.trans (divFact_iff hx hy),
    fun g => (division hx hy (d.mp g) _ _ _).1, fun g => (division hx hy (r.mp g) _ _ _).2⟩

-- spec: core.check.prim ops.by.prop
theorem generated_shift (ha : Input σ w a s x) (hb : σ b = some (.unsigned d n))
    (size countSize : Bool) :
    Generated σ (primBound (.arith .shl .proved) [(a, .int w s size), (b, .int d false countSize)]
      (.int w s size)) (LeftFact s w x n) := by
  cases ha with
  | unsigned l =>
    simp only [LeftFact, Bool.false_eq_true, ↓reduceIte]
    rw [show (2 : Int) ^ n = ↑((2 : Nat) ^ n) from (Int.natCast_pow ..).symm, ← Int.natCast_mul]
    exact ⟨_, rfl, upper (.mul (read_nat l) (.pow (read_nat hb))) w⟩
  | signed l =>
    simp only [LeftFact, ↓reduceIte]
    rw [show (2 : Int) ^ n = ↑((2 : Nat) ^ n) from (Int.natCast_pow ..).symm]
    exact ⟨_, rfl, signedRange (.mul (read_int l) (.ofNat (.pow (read_nat hb)))) w⟩

-- spec: core.check.prim ops.by.prop
theorem shift (ha : Input σ w a s x) (hb : σ b = some (.unsigned d n))
    (hx : InRange s w x) (hw : 0 < w) (cap : w ≤ 256)
    (size countSize : Bool) (heap : Heap) :
    let ins : List (String × Kernel.Ty) := [(a, .int w s size), (b, .int d false countSize)]
    let fact := Holds σ (primBound (.arith .shl .proved) ins (.int w s size))
    (fact ↔ InRange s w (x * 2 ^ n)) ∧
      (fact → prim (.arith .shl .proved) (.int w s size) (ins.map Prod.snd)
        [[.int x], [.int n]] heap = .ok ([.int (x * 2 ^ n)], heap)) := by
  have ok := generated_iff (generated_shift ha hb size countSize)
  exact ⟨ok.trans (left_iff hx n), fun p => left_proved hw cap hx (ok.mp p) _ _ _⟩

-- spec: core.check.prim ops.by.prop
def castBound (w d : Nat) (s t sourceSize destSize : Bool) (a : String) :=
  primBound (.convert .proved) [(a, .int w s sourceSize)] (.int d t destSize)

/-- A proved cast is rejected at the missing-obligation check precisely
when the whole source type fits. This is for concrete Core widths. -/
-- spec: core.check.prim ops.by.prop
theorem present (sourceSize destSize : Bool) :
    (castBound w d s t sourceSize destSize a).isSome = true ↔ Narrow s w t d := by
  cases s <;> cases t <;> simp [castBound, primBound, Narrow] <;>
    split <;> simp_all

-- spec: core.check.prim ops.by.prop
theorem generated_conversion (ha : Input σ w a s x) (need : Narrow s w t d)
    (sourceSize destSize : Bool) :
    Generated σ (castBound w d s t sourceSize destSize a) (CastFact s w t d x) := by
  cases ha with
  | unsigned h =>
    cases t <;> simp [Narrow] at need <;> simp [castBound, primBound, CastFact, need]
    · exact ⟨_, rfl, upper (read_nat h) d⟩
    · exact ⟨_, rfl, upper (read_nat h) (d - 1)⟩
  | signed h =>
    cases t
    · by_cases small : d < w
      · simp [castBound, primBound, CastFact, small, Nat.not_le_of_gt small]
        exact ⟨_, rfl, .and (.ile (integer _ 0) (read_int h))
          (.ilt (read_int h) (integer _ _))⟩
      · simp [castBound, primBound, CastFact, small, Nat.le_of_not_lt small]
        exact ⟨_, rfl, .ile (integer _ 0) (read_int h)⟩
    · simp [Narrow] at need
      simp [castBound, primBound, CastFact, need]
      exact ⟨_, rfl, signedRange (read_int h) d⟩

-- spec: core.check.prim ops.by.prop
theorem conversion (ha : Input σ w a s x) (src : InRange s w x)
    (hw : 0 < w) (hd : 0 < d) (sourceSize destSize : Bool) (heap : Heap) :
    let bound := castBound w d s t sourceSize destSize a
    let run := fun m => prim (.convert m) (.int d t destSize) [.int w s sourceSize]
      [[.int x]] heap
    (bound.isSome = true ↔ ∃ z, InRange s w z ∧ ¬ InRange t d z) ∧
    (bound = none → run .wrapping = .ok ([.int x], heap)) ∧
    (bound.isSome = true → (Holds σ bound ↔ InRange t d x)) ∧
    (Holds σ bound → run .proved = .ok ([.int x], heap)) := by
  have slot := present (w := w) (d := d) (s := s) (t := t) (a := a) sourceSize destSize
  refine ⟨slot.trans (narrow_iff s w hw t d hd), ?_, ?_, ?_⟩
  · intro absent
    apply implicit_cast hw hd src
    intro narrow
    have := slot.mpr narrow
    simp [absent] at this
  · intro someBound
    exact (generated_iff (generated_conversion ha (slot.mp someBound)
      sourceSize destSize)).trans (castFact_iff src)
  · intro ok
    have need := slot.mp (by rw [ok.choose_spec.choose_spec.1]; rfl)
    have fact := (generated_iff (generated_conversion ha need sourceSize destSize)).mp ok
    exact explicit_cast hd src fact _ _ _

end Reference.Validity.Formula
