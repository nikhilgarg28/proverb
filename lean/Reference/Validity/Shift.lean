import Reference.Validity.Conversion

/-! The interpreter caps the exponent at 256. The language does not.
For all widths up to the cap we can justify this choice even for an
unbounded shift count, without constructing a huge numeral. -/
namespace Reference.Validity.Integer
open Proverb.CoreSpec Proverb.CoreSpec.Run

variable {w n : Nat} {s : Bool} {x : Int}

-- spec: ops.int.bits
private theorem bounds (hw : 0 < w) (h : InRange s w x) : -(2 ^ w : Int) < x ∧ x < 2 ^ w := by
  have p : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  cases s
  · exact ⟨by have := h.1; omega, h.2⟩
  · have lt := Int.pow_lt_pow_of_lt (a := 2) (by decide) (show w - 1 < w by omega)
    simp [InRange] at h
    omega

-- spec: ops.int.bits
theorem right_fits (h : InRange s w x) (n : Nat) : InRange s w (x / 2 ^ n) := by
  have pos : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have step (lo hi : Int) (l : lo ≤ 0) (r : 0 ≤ hi) (src : lo ≤ x ∧ x < hi) :
      lo ≤ x / 2 ^ n ∧ x / 2 ^ n < hi := by
    have left := Int.mul_le_mul_of_nonpos_left l (show (1 : Int) ≤ 2 ^ n by omega)
    have right := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ 2 ^ n by omega) r
    rw [Int.le_ediv_iff_mul_le pos, Int.ediv_lt_iff_lt_mul pos]
    simp only [Int.mul_one] at left right
    omega
  cases s
  · exact step _ _ (by decide) (Int.le_of_lt (Int.pow_pos (by decide))) h
  · have p : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
    exact step _ _ (by omega) (by omega) h

-- spec: ops.int.bits
theorem right_far (hw : 0 < w) (h : InRange s w x) (far : w ≤ n) :
    x / 2 ^ n = if x < 0 then -1 else 0 := by
  have p : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  obtain ⟨lo, hi⟩ := bounds hw h
  have := powMono far
  split
  · have below := (Int.ediv_lt_iff_lt_mul (a := x) (b := 0) p).mpr (by simp; omega)
    have above := (Int.le_ediv_iff_mul_le (a := -1) (b := x) p).mpr (by simp; omega)
    omega
  · have below := (Int.ediv_lt_iff_lt_mul (a := x) (b := 1) p).mpr (by simp; omega)
    have above := (Int.le_ediv_iff_mul_le (a := 0) (b := x) p).mpr (by simp; omega)
    omega

-- spec: ops.int.bits core.dyn.steps
theorem right_step (hw : 0 < w) (cap : w ≤ 256) (h : InRange s w x) (n : Nat)
    (size : Bool) (ins : List Kernel.Ty) (heap : Heap) :
    prim (.arith .shr .wrapping) (.int w s size) ins [[.int x], [.int n]] heap =
      .ok ([.int (x / 2 ^ n)], heap) := by
  have exactPower : x / 2 ^ (min n 256) = x / 2 ^ n := by
    by_cases small : n ≤ 256
    · rw [Nat.min_eq_left small]
    rw [right_far hw h (show w ≤ min n 256 by omega), right_far hw h (show w ≤ n by omega)]
  have op : Prim.arith .shr .wrapping w s x n = .int (x / 2 ^ n) := by
    simpa only [Prim.arith, Int.natCast_nonneg, Int.not_lt_of_ge, ↓reduceIte,
      Int.toNat_natCast, show (ArithOp.shr == .shl) = false from rfl, Bool.false_eq_true]
      using congrArg Prim.Result.int exactPower
  change (ofPrim (Prim.arith .shr .wrapping w s x n) >>= fun v => pure v) heap = _
  rw [op]
  rfl

-- spec: ops.int.bits ops.int.shift-methods
theorem left_far (hw : 0 < w) (s : Bool) (x : Int) (far : w ≤ n) :
    (InRange s w (x * 2 ^ n) ↔ x = 0) ∧ Represents s w (x * 2 ^ n) 0 := by
  have p : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have z : InRange s w 0 := by
    have a : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
    have b : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
    cases s <;> simp [InRange] <;> omega
  constructor
  · constructor
    · intro fit
      have := powMono far
      obtain ⟨lo, hi⟩ := bounds hw fit
      by_cases pos : 0 < x
      · have tooBig := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x by omega) (Int.le_of_lt p)
        rw [Int.one_mul] at tooBig
        omega
      by_cases neg : x < 0
      · have tooSmall := Int.mul_le_mul_of_nonneg_right (show x ≤ -1 by omega) (Int.le_of_lt p)
        rw [Int.neg_one_mul] at tooSmall
        omega
      omega
    · rintro rfl
      rwa [Int.zero_mul]
  · have divides : (2 : Int) ^ w ∣ 2 ^ n :=
      ⟨2 ^ (n - w), by rw [← Int.pow_add, Nat.add_sub_of_le far]⟩
    exact ⟨z, by rw [Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_right divides), Int.zero_emod]⟩

/-- Counts past the width agree on every observation. In particular
the overflow bit is true for every nonzero input. -/
-- spec: ops.int.bits ops.int.shift-methods
private theorem left_limit (hw : 0 < w) (s : Bool) (x : Int) (far : w ≤ n)
    (m : Prim.Mode) :
    Prim.byMode m w s (x * 2 ^ n) = Prim.byMode m w s (x * 2 ^ w) := by
  by_cases zero : x = 0
  · simp [zero]
  obtain ⟨fitN, wrapN⟩ := left_far hw s x far
  obtain ⟨fitW, wrapW⟩ := left_far hw s x (Nat.le_refl w)
  have nn := Bool.eq_false_iff.mpr (mt ((fitsRange ..).mp) (mt fitN.mp zero))
  have nw := Bool.eq_false_iff.mpr (mt ((fitsRange ..).mp) (mt fitW.mp zero))
  simp only [Prim.byMode, nn, nw, (wrap_iff w hw s _ _).mpr wrapN,
    (wrap_iff w hw s _ _).mpr wrapW, Bool.false_eq_true, ↓reduceIte]

-- spec: ops.int.bits ops.int.shift-methods
private theorem left_prim (hw : 0 < w) (cap : w ≤ 256)
    (s : Bool) (x : Int) (n : Nat) (m : Prim.Mode) :
    Prim.arith .shl m w s x n = Prim.byMode m w s (x * 2 ^ n) := by
  simp only [Prim.arith, Int.natCast_nonneg, Int.not_lt_of_ge, ↓reduceIte,
    Int.toNat_natCast, show (ArithOp.shl == .shl) = true from rfl]
  by_cases small : n ≤ 256
  · rw [Nat.min_eq_left small]
  exact (left_limit hw s x (show w ≤ min n 256 by omega) m).trans
    (left_limit hw s x (show w ≤ n by omega) m).symm

/-- The correspondence is with the mathematical multiplication step.
The factor need not itself be a representable integer of width w. -/
-- spec: ops.int.bits ops.int.shift-methods core.dyn.steps
theorem left_step (hw : 0 < w) (cap : w ≤ 256) (s : Bool) (x : Int) (n : Nat)
    (m : OpMode) (ok : m = .proved → InRange s w (x * 2 ^ n))
    (size : Bool) (ins : List Kernel.Ty) (heap : Heap) (out : Except Stop (List Cell × Heap)) :
    prim (.arith .shl m) (destination w s size m) ins [[.int x], [.int n]] heap = out ↔
      ∃ cells, Cells s w (x * 2 ^ n) m cells ∧ out = .ok (cells, heap) := by
  have reduce : prim (.arith .shl m) (destination w s size m) ins [[.int x], [.int n]] =
      (do
        let value ← ofPrim (Prim.arith .shl (m.mode false) w s x n)
        if m = .overflowing then
          pure (value ++ (← ofPrim (Prim.arith .shl (m.mode true) w s x n)))
        else pure value) := by cases m <;> rfl
  rw [← execution_iff (.mul (x := x) (y := (2 : Int) ^ n)) hw m ok size ins heap out]
  rw [reduce]
  simp only [left_prim hw cap]
  cases m <;> rfl

-- spec: ops.by.prop ops.by.ops
def LeftFact (s : Bool) (w : Nat) (x : Int) (n : Nat) : Prop :=
  if s then -(2 ^ (w - 1)) ≤ x * 2 ^ n ∧ x * 2 ^ n < 2 ^ (w - 1)
  else x * 2 ^ n < 2 ^ w

-- spec: ops.by.prop ops.by.ops
theorem left_iff (h : InRange s w x) (n : Nat) :
    LeftFact s w x n ↔ InRange s w (x * 2 ^ n) := by
  cases s
  · have lo := Int.mul_nonneg h.1 (Int.le_of_lt (show (0 : Int) < 2 ^ n from Int.pow_pos (by decide)))
    simp [LeftFact, InRange, lo]
  · rfl

-- spec: ops.by.prop ops.by.ops
theorem left_proved (hw : 0 < w) (cap : w ≤ 256) (h : InRange s w x)
    (proof : LeftFact s w x n) (size : Bool) (ins : List Kernel.Ty) (heap : Heap) :
    prim (.arith .shl .proved) (.int w s size) ins [[.int x], [.int n]] heap =
      .ok ([.int (x * 2 ^ n)], heap) := by
  have fit := (left_iff h n).mp proof
  exact (left_step hw cap s x n .proved (fun _ => fit) size ins heap _).mpr ⟨_, .exact fit, rfl⟩

end Reference.Validity.Integer
