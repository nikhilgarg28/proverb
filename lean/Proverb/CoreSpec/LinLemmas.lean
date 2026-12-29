import Proverb.CoreSpec.NatLemmas

/-!
# The lemmas of the `linear` procedure

What `linear` uses besides its certificates (`Proverb.LinearCertificate`):
the cases of a `!=` fact and of a subtraction on `Nat`
(`logic.hole.linear.split`), and what a comparison and an operation on `Int`
say of the two naturals that an integer is read as.

Proved over the kernel vocabulary and exported like `NatLemmas`.
-/
namespace Proverb.CoreSpec.LinLemmas
open NatLemmas

theorem add_right_comm' (a b c : Nat) : Nat.add (Nat.add a b) c = Nat.add (Nat.add a c) b :=
  ((add_assoc' a b c).trans (congrArg (Nat.add a) (add_comm' b c))).trans (add_assoc' a c b).symm

theorem zero_mul' (b : Nat) : Nat.mul 0 b = 0 := by
  induction b with
  | zero => exact Eq.refl _
  | succ k ih => exact ih

theorem succ_mul' (a b : Nat) : Nat.mul (Nat.succ a) b = Nat.add (Nat.mul a b) b := by
  induction b with
  | zero => exact Eq.refl _
  | succ k ih =>
    show Nat.succ (Nat.add (Nat.mul (Nat.succ a) k) a) = Nat.succ (Nat.add (Nat.add (Nat.mul a k) a) k)
    exact congrArg Nat.succ ((congrArg (fun x => Nat.add x a) ih).trans (add_right_comm' _ k a))

theorem mul_comm' (a b : Nat) : Nat.mul a b = Nat.mul b a := by
  induction b with
  | zero => exact (zero_mul' a).symm
  | succ k ih =>
    show Nat.add (Nat.mul a k) a = Nat.mul (Nat.succ k) a
    exact (congrArg (fun x => Nat.add x a) ih).trans (succ_mul' k a).symm

theorem false_ne_true' (h : false = true) : False :=
  Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop) True False b) True.intro h

theorem true_ne_false' (h : true = false) : False :=
  Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop) False True b) True.intro h

theorem ble_sound' (a b : Nat) (h : Nat.ble a b = true) : Nat.le a b := by
  induction a generalizing b with
  | zero => exact zero_le' b
  | succ k ih =>
    cases b with
    | zero => exact (false_ne_true' h).elim
    | succ m => exact succ_le_succ' _ _ (ih m h)

theorem ble_false' (a b : Nat) (h : Nat.ble a b = false) : Nat.le (Nat.succ b) a := by
  induction a generalizing b with
  | zero => exact (true_ne_false' h).elim
  | succ k ih =>
    cases b with
    | zero => exact succ_le_succ' _ _ (zero_le' k)
    | succ m => exact succ_le_succ' _ _ (ih m h)

/-! ## Splits and negated facts (`logic.hole.linear.split`) -/

/-- `!(a <= b) -> b < a`. -/
theorem not_le (a b : Nat) (h : Nat.le a b → False) : Nat.le (Nat.succ b) a :=
  le_of_not_lt (Nat.succ b) a (fun x => h (le_of_succ_le_succ' a b x))

/-- A refutation of both `a < b` and `b < a` refutes `!(a = b)`. -/
theorem split_ne (a b : Nat) (h : a = b → False) (k1 : Nat.le (Nat.succ a) b → False)
    (k2 : Nat.le (Nat.succ b) a → False) : False := by
  cases e1 : Nat.ble (Nat.succ a) b with
  | true => exact k1 (ble_sound' _ _ e1)
  | false =>
    cases e2 : Nat.ble (Nat.succ b) a with
    | true => exact k2 (ble_sound' _ _ e2)
    | false =>
      exact h (le_antisymm' a b (le_of_succ_le_succ' _ _ (ble_false' _ _ e2))
        (le_of_succ_le_succ' _ _ (ble_false' _ _ e1)))

/-- `a - b` on `Nat` is either `a - b + b = a` with `b <= a`, or `0` with
`a < b`. -/
theorem split_sub (a b : Nat) (k1 : Nat.le b a → Nat.add (Nat.sub a b) b = a → False)
    (k2 : Nat.le (Nat.succ a) b → Nat.sub a b = 0 → False) : False := by
  cases e : Nat.ble b a with
  | true =>
    have h := ble_sound' _ _ e
    exact k1 h (sub_add_cancel' a b h)
  | false =>
    have h := ble_false' _ _ e
    exact k2 h (sub_eq_zero_of_le' a b (lt_le _ _ h))

/-! ## Integers as two naturals

An `Int` `x` is `pos x - neg x` for the naturals `pos x` and `neg x` (one of
them `0`): a comparison, sum, difference, negation or multiple by a numeral
of integers is a comparison or equation of these naturals, so `linear` over
`Int` is `linear` over `Nat` on them, with the certificates above. -/

/-- The part of `x` at or above `0`. -/
noncomputable def intPos (x : Int) : Nat :=
  Int.rec (motive := fun _ => Nat) (fun m => m) (fun _ => 0) x

/-- The part of `x` below `0`, as a natural. -/
noncomputable def intNeg (x : Int) : Nat :=
  Int.rec (motive := fun _ => Nat) (fun _ => 0) (fun m => Nat.succ m) x

/-- The prelude's `Int.lt` (`Kernel.Integers.order true`), by the same
recursors. -/
noncomputable def intLt (a b : Int) : Prop :=
  Int.rec (motive := fun _ => Prop)
    (fun m => Int.rec (motive := fun _ => Prop) (fun n => Nat.le (Nat.succ m) n) (fun _ => False) b)
    (fun m => Int.rec (motive := fun _ => Prop) (fun _ => True) (fun n => Nat.le (Nat.succ n) m) b) a

/-- The prelude's `Int.negOfNat`. -/
noncomputable def negOfNat (n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) (Int.ofNat 0) (fun k _ => Int.negSucc k) n

/-- The prelude's `Int.neg`. -/
noncomputable def intNegate (a : Int) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => negOfNat m) (fun m => Int.ofNat (Nat.succ m)) a

/-- The prelude's `Int.add`. -/
noncomputable def intAdd (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.add m n))
      (fun n => subNatNat m (Nat.succ n)) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => subNatNat n (Nat.succ m))
      (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a

/-- The prelude's `Int.sub`. -/
noncomputable def intSub (a b : Int) : Int := intAdd a (intNegate b)

theorem zero_add0 (n : Nat) : Nat.add 0 n = n := by
  induction n with
  | zero => exact Eq.refl _
  | succ k ih => exact congrArg Nat.succ ih

theorem le_pn (a b : Int) (h : intLe a b) :
    Nat.le (Nat.add (intPos a) (intNeg b)) (Nat.add (intPos b) (intNeg a)) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact h
    | negSucc n => exact h.elim
  | negSucc m =>
    cases b with
    | ofNat n =>
      show Nat.le (Nat.add 0 0) (Nat.add n (Nat.succ m))
      exact zero_le' _
    | negSucc n =>
      show Nat.le (Nat.add 0 (Nat.succ n)) (Nat.add 0 (Nat.succ m))
      rw [zero_add0, zero_add0]
      exact succ_le_succ' _ _ h

theorem pn_le (a b : Int)
    (h : Nat.le (Nat.add (intPos a) (intNeg b)) (Nat.add (intPos b) (intNeg a))) : intLe a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact h
    | negSucc n => exact not_succ_le_zero' _ h
  | negSucc m =>
    cases b with
    | ofNat n => exact True.intro
    | negSucc n =>
      have h' : Nat.le (Nat.add 0 (Nat.succ n)) (Nat.add 0 (Nat.succ m)) := h
      rw [zero_add0, zero_add0] at h'
      exact le_of_succ_le_succ' _ _ h'

theorem lt_pn (a b : Int) (h : intLt a b) :
    Nat.le (Nat.succ (Nat.add (intPos a) (intNeg b))) (Nat.add (intPos b) (intNeg a)) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact h
    | negSucc n => exact h.elim
  | negSucc m =>
    cases b with
    | ofNat n =>
      show Nat.le (Nat.succ (Nat.add 0 0)) (Nat.succ (Nat.add n m))
      exact succ_le_succ' _ _ (zero_le' _)
    | negSucc n =>
      show Nat.le (Nat.succ (Nat.add 0 (Nat.succ n))) (Nat.add 0 (Nat.succ m))
      rw [zero_add0, zero_add0]
      exact succ_le_succ' _ _ h

theorem pn_lt (a b : Int)
    (h : Nat.le (Nat.succ (Nat.add (intPos a) (intNeg b))) (Nat.add (intPos b) (intNeg a))) :
    intLt a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact h
    | negSucc n => exact not_succ_le_zero' _ (lt_le _ _ h)
  | negSucc m =>
    cases b with
    | ofNat n => exact True.intro
    | negSucc n =>
      have h' : Nat.le (Nat.succ (Nat.add 0 (Nat.succ n))) (Nat.add 0 (Nat.succ m)) := h
      rw [zero_add0, zero_add0] at h'
      exact le_of_succ_le_succ' _ _ h'

theorem eq_pn (a b : Int) (h : a = b) :
    Nat.add (intPos a) (intNeg b) = Nat.add (intPos b) (intNeg a) := by
  rw [h]

theorem pn_eq (a b : Int)
    (h : Nat.add (intPos a) (intNeg b) = Nat.add (intPos b) (intNeg a)) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat h
    | negSucc n => exact (not_succ_le_zero' _ (le_of_eq' _ _ h)).elim
  | negSucc m =>
    cases b with
    | ofNat n => exact (not_succ_le_zero' _ (ge_of_eq' _ _ h)).elim
    | negSucc n =>
      have h' : Nat.add 0 (Nat.succ n) = Nat.add 0 (Nat.succ m) := h
      rw [zero_add0, zero_add0] at h'
      exact congrArg Int.negSucc (congrArg Nat.pred h').symm

/-- `!(a <= b)` is `b < a`. -/
theorem not_le_pn (a b : Int) (h : intLe a b → False) :
    Nat.le (Nat.succ (Nat.add (intPos b) (intNeg a))) (Nat.add (intPos a) (intNeg b)) :=
  le_of_not_lt _ _ (fun k => h (pn_le a b (le_of_succ_le_succ' _ _ k)))

/-- `!(a < b)` is `b <= a`. -/
theorem not_lt_pn (a b : Int) (h : intLt a b → False) :
    Nat.le (Nat.add (intPos b) (intNeg a)) (Nat.add (intPos a) (intNeg b)) :=
  le_of_not_lt _ _ (fun k => h (pn_lt a b k))

theorem ne_pn (a b : Int) (h : a = b → False)
    (e : Nat.add (intPos a) (intNeg b) = Nat.add (intPos b) (intNeg a)) : False :=
  h (pn_eq a b e)

theorem sub_of_add (k m : Nat) : Nat.sub (Nat.add k (Nat.succ m)) m = Nat.succ k := by
  show Nat.sub (Nat.succ (Nat.add k m)) m = Nat.succ k
  rw [← succ_add', add_comm']
  exact add_sub_cancel_left' _ _

/-- `m - n` as an `Int`. -/
theorem subNatNat_pn (m n : Nat) :
    Nat.add (intPos (subNatNat m n)) n = Nat.add m (intNeg (subNatNat m n)) := by
  cases e : Nat.ble n m with
  | true =>
    have h := ble_sound' _ _ e
    unfold subNatNat
    rw [sub_eq_zero_of_le' n m h]
    exact sub_add_cancel' m n h
  | false =>
    have h := ble_false' _ _ e
    have s := sub_add_cancel' n (Nat.succ m) h
    have d : Nat.sub n m = Nat.succ (Nat.sub n (Nat.succ m)) :=
      (congrArg (fun t => Nat.sub t m) s.symm).trans (sub_of_add _ m)
    unfold subNatNat
    rw [d]
    show Nat.add 0 n = Nat.add m (Nat.succ (Nat.sub n (Nat.succ m)))
    rw [zero_add0]
    exact s.symm.trans (show Nat.succ (Nat.add (Nat.sub n (Nat.succ m)) m) = _ from
      congrArg Nat.succ (add_comm' _ _))

theorem negOfNat_pos (x : Nat) : intPos (negOfNat x) = 0 := by
  cases x with
  | zero => exact Eq.refl _
  | succ k => exact Eq.refl _

theorem negOfNat_neg (x : Nat) : intNeg (negOfNat x) = x := by
  cases x with
  | zero => exact Eq.refl _
  | succ k => exact Eq.refl _

/-- `-a`: its parts swapped. -/
theorem negate_pos (a : Int) : intPos (intNegate a) = intNeg a := by
  cases a with
  | ofNat m => exact negOfNat_pos m
  | negSucc m => exact Eq.refl _

theorem negate_neg (a : Int) : intNeg (intNegate a) = intPos a := by
  cases a with
  | ofNat m => exact negOfNat_neg m
  | negSucc m => exact Eq.refl _

/-- `a + b`. -/
theorem add_pn (a b : Int) :
    Nat.add (intPos (intAdd a b)) (Nat.add (intNeg a) (intNeg b)) =
      Nat.add (Nat.add (intPos a) (intPos b)) (intNeg (intAdd a b)) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact Eq.refl _
    | negSucc n =>
      show Nat.add (intPos (subNatNat m (Nat.succ n))) (Nat.add 0 (Nat.succ n)) =
        Nat.add m (intNeg (subNatNat m (Nat.succ n)))
      rw [zero_add0]
      exact subNatNat_pn m (Nat.succ n)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show Nat.add (intPos (subNatNat n (Nat.succ m))) (Nat.succ m) =
        Nat.add (Nat.add 0 n) (intNeg (subNatNat n (Nat.succ m)))
      rw [zero_add0]
      exact subNatNat_pn n (Nat.succ m)
    | negSucc n =>
      show Nat.add 0 (Nat.add (Nat.succ m) (Nat.succ n)) =
        Nat.add (Nat.add 0 0) (Nat.succ (Nat.succ (Nat.add m n)))
      rw [zero_add0, zero_add0, succ_add']
      exact Eq.refl _

/-- `a - b`. -/
theorem sub_pn (a b : Int) :
    Nat.add (intPos (intSub a b)) (Nat.add (intNeg a) (intPos b)) =
      Nat.add (Nat.add (intPos a) (intNeg b)) (intNeg (intSub a b)) := by
  have h := add_pn a (intNegate b)
  rw [negate_pos, negate_neg] at h
  exact h

/-- `k * a` for a natural `k`. -/
theorem mul_pos (k : Nat) (a : Int) : intPos (intMul (Int.ofNat k) a) = Nat.mul k (intPos a) := by
  cases a with
  | ofNat n => exact Eq.refl _
  | negSucc n => exact negOfNat_pos _

theorem mul_neg (k : Nat) (a : Int) : intNeg (intMul (Int.ofNat k) a) = Nat.mul k (intNeg a) := by
  cases a with
  | ofNat n => exact Eq.refl _
  | negSucc n => exact negOfNat_neg _

/-- `a * k` for a natural `k`. -/
theorem mul_pos_r (k : Nat) (a : Int) : intPos (intMul a (Int.ofNat k)) = Nat.mul k (intPos a) := by
  cases a with
  | ofNat n => exact mul_comm' n k
  | negSucc n => exact negOfNat_pos _

theorem mul_neg_r (k : Nat) (a : Int) : intNeg (intMul a (Int.ofNat k)) = Nat.mul k (intNeg a) := by
  cases a with
  | ofNat n => exact Eq.refl _
  | negSucc n => exact (negOfNat_neg _).trans (mul_comm' _ _)

/-- `0 / k` is `0`, also for `k = 0`. -/
theorem zero_div' (k : Nat) : natDiv 0 k = 0 := le_antisymm' _ _ (div_le 0 k) (zero_le' _)

theorem zero_mod' (k : Nat) : natMod 0 k = 0 := le_antisymm' _ _ (mod_le 0 k) (zero_le' _)

/-- `a / k` for a natural `k`: rounding toward zero, it divides each part
of `a`. -/
theorem tdiv_pos (k : Nat) (a : Int) : intPos (intTdiv' a (Int.ofNat k)) = natDiv (intPos a) k := by
  cases a with
  | ofNat n => exact Eq.refl _
  | negSucc n => exact (negOfNat_pos _).trans (zero_div' k).symm

theorem tdiv_neg (k : Nat) (a : Int) : intNeg (intTdiv' a (Int.ofNat k)) = natDiv (intNeg a) k := by
  cases a with
  | ofNat n => exact (zero_div' k).symm
  | negSucc n => exact negOfNat_neg _

/-- `a % k` for a natural `k`, the remainder of each part of `a`. -/
theorem tmod_pos (k : Nat) (a : Int) : intPos (intTmod' a (Int.ofNat k)) = natMod (intPos a) k := by
  cases a with
  | ofNat n => exact Eq.refl _
  | negSucc n => exact (negOfNat_pos _).trans (zero_mod' k).symm

theorem tmod_neg (k : Nat) (a : Int) : intNeg (intTmod' a (Int.ofNat k)) = natMod (intNeg a) k := by
  cases a with
  | ofNat n => exact (zero_mod' k).symm
  | negSucc n => exact negOfNat_neg _

/-- A signed integer's bound (`core.ty.int`): its magnitude, `n` for both
`ofNat n` and `negSucc n`, at most `k`. -/
theorem mag_pos (x : Int) (k : Nat)
    (h : Nat.le (Int.rec (motive := fun _ => Nat) (fun n => n) (fun n => n) x) k) :
    Nat.le (intPos x) k := by
  cases x with
  | ofNat m => exact h
  | negSucc m => exact zero_le' k

theorem mag_neg (x : Int) (k : Nat)
    (h : Nat.le (Int.rec (motive := fun _ => Nat) (fun n => n) (fun n => n) x) k) :
    Nat.le (intNeg x) (Nat.succ k) := by
  cases x with
  | ofNat m => exact zero_le' _
  | negSucc m => exact succ_le_succ' _ _ h

#export_definitions exported [
  "Lin.not_le", not_le; "Lin.split_ne", split_ne; "Lin.split_sub", split_sub;
  "Lin.ipos", intPos; "Lin.ineg", intNeg; "Lin.le_pn", le_pn; "Lin.pn_le", pn_le; "Lin.lt_pn", lt_pn;
  "Lin.pn_lt", pn_lt; "Lin.eq_pn", eq_pn; "Lin.pn_eq", pn_eq; "Lin.not_le_pn", not_le_pn;
  "Lin.not_lt_pn", not_lt_pn; "Lin.ne_pn", ne_pn; "Lin.subNatNat_pn", subNatNat_pn; "Lin.add_pn", add_pn;
  "Lin.sub_pn", sub_pn; "Lin.negate_pos", negate_pos; "Lin.negate_neg", negate_neg; "Lin.mul_pos", mul_pos;
  "Lin.mul_neg", mul_neg; "Lin.mul_pos_r", mul_pos_r; "Lin.mul_neg_r", mul_neg_r;
  "Lin.tdiv_pos", tdiv_pos; "Lin.tdiv_neg", tdiv_neg; "Lin.tmod_pos", tmod_pos; "Lin.tmod_neg", tmod_neg;
  "Lin.mag_pos", mag_pos; "Lin.mag_neg", mag_neg]

/-- The exported definitions and lemmas, each after the constants it uses. -/
def definitions : List ProofKernel.Definition := Exported.parse exported

end Proverb.CoreSpec.LinLemmas
