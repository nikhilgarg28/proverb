import Proverb.CoreSpec.Exported

/-!
# Order lemmas on `Nat` for proof search

Proved with tactics and exported (`Proverb.CoreSpec.Exported`): what the
search uses to weaken and chain facts of the order on `Nat`. Each
statement is over the kernel vocabulary (`Nat.le`, `Nat.succ`, `Nat.add`,
`Nat.sub`), and its name in the prelude is the string beside it.
-/
namespace Proverb.CoreSpec.NatLemmas

/-- `a < b -> a <= b`. -/
theorem lt_le (a b : Nat) (h : Nat.le (Nat.succ a) b) : Nat.le a b := by
  induction h with
  | refl => exact Nat.le.step Nat.le.refl
  | step _ ih => exact Nat.le.step ih

/-- `a <= b -> b <= c -> a <= c`. -/
theorem le_trans (a b c : Nat) (h : Nat.le a b) (k : Nat.le b c) : Nat.le a c := by
  induction k with
  | refl => exact h
  | step _ ih => exact Nat.le.step ih

/-- `pred n <= n`. -/
theorem pred_le (n : Nat) : Nat.le (Nat.pred n) n := by
  cases n with
  | zero => exact Nat.le.refl
  | succ m => exact Nat.le.step Nat.le.refl

/-- `a - b <= a`. -/
theorem sub_le (a b : Nat) : Nat.le (Nat.sub a b) a := by
  induction b with
  | zero => exact Nat.le.refl
  | succ k ih => exact le_trans _ _ _ (pred_le _) ih

/-- `a <= a + b`. -/
theorem le_add (a b : Nat) : Nat.le a (Nat.add a b) := by
  induction b with
  | zero => exact Nat.le.refl
  | succ k ih => exact Nat.le.step ih

/-- `0 <= n`, by induction (Lean's own is by structural recursion). -/
theorem zero_le' (n : Nat) : Nat.le 0 n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ k ih => exact Nat.le.step ih

/-- `a <= b -> a + 1 <= b + 1`. -/
theorem succ_le_succ' (a b : Nat) (h : Nat.le a b) : Nat.le (Nat.succ a) (Nat.succ b) := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

/-- `!(b < a) -> a <= b`: the fact `!a` of `a || b` (`logic.and.fact`)
used as an order. -/
theorem le_of_not_lt (a b : Nat) (h : Nat.le (Nat.succ b) a → False) : Nat.le a b := by
  induction a generalizing b with
  | zero => exact zero_le' b
  | succ k ih =>
    cases b with
    | zero => exact (h (succ_le_succ' _ _ (zero_le' k))).elim
    | succ m => exact succ_le_succ' _ _ (ih m (fun x => h (succ_le_succ' _ _ x)))

/-- `(n + 1) - (m + 1) = n - m`. -/
theorem succ_sub_succ' (n m : Nat) : Nat.sub (Nat.succ n) (Nat.succ m) = Nat.sub n m := by
  induction m with
  | zero => rfl
  | succ k ih => exact congrArg Nat.pred ih

/-- `n - n = 0`. -/
theorem sub_self' (n : Nat) : Nat.sub n n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact (succ_sub_succ' k k).trans ih

/-- `n <= m -> n - m = 0`. -/
theorem sub_eq_zero_of_le' (n m : Nat) (h : Nat.le n m) : Nat.sub n m = 0 := by
  induction h with
  | refl => exact sub_self' n
  | step _ ih => exact congrArg Nat.pred ih

/-- `0 + n = n`. -/
theorem zero_add' (n : Nat) : Nat.add Nat.zero n = n := by
  induction n with
  | zero => exact Eq.refl Nat.zero
  | succ k ih => exact congrArg Nat.succ ih

/-- `(a + 1) + b = (a + b) + 1`. -/
theorem succ_add' (a b : Nat) : Nat.add (Nat.succ a) b = Nat.succ (Nat.add a b) := by
  induction b with
  | zero => exact Eq.refl (Nat.succ a)
  | succ k ih => exact congrArg Nat.succ ih

/-- `a + b = b + a`. -/
theorem add_comm' (a b : Nat) : Nat.add a b = Nat.add b a := by
  induction b with
  | zero => exact (zero_add' a).symm
  | succ k ih => exact (congrArg Nat.succ ih).trans (succ_add' k a).symm

/-- `b + a <= c -> a + b <= c`: the order sees a sum in either order. -/
theorem le_add_comm (a b c : Nat) (h : Nat.le (Nat.add b a) c) : Nat.le (Nat.add a b) c :=
  Eq.subst (motive := fun x => Nat.le x c) (add_comm' b a) h

/-- The prelude's `Int.subNatNat` (`Kernel.Integers.subNatNat`), by the
same recursor. -/
noncomputable def subNatNat (m n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) (Int.ofNat (Nat.sub m n)) (fun k _ => Int.negSucc k) (Nat.sub n m)

/-- The prelude's `Int.le` (`Kernel.Integers.order`), by the same
recursors. -/
noncomputable def intLe (a b : Int) : Prop :=
  Int.rec (motive := fun _ => Prop)
    (fun m => Int.rec (motive := fun _ => Prop) (fun n => Nat.le m n) (fun _ => False) b)
    (fun m => Int.rec (motive := fun _ => Prop) (fun _ => True) (fun n => Nat.le n m) b) a

/-- `n <= m -> 0 <= m - n` on `Int` (`logic.int`): the sign of the normal
form `Int.subNatNat m n` is the order `n <= m` on `Nat`. -/
theorem subNatNat_nonneg (m n : Nat) (h : Nat.le n m) : intLe (Int.ofNat 0) (subNatNat m n) := by
  unfold subNatNat
  rw [sub_eq_zero_of_le' n m h]
  exact zero_le' (Nat.sub m n)

/-- The prelude's `Int.mul` (`Kernel.Integers.mul`), by the same
recursors. -/
noncomputable def intMul (a b : Int) : Int :=
  let negOf (n : Nat) : Int :=
    Nat.rec (motive := fun _ => Int) (Int.ofNat 0) (fun k _ => Int.negSucc k) n
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.mul m n))
      (fun n => negOf (Nat.mul m (Nat.succ n))) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => negOf (Nat.mul (Nat.succ m) n))
      (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a

/-- The prelude's `Int.tmod` (`Kernel.Integers.tmod`), by the same
recursors. -/
noncomputable def intTmod (a b : Int) : Int :=
  let negOf (n : Nat) : Int :=
    Nat.rec (motive := fun _ => Int) (Int.ofNat 0) (fun k _ => Int.negSucc k) n
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.mod m n))
      (fun n => Int.ofNat (Nat.mod m (Nat.succ n))) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => negOf (Nat.mod (Nat.succ m) n))
      (fun n => negOf (Nat.mod (Nat.succ m) (Nat.succ n))) b) a

/-- `0 <= x -> 0 <= c * x` on `Int`, for a natural `c`. -/
theorem mul_ofNat_nonneg (c : Nat) (x : Int) (h : intLe (Int.ofNat 0) x) :
    intLe (Int.ofNat 0) (intMul (Int.ofNat c) x) := by
  cases x with
  | ofNat m => exact zero_le' (Nat.mul c m)
  | negSucc m => exact False.elim h

/-- `0 <= x -> 0 <= x % y` on `Int`: the remainder has the dividend's
sign (`ops.int.div`). -/
theorem tmod_nonneg (x y : Int) (h : intLe (Int.ofNat 0) x) :
    intLe (Int.ofNat 0) (intTmod x y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact zero_le' (Nat.mod m n)
    | negSucc n => exact zero_le' (Nat.mod m (Nat.succ n))
  | negSucc m => exact False.elim h

#export_definitions exported [
  "Int.subNatNat_nonneg", subNatNat_nonneg; "Int.mul_ofNat_nonneg", mul_ofNat_nonneg;
  "Int.tmod_nonneg", tmod_nonneg;
  "Nat.lt_le", lt_le; "Nat.le_trans", le_trans; "Nat.sub_le", sub_le; "Nat.le_add", le_add; "Nat.pred_le", pred_le;
  "Nat.zero_le'", zero_le'; "Nat.le_add_comm", le_add_comm; "Nat.succ_le_succ'", succ_le_succ'; "Nat.le_of_not_lt", le_of_not_lt]

/-- The exported lemmas, each after the library constants it uses. -/
def definitions : List ProofKernel.Definition := Exported.parse exported

end Proverb.CoreSpec.NatLemmas
