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

/-- `a <= b -> pred a <= pred b`. -/
theorem pred_le_pred' (a b : Nat) (h : Nat.le a b) : Nat.le (Nat.pred a) (Nat.pred b) := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact le_trans _ _ _ ih (pred_le _)

/-- `a + 1 <= b + 1 -> a <= b`. -/
theorem le_of_succ_le_succ' (a b : Nat) (h : Nat.le (Nat.succ a) (Nat.succ b)) : Nat.le a b :=
  pred_le_pred' _ _ h

/-- `!(n + 1 <= 0)`. -/
theorem not_succ_le_zero' (n : Nat) (h : Nat.le (Nat.succ n) 0) : False :=
  Nat.le.rec (motive := fun m _ => Nat.rec (motive := fun _ => Prop) False (fun _ _ => True) m)
    True.intro (fun _ _ => True.intro) h

/-- `!(n + 1 <= n)`. -/
theorem not_succ_le_self' (n : Nat) (h : Nat.le (Nat.succ n) n) : False := by
  induction n with
  | zero => exact not_succ_le_zero' 0 h
  | succ k ih => exact ih (le_of_succ_le_succ' _ _ h)

/-- `a <= b -> b <= a -> a = b`. -/
theorem le_antisymm' (a b : Nat) (h : Nat.le a b) (k : Nat.le b a) : a = b :=
  Nat.le.rec (motive := fun m _ => Nat.le m a → a = m) (fun _ => Eq.refl a)
    (fun {m} hm _ => fun k' => False.elim (not_succ_le_self' m (le_trans _ _ _ k' hm))) h k

/-- `a = b -> a <= b`. -/
theorem le_of_eq' (a b : Nat) (h : a = b) : Nat.le a b :=
  Eq.subst (motive := fun x => Nat.le a x) h Nat.le.refl

/-- `a = b -> b <= a`. -/
theorem ge_of_eq' (a b : Nat) (h : a = b) : Nat.le b a :=
  Eq.subst (motive := fun x => Nat.le x a) h Nat.le.refl

/-- `(a + b) + c = a + (b + c)`. -/
theorem add_assoc' (a b c : Nat) : Nat.add (Nat.add a b) c = Nat.add a (Nat.add b c) := by
  induction c with
  | zero => exact Eq.refl _
  | succ n ih => exact congrArg Nat.succ ih

/-- `a <= b -> k + a <= k + b`. -/
theorem add_le_add_left' (k a b : Nat) (h : Nat.le a b) : Nat.le (Nat.add k a) (Nat.add k b) := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

/-- `a <= b -> a + k <= b + k`. -/
theorem add_le_add_right' (a b k : Nat) (h : Nat.le a b) : Nat.le (Nat.add a k) (Nat.add b k) := by
  induction k with
  | zero => exact h
  | succ n ih => exact succ_le_succ' _ _ ih

/-- `a + k <= b + k -> a <= b`. -/
theorem le_of_add_le_add_right' (a b k : Nat) (h : Nat.le (Nat.add a k) (Nat.add b k)) : Nat.le a b := by
  induction k with
  | zero => exact h
  | succ n ih => exact ih (le_of_succ_le_succ' _ _ h)

/-- Offset constraints chain (`x + a <= y + b`, `y + c <= z + d`): the
linear search composes facts with it. -/
theorem le_chain (x y z a b c d : Nat) (h : Nat.le (Nat.add x a) (Nat.add y b))
    (k : Nat.le (Nat.add y c) (Nat.add z d)) :
    Nat.le (Nat.add x (Nat.add a c)) (Nat.add z (Nat.add d b)) :=
  let e1 : Nat.add x (Nat.add a c) = Nat.add (Nat.add x a) c := (add_assoc' x a c).symm
  let e2 : Nat.add (Nat.add y b) c = Nat.add (Nat.add y c) b :=
    ((add_assoc' y b c).trans (congrArg (Nat.add y) (add_comm' b c))).trans (add_assoc' y c b).symm
  let e3 : Nat.add (Nat.add z d) b = Nat.add z (Nat.add d b) := add_assoc' z d b
  le_trans _ _ _ (le_of_eq' _ _ e1)
    (le_trans _ _ _ (add_le_add_right' _ _ c h)
      (le_trans _ _ _ (le_of_eq' _ _ e2)
        (le_trans _ _ _ (add_le_add_right' _ _ b k) (le_of_eq' _ _ e3))))

/-- An offset constraint moved to other offsets: `x + a <= z + b` gives
`x + c <= z + d` when `c + b <= a + d`. -/
theorem le_shift (x z a b c d : Nat) (h : Nat.le (Nat.add x a) (Nat.add z b))
    (k : Nat.le (Nat.add c b) (Nat.add a d)) : Nat.le (Nat.add x c) (Nat.add z d) :=
  let e1 : Nat.add (Nat.add x c) b = Nat.add x (Nat.add c b) := add_assoc' x c b
  let e2 : Nat.add x (Nat.add a d) = Nat.add (Nat.add x a) d := (add_assoc' x a d).symm
  let e3 : Nat.add (Nat.add z b) d = Nat.add (Nat.add z d) b :=
    ((add_assoc' z b d).trans (congrArg (Nat.add z) (add_comm' b d))).trans (add_assoc' z d b).symm
  le_of_add_le_add_right' _ _ b
    (le_trans _ _ _ (le_of_eq' _ _ e1)
      (le_trans _ _ _ (add_le_add_left' x _ _ k)
        (le_trans _ _ _ (le_of_eq' _ _ e2)
          (le_trans _ _ _ (add_le_add_right' _ _ d h) (le_of_eq' _ _ e3)))))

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

/-- `b <= a -> (a - b) + b = a`. -/
theorem sub_add_cancel' (a b : Nat) (h : Nat.le b a) : Nat.add (Nat.sub a b) b = a := by
  induction a generalizing b with
  | zero =>
    have e : b = 0 := le_antisymm' b 0 h (zero_le' b)
    rw [e]
  | succ n ih =>
    cases b with
    | zero => exact Eq.refl _
    | succ k =>
      rw [succ_sub_succ' n k]
      exact congrArg Nat.succ (ih k (le_of_succ_le_succ' _ _ h))

/-- The prelude's `Int.toNat` (`Kernel.Integers.toNat`), by the same
recursor. -/
noncomputable def intToNat (i : Int) (_ : intLe (Int.ofNat 0) i) : Nat :=
  Int.rec (motive := fun _ => Nat) (fun m => m) (fun _ => 0) i

/-- `b <= a -> to_nat(a - b) + b = a`: the `Nat` a non-negative difference
names, for the linear search. -/
theorem toNat_subNatNat_add (a b : Nat) (h0 : intLe (Int.ofNat 0) (subNatNat a b))
    (h : Nat.le b a) : Nat.add (intToNat (subNatNat a b) h0) b = a := by
  unfold intToNat subNatNat
  rw [sub_eq_zero_of_le' b a h]
  exact sub_add_cancel' a b h

/-! Congruence of equality over types in `Sort 1`, for the equation of a
logic fn lowered to fuel recursion (`elab.logic.fuel`): its body over two
equal recursive results is equal. -/

theorem congrArg' (α β : Type) (f : α → β) (a b : α) (h : a = b) : f a = f b :=
  Eq.rec (motive := fun y _ => f a = f y) (Eq.refl (f a)) h

theorem congrFun' (α β : Type) (f g : α → β) (h : f = g) (a : α) : f a = g a :=
  Eq.rec (motive := fun k _ => f a = k a) (Eq.refl (f a)) h

theorem congrFunP' (α : Prop) (β : Type) (f g : α → β) (h : f = g) (a : α) : f a = g a :=
  Eq.rec (motive := fun k _ => f a = k a) (Eq.refl (f a)) h

theorem congr' (α β : Type) (f g : α → β) (a b : α) (h : f = g) (k : a = b) : f a = g b :=
  Eq.trans (congrFun' α β f g h a) (congrArg' α β g a b k)

/-- `n != 0 -> 1 <= n`. -/
theorem pos_of_ne_zero' (n : Nat) (h : n = 0 → False) : Nat.le 1 n := by
  cases n with
  | zero => exact False.elim (h (Eq.refl 0))
  | succ k => exact succ_le_succ' 0 k (zero_le' k)

#export_definitions exported [
  "Int.subNatNat_nonneg", subNatNat_nonneg; "Int.mul_ofNat_nonneg", mul_ofNat_nonneg;
  "Int.tmod_nonneg", tmod_nonneg;
  "Nat.lt_le", lt_le; "Nat.le_trans", le_trans; "Nat.sub_le", sub_le; "Nat.le_add", le_add; "Nat.pred_le", pred_le;
  "Nat.zero_le'", zero_le'; "Nat.le_add_comm", le_add_comm;
  "Nat.le_chain", le_chain; "Nat.le_shift", le_shift; "Nat.le_of_eq'", le_of_eq'; "Nat.ge_of_eq'", ge_of_eq';
  "Nat.le_antisymm'", le_antisymm'; "Int.toNat_subNatNat_add", toNat_subNatNat_add;
  "Nat.pos_of_ne_zero'", pos_of_ne_zero'; "Nat.succ_le_succ'", succ_le_succ'; "Nat.le_of_not_lt", le_of_not_lt;
  "Nat.not_succ_le_zero'", not_succ_le_zero'; "Nat.le_of_succ_le_succ'", le_of_succ_le_succ';
  "Eq.congrArg'", congrArg'; "Eq.congrFun'", congrFun'; "Eq.congrFunP'", congrFunP'; "Eq.congr'", congr']

/-- The exported lemmas, each after the library constants it uses. -/
def definitions : List ProofKernel.Definition := Exported.parse exported

end Proverb.CoreSpec.NatLemmas
