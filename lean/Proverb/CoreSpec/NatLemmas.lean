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

/-- `b <= a -> (a - b : Int) = a - b` with the right side on `Nat`: a
non-negative difference of naturals is the natural difference (`logic.int`). -/
theorem subNatNat_ofNat (a b : Nat) (h : Nat.le b a) : subNatNat a b = Int.ofNat (Nat.sub a b) := by
  unfold subNatNat
  rw [sub_eq_zero_of_le' b a h]
  exact Eq.refl _

/-- `0 <= x -> x % m = to_nat(x) % m` with the right side on `Nat`: the
remainder of a non-negative `Int` by a natural is the natural remainder
(`ops.int.div`). -/
theorem tmod_ofNat (x : Int) (m : Nat) (h : intLe (Int.ofNat 0) x) :
    intTmod x (Int.ofNat m) = Int.ofNat (Nat.mod (intToNat x h) m) := by
  cases x with
  | ofNat k => exact Eq.refl _
  | negSucc k => exact False.elim h

/-! Congruence of equality over types in `Sort 1`, for the equation of a
logic fn lowered to fuel recursion (`logic.fn.total`): its body over two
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

/-! ## Division and remainder

`Nat.div` and `Nat.mod` are the prelude's definitions (`Kernel.Integers`),
by recursion on a fuel that doubles the divisor at each step, so that a
quotient of numerals unfolds in as many steps as the quotient has bits.
These are their mirrors, with the same bodies, and the facts proof search
uses: the remainder is below a positive divisor, and `n = (n / m) * m + n % m`.
-/

/-- The prelude's `Nat.modGo`. -/
noncomputable def modGo (fuel : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun n _ => n)
    (fun _ ih n m => Bool.rec (motive := fun _ => Nat)
      ((fun r => Bool.rec (motive := fun _ => Nat) r (Nat.sub r m) (Nat.ble m r)) (ih n (Nat.mul 2 m)))
      n (Nat.ble (Nat.succ n) m)) fuel

/-- The prelude's `Nat.divGo`. -/
noncomputable def divGo (fuel : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ ih n m => Bool.rec (motive := fun _ => Nat)
      ((fun q => Nat.add (Nat.mul q 2)
          (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.ble m (Nat.sub n (Nat.mul q (Nat.mul 2 m))))))
        (ih n (Nat.mul 2 m)))
      0 (Nat.ble (Nat.succ n) m)) fuel

noncomputable def natMod (n m : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (modGo (Nat.succ n) n m) n (Nat.beq m 0)

noncomputable def natDiv (n m : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (divGo (Nat.succ n) n m) 0 (Nat.beq m 0)

theorem ble_true_le (a b : Nat) (h : Nat.ble a b = true) : Nat.le a b := by
  induction a generalizing b with
  | zero => exact zero_le' b
  | succ k ih =>
    cases b with
    | zero => exact Bool.noConfusion h
    | succ m => exact succ_le_succ' _ _ (ih m h)

theorem ble_false_lt (a b : Nat) (h : Nat.ble a b = false) : Nat.le (Nat.succ b) a := by
  induction a generalizing b with
  | zero => exact Bool.noConfusion h
  | succ k ih =>
    cases b with
    | zero => exact succ_le_succ' _ _ (zero_le' k)
    | succ m => exact succ_le_succ' _ _ (ih m h)

theorem two_mul' (m : Nat) : Nat.mul 2 m = Nat.add m m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show Nat.succ (Nat.succ (Nat.mul 2 k)) = Nat.succ (Nat.add (Nat.succ k) k)
    rw [ih, succ_add']

/-- Doubling the divisor keeps it positive. -/
theorem double_pos (m : Nat) (hm : Nat.le 1 m) : Nat.le 1 (Nat.mul 2 m) := by
  rw [two_mul']; exact le_trans _ _ _ hm (le_add m m)

/-- One step's fuel suffices for the next, at the doubled divisor. -/
theorem fuel_double (k n m : Nat) (hm : Nat.le 1 m) (hf : Nat.le (Nat.succ n) (Nat.add (Nat.succ k) m)) :
    Nat.le (Nat.succ n) (Nat.add k (Nat.mul 2 m)) := by
  rw [two_mul', ← add_assoc']
  refine le_trans _ _ _ hf ?_
  rw [succ_add']
  exact add_le_add_left' _ _ _ hm

/-- A remainder below `2m`, reduced once by `m`, is below `m`. -/
theorem reduce_lt (r m : Nat) (hr : Nat.le (Nat.succ r) (Nat.mul 2 m)) :
    Nat.le (Nat.succ (Bool.rec (motive := fun _ => Nat) r (Nat.sub r m) (Nat.ble m r))) m := by
  have hr' : Nat.le (Nat.succ r) (Nat.add m m) :=
    Eq.subst (motive := fun x => Nat.le (Nat.succ r) x) (two_mul' m) hr
  cases hc : Nat.ble m r with
  | false => exact ble_false_lt _ _ hc
  | true =>
    have hle := ble_true_le _ _ hc
    apply le_of_add_le_add_right' _ _ m
    show Nat.le (Nat.add (Nat.succ (Nat.sub r m)) m) (Nat.add m m)
    rw [succ_add', sub_add_cancel' _ _ hle]
    exact hr'

theorem modGo_lt (k n m : Nat) (hm : Nat.le 1 m) (hf : Nat.le (Nat.succ n) (Nat.add k m)) :
    Nat.le (Nat.succ (modGo k n m)) m := by
  induction k generalizing m with
  | zero =>
    show Nat.le (Nat.succ n) m
    rw [zero_add'] at hf
    exact hf
  | succ k ih =>
    show Nat.le (Nat.succ (Bool.rec (motive := fun _ => Nat)
      ((fun r => Bool.rec (motive := fun _ => Nat) r (Nat.sub r m) (Nat.ble m r)) (modGo k n (Nat.mul 2 m)))
      n (Nat.ble (Nat.succ n) m))) m
    cases hb : Nat.ble (Nat.succ n) m with
    | true => exact ble_true_le _ _ hb
    | false => exact reduce_lt _ _ (ih (Nat.mul 2 m) (double_pos m hm) (fuel_double k n m hm hf))


theorem zero_mul' (m : Nat) : Nat.mul 0 m = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => exact ih

theorem mul_add' (a b c : Nat) : Nat.mul a (Nat.add b c) = Nat.add (Nat.mul a b) (Nat.mul a c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    show Nat.add (Nat.mul a (Nat.add b k)) a = Nat.add (Nat.mul a b) (Nat.add (Nat.mul a k) a)
    rw [ih, add_assoc']

theorem mul_assoc' (a b c : Nat) : Nat.mul (Nat.mul a b) c = Nat.mul a (Nat.mul b c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    show Nat.add (Nat.mul (Nat.mul a b) k) (Nat.mul a b) = Nat.mul a (Nat.add (Nat.mul b k) b)
    rw [ih, mul_add']

theorem succ_mul' (a b : Nat) : Nat.mul (Nat.succ a) b = Nat.add (Nat.mul a b) b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    show Nat.add (Nat.mul (Nat.succ a) k) (Nat.succ a) = Nat.succ (Nat.add (Nat.add (Nat.mul a k) a) k)
    rw [ih]
    show Nat.succ (Nat.add (Nat.add (Nat.mul a k) k) a) = Nat.succ (Nat.add (Nat.add (Nat.mul a k) a) k)
    rw [add_assoc', add_assoc', add_comm' k a]

theorem add_sub_cancel_left' (a b : Nat) : Nat.sub (Nat.add a b) a = b := by
  rw [add_comm' a b]
  induction a with
  | zero => rfl
  | succ k ih =>
    show Nat.sub (Nat.succ (Nat.add b k)) (Nat.succ k) = b
    rw [succ_sub_succ']
    exact ih

/-- One step of division: from `n = q * 2m + r`, the step's quotient
and remainder. -/
theorem reduce_eq (n q r m : Nat) (e : n = Nat.add (Nat.mul q (Nat.mul 2 m)) r) :
    n = Nat.add (Nat.mul (Nat.add (Nat.mul q 2) (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.ble m r))) m)
      (Bool.rec (motive := fun _ => Nat) r (Nat.sub r m) (Nat.ble m r)) := by
  have ma : Nat.mul (Nat.mul q 2) m = Nat.mul q (Nat.mul 2 m) := mul_assoc' _ _ _
  cases hc : Nat.ble m r with
  | false =>
    show n = Nat.add (Nat.mul (Nat.mul q 2) m) r
    rw [ma]
    exact e
  | true =>
    have hle := ble_true_le _ _ hc
    show n = Nat.add (Nat.mul (Nat.succ (Nat.mul q 2)) m) (Nat.sub r m)
    rw [succ_mul', ma, add_assoc', add_comm' m, sub_add_cancel' _ _ hle]
    exact e

/-- `n - q * d` is the remainder `r` when `n = q * d + r`. -/
theorem sub_of_eq (n q d r : Nat) (e : n = Nat.add (Nat.mul q d) r) : Nat.sub n (Nat.mul q d) = r :=
  (congrArg (fun x => Nat.sub x (Nat.mul q d)) e).trans (add_sub_cancel_left' _ _)

theorem divmod_eq (k n m : Nat) (hm : Nat.le 1 m) (hf : Nat.le (Nat.succ n) (Nat.add k m)) :
    n = Nat.add (Nat.mul (divGo k n m) m) (modGo k n m) := by
  induction k generalizing m with
  | zero =>
    show n = Nat.add (Nat.mul 0 m) n
    rw [zero_mul', zero_add']
  | succ k ih =>
    show n = Nat.add (Nat.mul (Bool.rec (motive := fun _ => Nat)
      ((fun q => Nat.add (Nat.mul q 2)
          (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.ble m (Nat.sub n (Nat.mul q (Nat.mul 2 m))))))
        (divGo k n (Nat.mul 2 m)))
      0 (Nat.ble (Nat.succ n) m)) m)
      (Bool.rec (motive := fun _ => Nat)
      ((fun r => Bool.rec (motive := fun _ => Nat) r (Nat.sub r m) (Nat.ble m r)) (modGo k n (Nat.mul 2 m)))
      n (Nat.ble (Nat.succ n) m))
    cases hb : Nat.ble (Nat.succ n) m with
    | true =>
      show n = Nat.add (Nat.mul 0 m) n
      rw [zero_mul', zero_add']
    | false =>
      have e := ih (Nat.mul 2 m) (double_pos m hm) (fuel_double k n m hm hf)
      show n = Nat.add (Nat.mul (Nat.add (Nat.mul (divGo k n (Nat.mul 2 m)) 2)
          (Bool.rec (motive := fun _ => Nat) 0 1
            (Nat.ble m (Nat.sub n (Nat.mul (divGo k n (Nat.mul 2 m)) (Nat.mul 2 m)))))) m)
        (Bool.rec (motive := fun _ => Nat) (modGo k n (Nat.mul 2 m))
          (Nat.sub (modGo k n (Nat.mul 2 m)) m) (Nat.ble m (modGo k n (Nat.mul 2 m))))
      rw [sub_of_eq _ _ _ _ e]
      exact reduce_eq _ _ _ _ e

theorem mod_lt (n m : Nat) (hm : Nat.le 1 m) : Nat.le (Nat.succ (natMod n m)) m := by
  cases m with
  | zero => exact False.elim (not_succ_le_zero' 0 hm)
  | succ j =>
    show Nat.le (Nat.succ (modGo (Nat.succ n) n (Nat.succ j))) (Nat.succ j)
    exact modGo_lt _ _ _ hm (le_add _ _)

theorem div_mod_eq (n m : Nat) : n = Nat.add (Nat.mul (natDiv n m) m) (natMod n m) := by
  cases m with
  | zero =>
    show n = Nat.add (Nat.mul 0 0) n
    exact (zero_add' n).symm
  | succ j =>
    show n = Nat.add (Nat.mul (divGo (Nat.succ n) n (Nat.succ j)) (Nat.succ j)) (modGo (Nat.succ n) n (Nat.succ j))
    exact divmod_eq _ _ _ (succ_le_succ' 0 j (zero_le' j)) (le_add _ _)

theorem le_mul_succ' (q j : Nat) : Nat.le q (Nat.mul q (Nat.succ j)) := by
  show Nat.le q (Nat.add (Nat.mul q j) q)
  rw [add_comm']
  exact le_add _ _

/-- A quotient is at most its dividend; with `n / 0 = 0`, for every divisor. -/
theorem div_le (n m : Nat) : Nat.le (natDiv n m) n := by
  cases m with
  | zero => exact zero_le' n
  | succ j =>
    have e := div_mod_eq n (Nat.succ j)
    exact le_trans _ _ _ (le_mul_succ' _ _) (le_trans _ _ _ (le_add _ (natMod n (Nat.succ j))) (le_of_eq' _ _ e.symm))

/-- A remainder is at most its dividend, for every divisor. -/
theorem mod_le (n m : Nat) : Nat.le (natMod n m) n := by
  have e := div_mod_eq n m
  have k : Nat.le (natMod n m) (Nat.add (Nat.mul (natDiv n m) m) (natMod n m)) := by
    rw [add_comm']
    exact le_add _ _
  exact le_trans _ _ _ k (le_of_eq' _ _ e.symm)

/-- The prelude's `Int.lt` (`Kernel.Integers.order`), by the same
recursors. -/
noncomputable def intLt (a b : Int) : Prop :=
  Int.rec (motive := fun _ => Prop)
    (fun m => Int.rec (motive := fun _ => Prop) (fun n => Nat.le (Nat.succ m) n) (fun _ => False) b)
    (fun m => Int.rec (motive := fun _ => Prop) (fun _ => True) (fun n => Nat.le (Nat.succ n) m) b) a

/-- An `Int` with `-h <= e < h` fits a signed snapshot whose sign bit is
worth `h`: its magnitude (`n` for `ofNat n` and `negSucc n`) is at most
`h - 1`. -/
theorem fits_of_bounds (h : Nat) (e : Int) (lo : intLe (Int.negSucc (Nat.pred h)) e)
    (hi : intLt e (Int.ofNat h)) :
    Nat.le (Int.rec (motive := fun _ => Nat) (fun n => n) (fun n => n) e) (Nat.pred h) := by
  cases e with
  | ofNat n => exact pred_le_pred' _ _ hi
  | negSucc n => exact lo

/-! ## The signed wrapping value

`((e + h) % m + m) % m - h` with `m = 2h` (`ops.int` wrapping rules), the
value a signed wrapping operation gives for its exact result `e`, fits the
signed snapshot whose sign bit is worth `h`. -/

/-- The prelude's `Int.negOfNat`. -/
noncomputable def intNegOfNat (n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) (Int.ofNat 0) (fun k _ => Int.negSucc k) n

/-- The prelude's `Int.neg`. -/
noncomputable def intNeg (a : Int) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => intNegOfNat m) (fun m => Int.ofNat (Nat.succ m)) a

/-- The prelude's `Int.add`. -/
noncomputable def intAdd (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.add m n))
      (fun n => subNatNat m (Nat.succ n)) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => subNatNat n (Nat.succ m))
      (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a

/-- The prelude's `Int.sub`. -/
noncomputable def intSub (a b : Int) : Int := intAdd a (intNeg b)

/-- The prelude's `Int.tmod`, over the prelude's `Nat.mod` (`intTmod` is
the same over Lean's, which the exporter also names `Nat.mod`). -/
noncomputable def intTmod' (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (natMod m n))
      (fun n => Int.ofNat (natMod m (Nat.succ n))) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => intNegOfNat (natMod (Nat.succ m) n))
      (fun n => intNegOfNat (natMod (Nat.succ m) (Nat.succ n))) b) a

/-- `a <= b + c -> a - b <= c`. -/
theorem sub_le_of_le_add' (a b c : Nat) (h : Nat.le a (Nat.add b c)) : Nat.le (Nat.sub a b) c := by
  induction b generalizing a with
  | zero => exact le_trans _ _ _ h (le_of_eq' _ _ (zero_add' c))
  | succ k ih =>
    cases a with
    | zero => exact le_trans _ _ _ (le_of_eq' _ _ (sub_eq_zero_of_le' 0 _ (zero_le' _))) (zero_le' c)
    | succ n =>
      rw [succ_sub_succ']
      apply ih
      rw [succ_add'] at h
      exact le_of_succ_le_succ' _ _ h

/-- `r < 2h -> |r - h| <= h - 1`: the last step, subtracting the sign
bit's worth from a residue. -/
theorem wrap_last (h m r : Nat) (hm : Nat.add h h = m) (h1 : Nat.le 1 h) (hr : Nat.le (Nat.succ r) m) :
    Nat.le (Int.rec (motive := fun _ => Nat) (fun n => n) (fun n => n) (intSub (Int.ofNat r) (Int.ofNat h)))
      (Nat.pred h) := by
  cases h with
  | zero => exact False.elim (not_succ_le_zero' 0 h1)
  | succ k =>
    show Nat.le (Int.rec (motive := fun _ => Nat) (fun n => n) (fun n => n) (subNatNat r (Nat.succ k))) k
    unfold subNatNat
    cases e : Nat.sub (Nat.succ k) r with
    | zero =>
      show Nat.le (Nat.sub r (Nat.succ k)) k
      apply sub_le_of_le_add'
      rw [← hm] at hr
      exact le_of_succ_le_succ' r (Nat.add (Nat.succ k) k) hr
    | succ t =>
      show Nat.le t k
      have k2 := sub_le (Nat.succ k) r
      rw [e] at k2
      exact le_of_succ_le_succ' _ _ k2

/-- `0 < m`, from `m = h + h` and `1 <= h`. -/
theorem double_pos' (h m : Nat) (hm : Nat.add h h = m) (h1 : Nat.le 1 h) : Nat.le 1 m := by
  rw [← hm]
  exact le_trans _ _ _ h1 (le_add h h)

/-- The signed wrapping value of any `z` (`z = e + h`) fits: its residue
modulo `m` is made non-negative, and `h` taken off. -/
theorem wrap_fits (h m : Nat) (hm : Nat.add h h = m) (h1 : Nat.le 1 h) (z : Int) :
    Nat.le (Int.rec (motive := fun _ => Nat) (fun n => n) (fun n => n)
      (intSub (intTmod' (intAdd (intTmod' z (Int.ofNat m)) (Int.ofNat m)) (Int.ofNat m)) (Int.ofNat h)))
      (Nat.pred h) := by
  have mpos := double_pos' h m hm h1
  cases z with
  | ofNat k =>
    exact wrap_last h m (natMod (Nat.add (natMod k m) m) m) hm h1 (mod_lt _ _ mpos)
  | negSucc k =>
    show Nat.le (Int.rec (motive := fun _ => Nat) (fun n => n) (fun n => n)
      (intSub (intTmod' (intAdd (intNegOfNat (natMod (Nat.succ k) m)) (Int.ofNat m)) (Int.ofNat m))
        (Int.ofNat h))) (Nat.pred h)
    have jlt := mod_lt (Nat.succ k) m mpos
    cases e : natMod (Nat.succ k) m with
    | zero => exact wrap_last h m (natMod (Nat.add 0 m) m) hm h1 (mod_lt _ _ mpos)
    | succ t =>
      rw [e] at jlt
      show Nat.le (Int.rec (motive := fun _ => Nat) (fun n => n) (fun n => n)
        (intSub (intTmod' (subNatNat m (Nat.succ t)) (Int.ofNat m)) (Int.ofNat h))) (Nat.pred h)
      rw [subNatNat_ofNat m (Nat.succ t) (lt_le _ _ jlt)]
      exact wrap_last h m (natMod (Nat.sub m (Nat.succ t)) m) hm h1 (mod_lt _ _ mpos)

/-! ## Bit operations

The prelude's `Nat.bitwiseGo` and the three operations over it, and the
bound every snapshot of a `&`, `|` or `^` result needs: below `2^W` when
both operands are. -/

/-- The prelude's `pow2`. -/
noncomputable def pow2' (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun _ acc => Nat.mul 2 acc) n

/-- The prelude's `Nat.bitwiseGo`. -/
noncomputable def bitwiseGo (f : Nat → Nat → Nat) (fuel : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ ih a b => Bool.rec (motive := fun _ => Nat)
      (Nat.add (Nat.mul 2 (ih (natDiv a 2) (natDiv b 2))) (f (natMod a 2) (natMod b 2)))
      0 (Nat.beq (Nat.add a b) 0)) fuel

noncomputable def natLand (a b : Nat) : Nat :=
  bitwiseGo (fun p q => Nat.mul p q) (Nat.succ (Nat.add a b)) a b
noncomputable def natLor (a b : Nat) : Nat :=
  bitwiseGo (fun p q => Nat.sub (Nat.add p q) (Nat.mul p q)) (Nat.succ (Nat.add a b)) a b
noncomputable def natXor (a b : Nat) : Nat :=
  bitwiseGo (fun p q => Nat.sub (Nat.add p q) (Nat.mul 2 (Nat.mul p q))) (Nat.succ (Nat.add a b)) a b

theorem pow2_pos (w : Nat) : Nat.le 1 (pow2' w) := by
  induction w with
  | zero => exact Nat.le.refl
  | succ k ih => exact double_pos _ ih

theorem eq_zero_of_lt_one (a : Nat) (h : Nat.le (Nat.succ a) 1) : a = 0 :=
  le_antisymm' a 0 (le_of_succ_le_succ' a 0 h) (zero_le' a)

/-- A bit, `0` or `1`, by cases. -/
theorem bit_cases (p : Nat) (h : Nat.le (Nat.succ p) 2) (P : Nat → Prop) (z : P 0) (o : P 1) : P p := by
  cases p with
  | zero => exact z
  | succ k =>
    have e : k = 0 := eq_zero_of_lt_one k (le_of_succ_le_succ' _ _ h)
    rw [e]
    exact o

theorem mul_two' (q : Nat) : Nat.mul q 2 = Nat.add q q := by
  show Nat.add (Nat.add (Nat.mul q 0) q) q = Nat.add q q
  show Nat.add (Nat.add 0 q) q = Nat.add q q
  rw [zero_add']

/-- Halving keeps below `2^w` what was below `2^(w+1)`. -/
theorem half_lt (a P : Nat) (h : Nat.le (Nat.succ a) (Nat.mul 2 P)) :
    Nat.le (Nat.succ (natDiv a 2)) P := by
  cases hb : Nat.ble (Nat.succ (natDiv a 2)) P with
  | true => exact ble_true_le _ _ hb
  | false =>
    have k : Nat.le P (natDiv a 2) := le_of_succ_le_succ' _ _ (ble_false_lt _ _ hb)
    have e := div_mod_eq a 2
    rw [mul_two'] at e
    have k2 : Nat.le (Nat.add P P) a :=
      le_trans _ _ _ (add_le_add_right' _ _ P k)
        (le_trans _ _ _ (add_le_add_left' (natDiv a 2) _ _ k)
          (le_trans _ _ _ (le_add _ (natMod a 2)) (le_of_eq' _ _ e.symm)))
    rw [two_mul'] at h
    exact False.elim (not_succ_le_self' a (le_trans _ _ _ h k2))

/-- `bit + 2g` stays below `2P` when the bit is below `2` and `g` below `P`. -/
theorem bit_add_lt (bit g P : Nat) (hb : Nat.le (Nat.succ bit) 2) (hg : Nat.le (Nat.succ g) P) :
    Nat.le (Nat.succ (Nat.add bit (Nat.mul 2 g))) (Nat.mul 2 P) := by
  rw [two_mul', two_mul', add_comm']
  have k : Nat.le (Nat.add (Nat.add g g) bit) (Nat.add (Nat.add g g) 1) :=
    add_le_add_left' _ _ _ (le_of_succ_le_succ' _ _ hb)
  have e : Nat.add (Nat.succ g) (Nat.succ g) = Nat.succ (Nat.succ (Nat.add g g)) := by
    show Nat.succ (Nat.add (Nat.succ g) g) = Nat.succ (Nat.succ (Nat.add g g))
    rw [succ_add']
  exact le_trans _ _ _ (succ_le_succ' _ _ k)
    (le_trans _ _ _ (ge_of_eq' _ _ e) (le_trans _ _ _ (add_le_add_right' _ _ _ hg) (add_le_add_left' _ _ _ hg)))

/-- A bitwise operation whose bit function keeps bits bits is below `2^w`
when both operands are, for every fuel. -/
theorem bitwise_lt (f : Nat → Nat → Nat)
    (hf : ∀ p q, Nat.le (Nat.succ p) 2 → Nat.le (Nat.succ q) 2 → Nat.le (Nat.succ (f p q)) 2)
    (fuel : Nat) : ∀ (w a b : Nat), Nat.le (Nat.succ a) (pow2' w) → Nat.le (Nat.succ b) (pow2' w) →
      Nat.le (Nat.succ (bitwiseGo f fuel a b)) (pow2' w) := by
  induction fuel with
  | zero => intro w a b _ _; exact pow2_pos w
  | succ k ih =>
    intro w a b ha hb
    show Nat.le (Nat.succ (Bool.rec (motive := fun _ => Nat)
      (Nat.add (Nat.mul 2 (bitwiseGo f k (natDiv a 2) (natDiv b 2))) (f (natMod a 2) (natMod b 2)))
      0 (Nat.beq (Nat.add a b) 0))) (pow2' w)
    cases hz : Nat.beq (Nat.add a b) 0 with
    | true => exact pow2_pos w
    | false =>
      cases w with
      | zero =>
        have ea : a = 0 := eq_zero_of_lt_one a ha
        have eb : b = 0 := eq_zero_of_lt_one b hb
        rw [ea, eb] at hz
        exact Bool.noConfusion hz
      | succ j =>
        have two : Nat.le 1 2 := succ_le_succ' 0 1 (zero_le' 1)
        rw [add_comm']
        exact bit_add_lt _ _ _ (hf _ _ (mod_lt a 2 two) (mod_lt b 2 two))
          (ih j _ _ (half_lt a _ ha) (half_lt b _ hb))

theorem land_bit (p q : Nat) (hp : Nat.le (Nat.succ p) 2) (hq : Nat.le (Nat.succ q) 2) :
    Nat.le (Nat.succ (Nat.mul p q)) 2 :=
  bit_cases p hp (fun p => Nat.le (Nat.succ (Nat.mul p q)) 2)
    (bit_cases q hq (fun q => Nat.le (Nat.succ (Nat.mul 0 q)) 2) (ble_true_le _ _ rfl) (ble_true_le _ _ rfl))
    (bit_cases q hq (fun q => Nat.le (Nat.succ (Nat.mul 1 q)) 2) (ble_true_le _ _ rfl) (ble_true_le _ _ rfl))

theorem lor_bit (p q : Nat) (hp : Nat.le (Nat.succ p) 2) (hq : Nat.le (Nat.succ q) 2) :
    Nat.le (Nat.succ (Nat.sub (Nat.add p q) (Nat.mul p q))) 2 :=
  bit_cases p hp (fun p => Nat.le (Nat.succ (Nat.sub (Nat.add p q) (Nat.mul p q))) 2)
    (bit_cases q hq (fun q => Nat.le (Nat.succ (Nat.sub (Nat.add 0 q) (Nat.mul 0 q))) 2) (ble_true_le _ _ rfl) (ble_true_le _ _ rfl))
    (bit_cases q hq (fun q => Nat.le (Nat.succ (Nat.sub (Nat.add 1 q) (Nat.mul 1 q))) 2) (ble_true_le _ _ rfl) (ble_true_le _ _ rfl))

theorem xor_bit (p q : Nat) (hp : Nat.le (Nat.succ p) 2) (hq : Nat.le (Nat.succ q) 2) :
    Nat.le (Nat.succ (Nat.sub (Nat.add p q) (Nat.mul 2 (Nat.mul p q)))) 2 :=
  bit_cases p hp (fun p => Nat.le (Nat.succ (Nat.sub (Nat.add p q) (Nat.mul 2 (Nat.mul p q)))) 2)
    (bit_cases q hq (fun q => Nat.le (Nat.succ (Nat.sub (Nat.add 0 q) (Nat.mul 2 (Nat.mul 0 q)))) 2) (ble_true_le _ _ rfl) (ble_true_le _ _ rfl))
    (bit_cases q hq (fun q => Nat.le (Nat.succ (Nat.sub (Nat.add 1 q) (Nat.mul 2 (Nat.mul 1 q)))) 2) (ble_true_le _ _ rfl) (ble_true_le _ _ rfl))

theorem land_lt (w a b : Nat) (ha : Nat.le (Nat.succ a) (pow2' w)) (hb : Nat.le (Nat.succ b) (pow2' w)) :
    Nat.le (Nat.succ (natLand a b)) (pow2' w) :=
  bitwise_lt _ land_bit _ w a b ha hb

/-- `2h + s` is at most `a` when `h` is at most `a / 2` and `s` at most
`a % 2`. -/
theorem halves_le (h s a : Nat) (hh : Nat.le h (natDiv a 2)) (hs : Nat.le s (natMod a 2)) :
    Nat.le (Nat.add (Nat.mul 2 h) s) a := by
  have e := div_mod_eq a 2
  rw [mul_two'] at e
  rw [two_mul']
  exact le_trans _ _ _ (add_le_add_right' _ _ s (add_le_add_right' _ _ h hh))
    (le_trans _ _ _ (add_le_add_right' _ _ s (add_le_add_left' (natDiv a 2) _ _ hh))
      (le_trans _ _ _ (add_le_add_left' _ _ _ hs) (ge_of_eq' _ _ e)))

/-- A bitwise operation is at most what a choice of its operands is, `g`,
when each of its bits is at most that operand's, for every fuel. -/
theorem bitwise_le (f g : Nat → Nat → Nat)
    (hg : ∀ a b, natDiv (g a b) 2 = g (natDiv a 2) (natDiv b 2))
    (hf : ∀ a b, Nat.le (f (natMod a 2) (natMod b 2)) (natMod (g a b) 2))
    (fuel : Nat) : ∀ a b, Nat.le (bitwiseGo f fuel a b) (g a b) := by
  induction fuel with
  | zero => intro a b; exact zero_le' _
  | succ k ih =>
    intro a b
    show Nat.le (Bool.rec (motive := fun _ => Nat)
      (Nat.add (Nat.mul 2 (bitwiseGo f k (natDiv a 2) (natDiv b 2))) (f (natMod a 2) (natMod b 2)))
      0 (Nat.beq (Nat.add a b) 0)) (g a b)
    cases Nat.beq (Nat.add a b) 0 with
    | true => exact zero_le' _
    | false =>
      refine halves_le _ _ _ ?_ (hf a b)
      rw [hg]
      exact ih _ _

/-- A product of two bits is at most each. -/
theorem bit_mul_le (p q : Nat) (hp : Nat.le (Nat.succ p) 2) (hq : Nat.le (Nat.succ q) 2) :
    Nat.le (Nat.mul p q) p ∧ Nat.le (Nat.mul p q) q :=
  bit_cases p hp (fun p => Nat.le (Nat.mul p q) p ∧ Nat.le (Nat.mul p q) q)
    (bit_cases q hq (fun q => Nat.le (Nat.mul 0 q) 0 ∧ Nat.le (Nat.mul 0 q) q)
      ⟨ble_true_le _ _ rfl, ble_true_le _ _ rfl⟩ ⟨ble_true_le _ _ rfl, ble_true_le _ _ rfl⟩)
    (bit_cases q hq (fun q => Nat.le (Nat.mul 1 q) 1 ∧ Nat.le (Nat.mul 1 q) q)
      ⟨ble_true_le _ _ rfl, ble_true_le _ _ rfl⟩ ⟨ble_true_le _ _ rfl, ble_true_le _ _ rfl⟩)

/-- `a & b <= a`. -/
theorem land_le_left (a b : Nat) : Nat.le (natLand a b) a :=
  have two : Nat.le 1 2 := succ_le_succ' 0 1 (zero_le' 1)
  bitwise_le _ (fun a _ => a) (fun _ _ => rfl)
    (fun a b => (bit_mul_le _ _ (mod_lt a 2 two) (mod_lt b 2 two)).1) _ a b

/-- `a & b <= b`. -/
theorem land_le_right (a b : Nat) : Nat.le (natLand a b) b :=
  have two : Nat.le 1 2 := succ_le_succ' 0 1 (zero_le' 1)
  bitwise_le _ (fun _ b => b) (fun _ _ => rfl)
    (fun a b => (bit_mul_le _ _ (mod_lt a 2 two) (mod_lt b 2 two)).2) _ a b

theorem lor_lt (w a b : Nat) (ha : Nat.le (Nat.succ a) (pow2' w)) (hb : Nat.le (Nat.succ b) (pow2' w)) :
    Nat.le (Nat.succ (natLor a b)) (pow2' w) :=
  bitwise_lt _ lor_bit _ w a b ha hb

theorem xor_lt (w a b : Nat) (ha : Nat.le (Nat.succ a) (pow2' w)) (hb : Nat.le (Nat.succ b) (pow2' w)) :
    Nat.le (Nat.succ (natXor a b)) (pow2' w) :=
  bitwise_lt _ xor_bit _ w a b ha hb

/-! ## Two's complement

`ofBits h r` is the signed value whose bits are `r`, at a width whose sign
bit is worth `h` (`h = 2^(W-1)`): `r` itself below `h`, else `r - 2h`,
written `negSucc (2h - 1 - r)`. It is the prelude's `Int.ofBits`. -/

noncomputable def ofBits (h r : Nat) : Int :=
  Bool.rec (motive := fun _ => Int) (Int.negSucc (Nat.sub (Nat.pred (Nat.add h h)) r)) (Int.ofNat r)
    (Nat.ble (Nat.succ r) h)

theorem sub_pred' (a b : Nat) : Nat.sub (Nat.pred a) b = Nat.pred (Nat.sub a b) := by
  induction b with
  | zero => rfl
  | succ k ih =>
    show Nat.pred (Nat.sub (Nat.pred a) k) = Nat.pred (Nat.pred (Nat.sub a k))
    rw [ih]

theorem sub_le_sub_left' (a b c : Nat) (h : Nat.le b c) : Nat.le (Nat.sub a c) (Nat.sub a b) := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact le_trans _ _ _ (pred_le _) ih

/-- Every `ofBits h r` fits a signed snapshot of that width: its magnitude
(`n` for `ofNat n` and `negSucc n`) is at most `h - 1`. -/
theorem ofBits_fits (h r : Nat) :
    Nat.le (Int.rec (motive := fun _ => Nat) (fun n => n) (fun n => n) (ofBits h r)) (Nat.pred h) := by
  unfold ofBits
  cases hb : Nat.ble (Nat.succ r) h with
  | true => exact pred_le_pred' _ _ (ble_true_le _ _ hb)
  | false =>
    have k : Nat.le h r := le_of_succ_le_succ' _ _ (ble_false_lt _ _ hb)
    show Nat.le (Nat.sub (Nat.pred (Nat.add h h)) r) (Nat.pred h)
    have e : Nat.sub (Nat.pred (Nat.add h h)) h = Nat.pred h := by
      rw [sub_pred', add_sub_cancel_left']
    exact le_trans _ _ _ (sub_le_sub_left' _ _ _ k) (le_of_eq' _ _ e)

/-! ## Signed bit operations

`&`, `|`, `^`, `!` and `>>` on a signed snapshot: the prelude's `Int.land`,
`Int.lor`, `Int.xor`, `Int.lnot` and `Int.fdivNat` (mirrored below by the
same recursors) keep the magnitude (`n` for `ofNat n` and `negSucc n`)
within the bound both operands meet, so the result fits the operands'
type. -/

/-- The magnitude a signed snapshot bounds. -/
noncomputable def mag (e : Int) : Nat := Int.rec (motive := fun _ => Nat) (fun n => n) (fun n => n) e

noncomputable def intLand (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (natLand m n))
      (fun n => Int.ofNat (Nat.sub m (natLand m n))) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.sub n (natLand n m)))
      (fun n => Int.negSucc (natLor m n)) b) a

noncomputable def intLor (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (natLor m n))
      (fun n => Int.negSucc (Nat.sub n (natLand n m))) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.negSucc (Nat.sub m (natLand m n)))
      (fun n => Int.negSucc (natLand m n)) b) a

noncomputable def intXor (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (natXor m n))
      (fun n => Int.negSucc (natXor m n)) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.negSucc (natXor m n))
      (fun n => Int.ofNat (natXor m n)) b) a

noncomputable def intLnot (a : Int) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => Int.negSucc m) (fun m => Int.ofNat m) a

noncomputable def intFdivNat (a : Int) (p : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => Int.ofNat (natDiv m p)) (fun m => Int.negSucc (natDiv m p)) a

theorem lt_of_le_pred' (n h : Nat) (h1 : Nat.le 1 h) (k : Nat.le n (Nat.pred h)) : Nat.le (Nat.succ n) h := by
  cases h with
  | zero => exact False.elim (not_succ_le_zero' 0 h1)
  | succ j => exact succ_le_succ' _ _ k

/-- The prelude's Int.toBits. For a negative input the number after
the sign is the complement of its unsigned representation. -/
noncomputable def toBits (m : Nat) (x : Int) : Nat :=
  Int.rec (motive := fun _ => Nat) (fun n => n) (fun n => Nat.sub (Nat.pred m) n) x

/-- In the negative half of the range, complementing the stored
value recovers the argument of negSucc. -/
theorem signed_negative (h n : Nat) (pos : Nat.le 1 h) (fits : Nat.le n (Nat.pred h)) :
    And (Nat.le (Nat.succ (toBits (Nat.add h h) (Int.negSucc n))) (Nat.add h h))
        (ofBits h (toBits (Nat.add h h) (Int.negSucc n)) = Int.negSucc n) := by
  have whole := le_add h h
  let top := Nat.pred (Nat.add h h)
  let r := Nat.sub top n
  have inTop : Nat.le n top := le_trans _ _ _ fits (pred_le_pred' _ _ whole)
  have dec : Nat.sub top r = n := by
    have e : Nat.add r n = top := sub_add_cancel' _ _ inTop
    exact Eq.trans (congrArg' Nat Nat (fun a => Nat.sub a r) _ _ (Eq.symm e))
      (add_sub_cancel_left' r n)
  have halves : Nat.sub top (Nat.pred h) = h := by
    have e : Nat.add (Nat.pred h) h = top := by
      unfold top
      cases h with
      | zero => rfl
      | succ k =>
        show Nat.add k (Nat.succ k) = Nat.add (Nat.succ k) k
        exact add_comm' _ _
    rw [← e, add_sub_cancel_left']
  have above : Nat.le h r := le_trans _ _ _ (le_of_eq' _ _ (Eq.symm halves))
    (sub_le_sub_left' top _ _ fits)
  refine And.intro (lt_of_le_pred' r _ (le_trans _ _ _ pos whole) (sub_le top n)) ?_
  show ofBits h r = Int.negSucc n
  unfold ofBits
  cases b : Nat.ble (Nat.succ r) h with
  | false => exact congrArg' Nat Int Int.negSucc _ _ dec
  | true =>
    exact False.elim (not_succ_le_self' r (le_trans _ _ _ (ble_true_le _ _ b) above))

/-- A signed input in range has an unsigned encoding in range, and
decoding that encoding recovers the signed input. In particular this
includes the most negative representable value, whose encoding is h. -/
theorem signed_bytes (h : Nat) (x : Int) (pos : Nat.le 1 h)
    (lo : intLe (intSub (Int.ofNat 0) (Int.ofNat h)) x) (hi : intLt x (Int.ofNat h)) :
    And (Nat.le (Nat.succ (toBits (Nat.add h h) x)) (Nat.add h h))
        (ofBits h (toBits (Nat.add h h) x) = x) := by
  have low : intLe (Int.negSucc (Nat.pred h)) x := by
    cases h with
    | zero => exact False.elim (not_succ_le_zero' 0 pos)
    | succ k => exact lo
  have whole := le_add h h
  cases x with
  | ofNat n =>
    have below : Nat.le (Nat.succ n) h := hi
    refine And.intro (le_trans _ _ _ below whole) ?_
    show ofBits h n = Int.ofNat n
    unfold ofBits
    cases b : Nat.ble (Nat.succ n) h with
    | true => rfl
    | false =>
      exact False.elim (not_succ_le_self' h (le_trans _ _ _ (ble_false_lt _ _ b) below))
  | negSucc n => exact signed_negative h n pos low

/-- A valid unsigned input survives signed decoding and re-encoding.
Unlike decoding a signed value's own encoding, this constructs the
value from arbitrary in-range input, including the sign bit alone. -/
theorem bytes_signed (h r : Nat) (bound : Nat.le (Nat.succ r) (Nat.add h h)) :
    toBits (Nat.add h h) (ofBits h r) = r := by
  unfold ofBits
  cases Nat.ble (Nat.succ r) h with
  | true => rfl
  | false =>
    let top := Nat.pred (Nat.add h h)
    let n := Nat.sub top r
    have fit : Nat.le r top := pred_le_pred' _ _ bound
    have sum : Nat.add n r = top := sub_add_cancel' _ _ fit
    show Nat.sub top n = r
    exact Eq.trans (congrArg' Nat Nat (fun a => Nat.sub a n) _ _ (Eq.symm sum))
      (add_sub_cancel_left' n r)

theorem land_fits (k : Nat) (a b : Int) (ha : Nat.le (mag a) (Nat.pred (pow2' k)))
    (hb : Nat.le (mag b) (Nat.pred (pow2' k))) : Nat.le (mag (intLand a b)) (Nat.pred (pow2' k)) := by
  have lt (n : Nat) (h : Nat.le n (Nat.pred (pow2' k))) := lt_of_le_pred' n _ (pow2_pos k) h
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact pred_le_pred' _ _ (land_lt k m n (lt m ha) (lt n hb))
    | negSucc n => exact le_trans _ _ _ (sub_le m (natLand m n)) ha
  | negSucc m =>
    cases b with
    | ofNat n => exact le_trans _ _ _ (sub_le n (natLand n m)) hb
    | negSucc n => exact pred_le_pred' _ _ (lor_lt k m n (lt m ha) (lt n hb))

theorem lor_fits (k : Nat) (a b : Int) (ha : Nat.le (mag a) (Nat.pred (pow2' k)))
    (hb : Nat.le (mag b) (Nat.pred (pow2' k))) : Nat.le (mag (intLor a b)) (Nat.pred (pow2' k)) := by
  have lt (n : Nat) (h : Nat.le n (Nat.pred (pow2' k))) := lt_of_le_pred' n _ (pow2_pos k) h
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact pred_le_pred' _ _ (lor_lt k m n (lt m ha) (lt n hb))
    | negSucc n => exact le_trans _ _ _ (sub_le n (natLand n m)) hb
  | negSucc m =>
    cases b with
    | ofNat n => exact le_trans _ _ _ (sub_le m (natLand m n)) ha
    | negSucc n => exact pred_le_pred' _ _ (land_lt k m n (lt m ha) (lt n hb))

theorem xor_fits (k : Nat) (a b : Int) (ha : Nat.le (mag a) (Nat.pred (pow2' k)))
    (hb : Nat.le (mag b) (Nat.pred (pow2' k))) : Nat.le (mag (intXor a b)) (Nat.pred (pow2' k)) := by
  have lt (n : Nat) (h : Nat.le n (Nat.pred (pow2' k))) := lt_of_le_pred' n _ (pow2_pos k) h
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact pred_le_pred' _ _ (xor_lt k m n (lt m ha) (lt n hb))
    | negSucc n => exact pred_le_pred' _ _ (xor_lt k m n (lt m ha) (lt n hb))
  | negSucc m =>
    cases b with
    | ofNat n => exact pred_le_pred' _ _ (xor_lt k m n (lt m ha) (lt n hb))
    | negSucc n => exact pred_le_pred' _ _ (xor_lt k m n (lt m ha) (lt n hb))

theorem lnot_fits (c : Nat) (a : Int) (ha : Nat.le (mag a) c) : Nat.le (mag (intLnot a)) c := by
  cases a with
  | ofNat m => exact ha
  | negSucc m => exact ha

theorem fdivNat_fits (c p : Nat) (a : Int) (ha : Nat.le (mag a) c) : Nat.le (mag (intFdivNat a p)) c := by
  cases a with
  | ofNat m => exact le_trans _ _ _ (div_le m p) ha
  | negSucc m => exact le_trans _ _ _ (div_le m p) ha

/-! ## Signed negation, division and remainder

A proved `-x`, `x / y` and `x % y` on a signed snapshot give the prelude's
`Int.neg`, `Int.tdiv` and `Int.tmod` (mirrored below by the same
recursors), which keep the magnitude within the bound `c` the operand
meets, except `-MIN` and `MIN / -1`, which the proofs the operations take
rule out (`core.check.prim`). -/

/-- The prelude's `Int.tdiv`. -/
noncomputable def intTdiv' (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (natDiv m n))
      (fun n => intNegOfNat (natDiv m (Nat.succ n))) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => intNegOfNat (natDiv (Nat.succ m) n))
      (fun n => Int.ofNat (natDiv (Nat.succ m) (Nat.succ n))) b) a

/-- `m <= c` and `m != c` give `m + 1 <= c`. -/
theorem succ_le_of_ne' (m c : Nat) (h : Nat.le m c) (ne : m = c → False) : Nat.le (Nat.succ m) c := by
  induction c generalizing m with
  | zero =>
    cases m with
    | zero => exact False.elim (ne (Eq.refl 0))
    | succ k => exact False.elim (not_succ_le_zero' k h)
  | succ d ih =>
    cases m with
    | zero => exact succ_le_succ' 0 d (zero_le' d)
    | succ k =>
      exact succ_le_succ' _ _ (ih k (le_of_succ_le_succ' k d h) (fun e => ne (congrArg' Nat Nat Nat.succ _ _ e)))

/-- `-k` for `k <= c + 1` has magnitude at most `c`. -/
theorem negOfNat_mag (k c : Nat) (h : Nat.le k (Nat.succ c)) : Nat.le (mag (intNegOfNat k)) c := by
  cases k with
  | zero => exact zero_le' c
  | succ j => exact le_of_succ_le_succ' j c h

/-- `-a` keeps the bound `a` meets unless `a` is `-(c + 1)`. -/
theorem neg_fits (c : Nat) (a : Int) (ha : Nat.le (mag a) c) (hne : a = Int.negSucc c → False) :
    Nat.le (mag (intNeg a)) c := by
  cases a with
  | ofNat m => exact negOfNat_mag m c (le_trans _ _ _ ha (Nat.le.step Nat.le.refl))
  | negSucc m => exact succ_le_of_ne' m c ha (fun e => hne (congrArg' Nat Int Int.negSucc _ _ e))

/-- `a % b` keeps the bound `a` meets. -/
theorem tmod_fits (c : Nat) (a b : Int) (ha : Nat.le (mag a) c) : Nat.le (mag (intTmod' a b)) c := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact le_trans _ _ _ (mod_le m n) ha
    | negSucc n => exact le_trans _ _ _ (mod_le m (Nat.succ n)) ha
  | negSucc m =>
    have hs : Nat.le (Nat.succ m) (Nat.succ c) := succ_le_succ' m c ha
    cases b with
    | ofNat n => exact negOfNat_mag _ c (le_trans _ _ _ (mod_le (Nat.succ m) n) hs)
    | negSucc n => exact negOfNat_mag _ c (le_trans _ _ _ (mod_le (Nat.succ m) (Nat.succ n)) hs)

/-- `x / 1` is `x`. -/
theorem div_one' (x : Nat) : natDiv x 1 = x := by
  have r : natMod x 1 = 0 := eq_zero_of_lt_one _ (mod_lt x 1 Nat.le.refl)
  have e := div_mod_eq x 1
  rw [r] at e
  have h2 : Nat.add (Nat.mul (natDiv x 1) 1) 0 = natDiv x 1 := zero_add' _
  exact (Eq.trans e h2).symm

/-- `x / (n + 2)` is at most `x - 1` for `x >= 1`: twice the quotient is at
most `x`. -/
theorem div_two_le (m n : Nat) : Nat.le (natDiv (Nat.succ m) (Nat.succ (Nat.succ n))) m := by
  apply le_of_not_lt
  intro big
  have e := div_mod_eq (Nat.succ m) (Nat.succ (Nat.succ n))
  -- q * (n + 2) = (q * n + q) + q, at least q + q
  have twice : Nat.le (Nat.add (natDiv (Nat.succ m) (Nat.succ (Nat.succ n)))
      (natDiv (Nat.succ m) (Nat.succ (Nat.succ n))))
      (Nat.mul (natDiv (Nat.succ m) (Nat.succ (Nat.succ n))) (Nat.succ (Nat.succ n))) := by
    show Nat.le _ (Nat.add (Nat.add (Nat.mul _ n) _) _)
    exact add_le_add_right' _ _ _ (le_trans _ _ _ (le_of_eq' _ _ (zero_add' _).symm)
      (add_le_add_right' _ _ _ (zero_le' _)))
  have k : Nat.le (Nat.add (natDiv (Nat.succ m) (Nat.succ (Nat.succ n)))
      (natDiv (Nat.succ m) (Nat.succ (Nat.succ n)))) (Nat.succ m) :=
    le_trans _ _ _ twice (le_trans _ _ _ (le_add _ _) (le_of_eq' _ _ e.symm))
  -- with m + 1 <= q: (m + 1) + (m + 1) <= q + q <= m + 1
  have k2 : Nat.le (Nat.add (Nat.succ m) (Nat.succ m)) (Nat.succ m) :=
    le_trans _ _ _ (le_trans _ _ _ (add_le_add_right' _ _ _ big) (add_le_add_left' _ _ _ big)) k
  have k3 : Nat.le (Nat.succ (Nat.succ m)) (Nat.add (Nat.succ m) (Nat.succ m)) := by
    show Nat.le (Nat.succ (Nat.succ m)) (Nat.succ (Nat.add (Nat.succ m) m))
    exact succ_le_succ' _ _ (le_add (Nat.succ m) m)
  exact not_succ_le_self' _ (le_trans _ _ _ k3 k2)

/-- `a / b` keeps the bound `a` meets unless it is `-(c + 1) / -1`. -/
theorem tdiv_fits (c : Nat) (a b : Int) (ha : Nat.le (mag a) c)
    (hne : And (a = Int.negSucc c) (b = Int.negSucc 0) → False) : Nat.le (mag (intTdiv' a b)) c := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact le_trans _ _ _ (div_le m n) ha
    | negSucc n =>
      exact negOfNat_mag _ c (le_trans _ _ _ (div_le m (Nat.succ n))
        (le_trans _ _ _ ha (Nat.le.step Nat.le.refl)))
  | negSucc m =>
    cases b with
    | ofNat n => exact negOfNat_mag _ c (le_trans _ _ _ (div_le (Nat.succ m) n) (succ_le_succ' m c ha))
    | negSucc n =>
      cases n with
      | zero =>
        show Nat.le (natDiv (Nat.succ m) 1) c
        rw [div_one']
        exact succ_le_of_ne' m c ha (fun e => hne (And.intro (congrArg' Nat Int Int.negSucc _ _ e) (Eq.refl _)))
      | succ k => exact le_trans _ _ _ (div_two_le m k) ha

/-! ## Bit counts

The prelude's counts of a value's bits (`Integers.countDef`), and the bound
each snapshot of a count needs: at most the width. -/

/-- The prelude's `Nat.countOnes`. -/
noncomputable def countOnes (w : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih u => Nat.add (ih (natDiv u 2)) (natMod u 2)) w

/-- The prelude's `Nat.bitLength`. -/
noncomputable def bitLength (w : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih u => Bool.rec (motive := fun _ => Nat) (Nat.succ (ih (natDiv u 2))) 0 (Nat.beq u 0)) w

/-- The prelude's `Nat.trailingZeros`. -/
noncomputable def trailingZeros (w : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih u => Bool.rec (motive := fun _ => Nat) 0 (Nat.succ (ih (natDiv u 2)))
      (Nat.beq (natMod u 2) 0)) w

theorem countOnes_le (w : Nat) : ∀ u, Nat.le (countOnes w u) w := by
  induction w with
  | zero => intro _; exact Nat.le.refl
  | succ k ih =>
    intro u
    show Nat.le (Nat.add (countOnes k (natDiv u 2)) (natMod u 2)) (Nat.add k 1)
    have bit : Nat.le (natMod u 2) 1 :=
      le_of_succ_le_succ' _ _ (mod_lt u 2 (succ_le_succ' 0 1 (zero_le' 1)))
    exact le_trans _ _ _ (add_le_add_right' _ _ _ (ih _)) (add_le_add_left' _ _ _ bit)

theorem bitLength_le (w : Nat) : ∀ u, Nat.le (bitLength w u) w := by
  induction w with
  | zero => intro _; exact Nat.le.refl
  | succ k ih =>
    intro u
    show Nat.le (Bool.rec (motive := fun _ => Nat) (Nat.succ (bitLength k (natDiv u 2))) 0
      (Nat.beq u 0)) (Nat.succ k)
    cases Nat.beq u 0 with
    | true => exact zero_le' _
    | false => exact succ_le_succ' _ _ (ih _)

theorem trailingZeros_le (w : Nat) : ∀ u, Nat.le (trailingZeros w u) w := by
  induction w with
  | zero => intro _; exact Nat.le.refl
  | succ k ih =>
    intro u
    show Nat.le (Bool.rec (motive := fun _ => Nat) 0 (Nat.succ (trailingZeros k (natDiv u 2)))
      (Nat.beq (natMod u 2) 0)) (Nat.succ k)
    cases Nat.beq (natMod u 2) 0 with
    | false => exact zero_le' _
    | true => exact succ_le_succ' _ _ (ih _)

/-! The facts of the counts proof search states a `leading_zeros` or a
`trailing_zeros` contract with. -/

theorem bitLength_zero (w : Nat) : bitLength w 0 = 0 := by
  cases w <;> rfl

theorem trailingZeros_zero (w : Nat) : trailingZeros w 0 = w := by
  induction w with
  | zero => rfl
  | succ k ih =>
    show Nat.succ (trailingZeros k (natDiv 0 2)) = Nat.succ k
    have h : natDiv 0 2 = 0 := rfl
    rw [h, ih]

/-- Twice the half is at most the whole. -/
theorem twice_half_le (u : Nat) : Nat.le (Nat.mul 2 (natDiv u 2)) u := by
  have e := div_mod_eq u 2
  rw [mul_two'] at e
  rw [two_mul']
  exact le_trans _ _ _ (le_add _ (natMod u 2)) (le_of_eq' _ _ e.symm)

theorem twice_le (a b : Nat) (h : Nat.le a b) : Nat.le (Nat.mul 2 a) (Nat.mul 2 b) := by
  rw [two_mul', two_mul']
  exact le_trans _ _ _ (add_le_add_right' a b a h) (add_le_add_left' b a b h)

/-- A positive value is at least the power of two below its bit length. -/
theorem bitLength_lower (w : Nat) : ∀ u, Nat.le 1 u → Nat.le (pow2' (Nat.sub (bitLength w u) 1)) u := by
  induction w with
  | zero => intro u h; exact h
  | succ k ih =>
    intro u h
    cases u with
    | zero => exact False.elim (not_succ_le_zero' 0 h)
    | succ n =>
      show Nat.le (pow2' (bitLength k (natDiv (Nat.succ n) 2))) (Nat.succ n)
      have tq := twice_half_le (Nat.succ n)
      have one : Nat.le 1 (Nat.succ n) := succ_le_succ' 0 n (zero_le' n)
      cases hq : natDiv (Nat.succ n) 2 with
      | zero => rw [bitLength_zero]; exact one
      | succ m =>
        rw [hq] at tq
        have ih' := ih (Nat.succ m) (succ_le_succ' 0 m (zero_le' m))
        cases hb : bitLength k (Nat.succ m) with
        | zero => exact one
        | succ b =>
          rw [hb] at ih'
          have ih'' : Nat.le (pow2' b) (Nat.succ m) := ih'
          show Nat.le (Nat.mul 2 (pow2' b)) (Nat.succ n)
          exact le_trans _ _ _ (twice_le _ _ ih'') tq

/-- A value below `2^w` is below two to its bit length. -/
theorem bitLength_upper (w : Nat) : ∀ u, Nat.le (Nat.succ u) (pow2' w) →
    Nat.le (Nat.succ u) (pow2' (bitLength w u)) := by
  induction w with
  | zero => intro u h; exact h
  | succ k ih =>
    intro u h
    cases u with
    | zero => exact Nat.le.refl
    | succ n =>
      show Nat.le (Nat.succ (Nat.succ n)) (Nat.mul 2 (pow2' (bitLength k (natDiv (Nat.succ n) 2))))
      have hh := ih _ (half_lt (Nat.succ n) _ h)
      have two : Nat.le 1 2 := succ_le_succ' 0 1 (zero_le' 1)
      have k2 := bit_add_lt (natMod (Nat.succ n) 2) (natDiv (Nat.succ n) 2) _ (mod_lt _ 2 two) hh
      have e := div_mod_eq (Nat.succ n) 2
      rw [mul_two'] at e
      have e2 : Nat.succ (Nat.succ n) =
          Nat.succ (Nat.add (natMod (Nat.succ n) 2) (Nat.mul 2 (natDiv (Nat.succ n) 2))) := by
        rw [two_mul', add_comm', ← e]
      exact le_trans _ _ _ (le_of_eq' _ _ e2) k2

#export_definitions exported [
  "Int.signed_bytes", signed_bytes; "Int.bytes_signed", bytes_signed;
  "Nat.pow2_pos", pow2_pos; "Nat.mod_lt", mod_lt; "Nat.div_mod_eq", div_mod_eq; "Int.ofBits_fits", ofBits_fits; "Nat.div_le", div_le; "Nat.mod_le", mod_le; "Int.fits_of_bounds", fits_of_bounds; "Int.wrap_fits", wrap_fits;
  "Nat.land_le_left", land_le_left; "Nat.land_le_right", land_le_right;
  "Nat.land_lt", land_lt; "Nat.lor_lt", lor_lt; "Nat.xor_lt", xor_lt;
  "Int.land_fits", land_fits; "Int.lor_fits", lor_fits; "Int.xor_fits", xor_fits; "Int.lnot_fits", lnot_fits;
  "Int.fdivNat_fits", fdivNat_fits;
  "Int.neg_fits", neg_fits; "Int.tmod_fits", tmod_fits; "Int.tdiv_fits", tdiv_fits;
  "Nat.countOnes_le", countOnes_le; "Nat.bitLength_le", bitLength_le; "Nat.trailingZeros_le", trailingZeros_le;
  "Nat.bitLength_zero", bitLength_zero; "Nat.trailingZeros_zero", trailingZeros_zero;
  "Nat.bitLength_lower", bitLength_lower; "Nat.bitLength_upper", bitLength_upper;

  "Int.subNatNat_nonneg", subNatNat_nonneg; "Int.mul_ofNat_nonneg", mul_ofNat_nonneg;
  "Int.tmod_nonneg", tmod_nonneg; "Int.subNatNat_ofNat", subNatNat_ofNat; "Int.tmod_ofNat", tmod_ofNat;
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
