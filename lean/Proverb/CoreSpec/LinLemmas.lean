import Proverb.CoreSpec.NatLemmas

/-!
# The certificates of the `linear` procedure

`logic.hole.linear.certificate`: a fact over `Nat` is restated as a row
`eval env c n + a <= eval env d n + b`, where `env` names the atoms by
index, `c` and `d` give numeral coefficients and `eval env c n` is
`Σ_{j<n} env j * c j`. The `nf_*` lemmas restate terms, `row_*` combine,
restate and tighten rows, and `farkas` refutes the last row. Every side
condition is a decider over numerals (`linGe`, `linSame`, `linScaled`,
`Nat.ble`, `Nat.beq`), so the kernel checks a certificate by computing.
The search that finds the certificate is not trusted.

Proved over the kernel vocabulary and exported like `NatLemmas`.
-/
namespace Proverb.CoreSpec.LinLemmas
open NatLemmas

theorem add_right_comm' (a b c : Nat) : Nat.add (Nat.add a b) c = Nat.add (Nat.add a c) b :=
  ((add_assoc' a b c).trans (congrArg (Nat.add a) (add_comm' b c))).trans (add_assoc' a c b).symm

theorem add_add_add_comm' (a b c d : Nat) :
    Nat.add (Nat.add a b) (Nat.add c d) = Nat.add (Nat.add a c) (Nat.add b d) :=
  (((add_assoc' _ c d).symm.trans (congrArg (fun x => Nat.add x d) (add_right_comm' a b c))).trans
    (add_assoc' _ b d))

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

theorem left_distrib' (k a b : Nat) : Nat.mul k (Nat.add a b) = Nat.add (Nat.mul k a) (Nat.mul k b) := by
  induction b with
  | zero => exact Eq.refl _
  | succ m ih =>
    show Nat.add (Nat.mul k (Nat.add a m)) k = Nat.add (Nat.mul k a) (Nat.add (Nat.mul k m) k)
    exact (congrArg (fun x => Nat.add x k) ih).trans (add_assoc' _ _ k)

theorem mul_left_comm' (a b c : Nat) : Nat.mul a (Nat.mul b c) = Nat.mul b (Nat.mul a c) := by
  induction c with
  | zero => exact Eq.refl _
  | succ m ih =>
    show Nat.mul a (Nat.add (Nat.mul b m) b) = Nat.mul b (Nat.add (Nat.mul a m) a)
    exact ((left_distrib' a _ b).trans (congrArg (fun x => Nat.add x (Nat.mul a b)) ih)).trans
      ((congrArg (Nat.add (Nat.mul b (Nat.mul a m))) (mul_comm' a b)).trans (left_distrib' b _ a).symm)

theorem add_le_add' (a b c d : Nat) (h : Nat.le a b) (k : Nat.le c d) : Nat.le (Nat.add a c) (Nat.add b d) :=
  le_trans _ _ _ (add_le_add_right' _ _ c h) (add_le_add_left' b _ _ k)

theorem mul_le_mul_left' (k a b : Nat) (h : Nat.le a b) : Nat.le (Nat.mul k a) (Nat.mul k b) :=
  Nat.le.rec (motive := fun m _ => Nat.le (Nat.mul k a) (Nat.mul k m)) Nat.le.refl
    (fun {m} _ ih => le_trans _ _ _ ih (le_add (Nat.mul k m) k)) h

theorem false_ne_true' (h : false = true) : False :=
  Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop) True False b) True.intro h

theorem true_ne_false' (h : true = false) : False :=
  Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop) False True b) True.intro h

theorem beq_self' (i : Nat) : Nat.beq i i = true := by
  induction i with
  | zero => exact Eq.refl _
  | succ k ih => exact ih

theorem beq_sound' (a b : Nat) (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact Eq.refl _
    | succ m => exact (false_ne_true' h).elim
  | succ k ih =>
    cases b with
    | zero => exact (false_ne_true' h).elim
    | succ m => exact congrArg Nat.succ (ih m h)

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

theorem le_cancel' (x y k : Nat) (h : Nat.le (Nat.add k x) (Nat.add k y)) : Nat.le x y :=
  le_of_add_le_add_right' x y k
    ((congrArg (fun t => Nat.le t (Nat.add y k)) (add_comm' k x)).mp
      ((congrArg (fun t => Nat.le (Nat.add k x) t) (add_comm' k y)).mp h))

/-! ## Linear forms: `eval env c n = Σ_{j<n} env j * c j` -/

noncomputable def linEval (env c : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j acc => Nat.add acc (Nat.mul (env j) (c j))) n

noncomputable def linZero : Nat → Nat := fun _ => 0
noncomputable def linUnit (i : Nat) : Nat → Nat := fun j => Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq j i)
noncomputable def linAdd (c d : Nat → Nat) : Nat → Nat := fun j => Nat.add (c j) (d j)
noncomputable def linScale (k : Nat) (c : Nat → Nat) : Nat → Nat := fun j => Nat.mul k (c j)

/-- `c j >= d j` for every `j < n`. -/
noncomputable def linGe (c d : Nat → Nat) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j acc => Bool.rec (motive := fun _ => Bool) false (Nat.ble (d j) (c j)) acc) n

/-- `c j + d' j = c' j + d j` for every `j < n`: the same differences. -/
noncomputable def linSame (c d c' d' : Nat → Nat) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j acc => Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.add (c j) (d' j)) (Nat.add (c' j) (d j))) acc) n

/-- `c j = g * c' j` for every `j < n`. -/
noncomputable def linScaled (g : Nat) (c c' : Nat → Nat) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j acc => Bool.rec (motive := fun _ => Bool) false (Nat.beq (c j) (Nat.mul g (c' j))) acc) n

theorem and_left' (a b : Bool) (h : Bool.rec (motive := fun _ => Bool) false b a = true) : a = true := by
  cases a with
  | false => exact h
  | true => exact Eq.refl _

theorem and_right' (a b : Bool) (h : Bool.rec (motive := fun _ => Bool) false b a = true) : b = true := by
  cases a with
  | false => exact (false_ne_true' h).elim
  | true => exact h

theorem eval_zero (env : Nat → Nat) (n : Nat) : linEval env linZero n = 0 := by
  induction n with
  | zero => exact Eq.refl _
  | succ j ih => exact ih

theorem eval_add (env c d : Nat → Nat) (n : Nat) :
    linEval env (linAdd c d) n = Nat.add (linEval env c n) (linEval env d n) := by
  induction n with
  | zero => exact Eq.refl _
  | succ j ih =>
    show Nat.add (linEval env (linAdd c d) j) (Nat.mul (env j) (Nat.add (c j) (d j))) =
      Nat.add (Nat.add (linEval env c j) (Nat.mul (env j) (c j))) (Nat.add (linEval env d j) (Nat.mul (env j) (d j)))
    rw [ih, left_distrib']
    exact add_add_add_comm' _ _ _ _

theorem eval_scale (env c : Nat → Nat) (k n : Nat) :
    linEval env (linScale k c) n = Nat.mul k (linEval env c n) := by
  induction n with
  | zero => exact Eq.refl _
  | succ j ih =>
    show Nat.add (linEval env (linScale k c) j) (Nat.mul (env j) (Nat.mul k (c j))) =
      Nat.mul k (Nat.add (linEval env c j) (Nat.mul (env j) (c j)))
    rw [ih, left_distrib', mul_left_comm']

/-- Terms of index `n` or more do not count. -/
theorem eval_unit_out (env : Nat → Nat) (i n : Nat) (h : Nat.le n i) :
    linEval env (linUnit i) n = 0 := by
  induction n with
  | zero => exact Eq.refl _
  | succ j ih =>
    have hj : Nat.le j i := lt_le _ _ h
    have hb : Nat.beq j i = false := by
      cases e : Nat.beq j i with
      | false => exact Eq.refl _
      | true => exact (not_succ_le_self' i ((congrArg (fun t => Nat.le (Nat.succ t) i) (beq_sound' j i e)).mp h)).elim
    show Nat.add (linEval env (linUnit i) j) (Nat.mul (env j) (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq j i))) = 0
    rw [ih hj, hb]
    exact Eq.refl _

theorem eval_unit (env : Nat → Nat) (i n : Nat) (h : Nat.ble (Nat.succ i) n = true) :
    linEval env (linUnit i) n = env i := by
  induction n with
  | zero => exact (false_ne_true' h).elim
  | succ j ih =>
    show Nat.add (linEval env (linUnit i) j) (Nat.mul (env j) (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq j i))) = env i
    cases e : Nat.beq j i with
    | true =>
      have ji : j = i := beq_sound' j i e
      rw [ji] at *
      rw [eval_unit_out env i i Nat.le.refl]
      exact (zero_add' _).trans (zero_add' _)
    | false =>
      rw [ih ?_]
      · exact Eq.refl _
      · cases f : Nat.ble (Nat.succ i) j with
        | true => exact Eq.refl _
        | false =>
          have a : Nat.le (Nat.succ j) (Nat.succ i) := ble_false' _ _ f
          have b : Nat.le (Nat.succ i) (Nat.succ j) := ble_sound' _ _ h
          have ij : i = j := by
            have := le_antisymm' _ _ a b
            exact (congrArg Nat.pred this).symm
          rw [ij, beq_self'] at e
          exact (true_ne_false' e).elim


theorem ge_eval (env c d : Nat → Nat) (n : Nat) (h : linGe c d n = true) :
    Nat.le (linEval env d n) (linEval env c n) := by
  induction n with
  | zero => exact Nat.le.refl
  | succ j ih =>
    exact add_le_add' _ _ _ _ (ih (and_left' _ _ h))
      (mul_le_mul_left' (env j) _ _ (ble_sound' _ _ (and_right' _ _ h)))

theorem same_eval (env c d c' d' : Nat → Nat) (n : Nat) (h : linSame c d c' d' n = true) :
    Nat.add (linEval env c n) (linEval env d' n) = Nat.add (linEval env c' n) (linEval env d n) := by
  induction n with
  | zero => exact Eq.refl _
  | succ j ih =>
    have e : Nat.add (c j) (d' j) = Nat.add (c' j) (d j) := beq_sound' _ _ (and_right' _ _ h)
    show Nat.add (Nat.add (linEval env c j) (Nat.mul (env j) (c j))) (Nat.add (linEval env d' j) (Nat.mul (env j) (d' j))) =
      Nat.add (Nat.add (linEval env c' j) (Nat.mul (env j) (c' j))) (Nat.add (linEval env d j) (Nat.mul (env j) (d j)))
    rw [add_add_add_comm', add_add_add_comm' (linEval env c' j), ih (and_left' _ _ h),
      ← left_distrib', ← left_distrib', e]

theorem scaled_eval (env c c' : Nat → Nat) (g n : Nat) (h : linScaled g c c' n = true) :
    linEval env c n = Nat.mul g (linEval env c' n) := by
  induction n with
  | zero => exact Eq.refl _
  | succ j ih =>
    have e : c j = Nat.mul g (c' j) := beq_sound' _ _ (and_right' _ _ h)
    show Nat.add (linEval env c j) (Nat.mul (env j) (c j)) =
      Nat.mul g (Nat.add (linEval env c' j) (Nat.mul (env j) (c' j)))
    rw [ih (and_left' _ _ h), e, mul_left_comm', left_distrib']

/-! ## Normal forms: a term is `eval env c n + a` -/

theorem nf_atom (env : Nat → Nat) (n i x : Nat) (hb : Nat.ble (Nat.succ i) n = true) (he : env i = x) :
    x = Nat.add (linEval env (linUnit i) n) 0 :=
  ((eval_unit env i n hb).trans he).symm

theorem nf_lit (env : Nat → Nat) (n k : Nat) : k = Nat.add (linEval env linZero n) k := by
  rw [eval_zero]
  exact (zero_add' k).symm

theorem nf_add (env : Nat → Nat) (n t1 : Nat) (c1 : Nat → Nat) (a1 t2 : Nat) (c2 : Nat → Nat) (a2 : Nat)
    (h1 : t1 = Nat.add (linEval env c1 n) a1) (h2 : t2 = Nat.add (linEval env c2 n) a2) :
    Nat.add t1 t2 = Nat.add (linEval env (linAdd c1 c2) n) (Nat.add a1 a2) := by
  rw [h1, h2, eval_add]
  exact add_add_add_comm' _ _ _ _

theorem nf_mul (env : Nat → Nat) (n k t : Nat) (c : Nat → Nat) (a : Nat)
    (h : t = Nat.add (linEval env c n) a) :
    Nat.mul k t = Nat.add (linEval env (linScale k c) n) (Nat.mul k a) := by
  rw [h, eval_scale]
  exact left_distrib' _ _ _

theorem nf_mul_r (env : Nat → Nat) (n t k : Nat) (c : Nat → Nat) (a : Nat)
    (h : t = Nat.add (linEval env c n) a) :
    Nat.mul t k = Nat.add (linEval env (linScale k c) n) (Nat.mul k a) :=
  (mul_comm' t k).trans (nf_mul env n k t c a h)

theorem nf_succ (env : Nat → Nat) (n t : Nat) (c : Nat → Nat) (a : Nat)
    (h : t = Nat.add (linEval env c n) a) :
    Nat.succ t = Nat.add (linEval env c n) (Nat.succ a) :=
  congrArg Nat.succ h

/-! ## Rows: `eval c + a <= eval d + b` -/

theorem le_nf (env : Nat → Nat) (n l r : Nat) (c : Nat → Nat) (a : Nat) (d : Nat → Nat) (b : Nat)
    (hl : l = Nat.add (linEval env c n) a) (hr : r = Nat.add (linEval env d n) b) (h : Nat.le l r) :
    Nat.le (Nat.add (linEval env c n) a) (Nat.add (linEval env d n) b) := by
  rw [← hl, ← hr]
  exact h

theorem row_sum (env : Nat → Nat) (n : Nat) (c : Nat → Nat) (a : Nat) (d : Nat → Nat) (b : Nat)
    (c' : Nat → Nat) (a' : Nat) (d' : Nat → Nat) (b' : Nat)
    (h : Nat.le (Nat.add (linEval env c n) a) (Nat.add (linEval env d n) b))
    (k : Nat.le (Nat.add (linEval env c' n) a') (Nat.add (linEval env d' n) b')) :
    Nat.le (Nat.add (linEval env (linAdd c c') n) (Nat.add a a'))
      (Nat.add (linEval env (linAdd d d') n) (Nat.add b b')) := by
  rw [eval_add, eval_add, add_add_add_comm', add_add_add_comm' (linEval env d n)]
  exact add_le_add' _ _ _ _ h k

theorem row_scale (env : Nat → Nat) (n k : Nat) (c : Nat → Nat) (a : Nat) (d : Nat → Nat) (b : Nat)
    (h : Nat.le (Nat.add (linEval env c n) a) (Nat.add (linEval env d n) b)) :
    Nat.le (Nat.add (linEval env (linScale k c) n) (Nat.mul k a))
      (Nat.add (linEval env (linScale k d) n) (Nat.mul k b)) := by
  rw [eval_scale, eval_scale, ← left_distrib', ← left_distrib']
  exact mul_le_mul_left' k _ _ h

theorem row_restate (env : Nat → Nat) (n : Nat) (c : Nat → Nat) (a : Nat) (d : Nat → Nat) (b : Nat)
    (c' : Nat → Nat) (a' : Nat) (d' : Nat → Nat) (b' : Nat)
    (hs : linSame c d c' d' n = true) (hk : Nat.beq (Nat.add a b') (Nat.add a' b) = true)
    (h : Nat.le (Nat.add (linEval env c n) a) (Nat.add (linEval env d n) b)) :
    Nat.le (Nat.add (linEval env c' n) a') (Nat.add (linEval env d' n) b') := by
  have e := same_eval env c d c' d' n hs
  have k := beq_sound' _ _ hk
  apply le_cancel' _ _ (Nat.add (linEval env d n) b)
  have r : Nat.add (Nat.add (linEval env d n) b) (Nat.add (linEval env c' n) a') =
      Nat.add (Nat.add (linEval env c n) a) (Nat.add (linEval env d' n) b') := by
    rw [add_add_add_comm', add_comm' (linEval env d n), add_comm' b, ← e, ← k, add_add_add_comm']
  rw [r]
  exact add_le_add_right' _ _ _ h

theorem row_tighten (env : Nat → Nat) (n g : Nat) (c : Nat → Nat) (a : Nat) (d : Nat → Nat) (b : Nat)
    (c' d' : Nat → Nat) (p q : Nat)
    (hc : linScaled g c c' n = true) (hd : linScaled g d d' n = true)
    (hk : Nat.ble (Nat.add (Nat.add (Nat.mul g q) g) a) (Nat.add b (Nat.mul g p)) = false)
    (h : Nat.le (Nat.add (linEval env c n) a) (Nat.add (linEval env d n) b)) :
    Nat.le (Nat.add (linEval env c' n) p) (Nat.add (linEval env d' n) q) := by
  rw [scaled_eval env c c' g n hc, scaled_eval env d d' g n hd] at h
  apply le_of_not_lt
  intro H
  -- g * (v + q + 1) <= g * (u + p)
  have m := mul_le_mul_left' g _ _ H
  rw [show Nat.mul g (Nat.succ (Nat.add (linEval env d' n) q)) =
      Nat.add (Nat.mul g (Nat.add (linEval env d' n) q)) g from Eq.refl _, left_distrib', left_distrib'] at m
  -- add a to both sides, then use h
  have m2 := add_le_add_right' _ _ a m
  rw [add_right_comm' (Nat.mul g (linEval env c' n))] at m2
  have m3 := le_trans _ _ _ m2 (add_le_add_right' _ _ (Nat.mul g p) h)
  rw [add_assoc', add_assoc', add_assoc'] at m3
  have m4 := le_cancel' _ _ _ m3
  rw [← add_assoc'] at m4
  exact not_succ_le_self' _ (le_trans _ _ _ (ble_false' _ _ hk) m4)

theorem farkas (env : Nat → Nat) (n : Nat) (c : Nat → Nat) (a : Nat) (d : Nat → Nat) (b : Nat)
    (hg : linGe c d n = true) (hk : Nat.ble (Nat.succ b) a = true)
    (h : Nat.le (Nat.add (linEval env c n) a) (Nat.add (linEval env d n) b)) : False :=
  not_succ_le_self' _ (le_trans _ _ _ (add_le_add' _ _ _ _ (ge_eval env c d n hg) (ble_sound' _ _ hk)) h)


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

#export_definitions exported [
  "Lin.eval", linEval; "Lin.zero", linZero; "Lin.unit", linUnit; "Lin.add", linAdd; "Lin.scale", linScale;
  "Lin.ge", linGe; "Lin.same", linSame; "Lin.scaled", linScaled;
  "Lin.nf_atom", nf_atom; "Lin.nf_lit", nf_lit; "Lin.nf_add", nf_add; "Lin.nf_mul", nf_mul;
  "Lin.nf_mul_r", nf_mul_r; "Lin.nf_succ", nf_succ; "Lin.le_nf", le_nf; "Lin.sum", row_sum;
  "Lin.scale_le", row_scale; "Lin.restate", row_restate; "Lin.tighten", row_tighten; "Lin.farkas", farkas;
  "Lin.not_le", not_le; "Lin.split_ne", split_ne; "Lin.split_sub", split_sub]

/-- The exported definitions and lemmas, each after the constants it uses. -/
def definitions : List ProofKernel.Definition := Exported.parse exported

end Proverb.CoreSpec.LinLemmas
