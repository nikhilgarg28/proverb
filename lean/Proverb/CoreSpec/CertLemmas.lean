import Proverb.CoreSpec.LinLemmas

/-!
# Trial: a refutation as data, checked by computing

`E` is a linear expression over atoms named by index, `Cert` a weighted
list of facts `l <= r` with what is left over. `check` reads both sides of
the weighted sum at powers of `B`, which packs all their coefficients in
one numeral, and at `1`, which bounds the coefficients: below `B`, equal
numerals have equal coefficients.
-/
namespace Proverb.CoreSpec.CertLemmas
open NatLemmas LinLemmas

inductive E : Type where
  | lit : Nat → E
  | atom : Nat → E
  | succ : E → E
  | add : E → E → E
  | mul : Nat → E → E
  | mulr : E → Nat → E

inductive Cert : Type where
  | rest : E → Cert
  | use : Nat → E → E → Cert → Cert

noncomputable def den (env : Nat → Nat) (e : E) : Nat :=
  E.rec (motive := fun _ => Nat) (fun k => k) env (fun _ a => Nat.succ a) (fun _ _ a b => Nat.add a b)
    (fun k _ a => Nat.mul k a) (fun _ k a => Nat.mul a k) e

/-- The weighted sums of the left sides, and of the right ones with what is
left over and one more. -/
noncomputable def lhs (env : Nat → Nat) (c : Cert) : Nat :=
  Cert.rec (motive := fun _ => Nat) (fun _ => 0) (fun w l _ _ a => Nat.add (Nat.mul w (den env l)) a) c
noncomputable def rhs (env : Nat → Nat) (c : Cert) : Nat :=
  Cert.rec (motive := fun _ => Nat) (fun s => Nat.succ (den env s))
    (fun w _ r _ a => Nat.add (Nat.mul w (den env r)) a) c

/-- `B^(i+1)`. -/
noncomputable def power (B i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) B (fun _ a => Nat.mul B a) i
noncomputable def one (_ : Nat) : Nat := 1

noncomputable def check (B : Nat) (c : Cert) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (Nat.ble (Nat.succ (rhs one c)) B) (Nat.ble (Nat.succ (lhs one c)) B))
    (Nat.beq (lhs (power B) c) (rhs (power B) c))

/-- `False` from the facts of `c`, one after another. -/
noncomputable def Refutes (env : Nat → Nat) (c : Cert) : Prop :=
  Cert.rec (motive := fun _ => Prop) (fun _ => False)
    (fun _ l r _ p => Nat.le (den env l) (den env r) → p) c

/-! ## Coefficients -/

noncomputable def coef (e : E) : Nat → Nat :=
  E.rec (motive := fun _ => Nat → Nat) (fun _ => linZero) linUnit (fun _ a => a) (fun _ _ a b => linAdd a b)
    (fun k _ a => linScale k a) (fun _ k a => linScale k a) e
noncomputable def const (e : E) : Nat :=
  E.rec (motive := fun _ => Nat) (fun k => k) (fun _ => 0) (fun _ a => Nat.succ a) (fun _ _ a b => Nat.add a b)
    (fun k _ a => Nat.mul k a) (fun _ k a => Nat.mul k a) e
noncomputable def size (e : E) : Nat :=
  E.rec (motive := fun _ => Nat) (fun _ => 0) Nat.succ (fun _ a => a) (fun _ _ a b => Nat.add a b)
    (fun _ _ a => a) (fun _ _ a => a) e

theorem le_ble (a b : Nat) (h : Nat.le a b) : Nat.ble a b = true := by
  cases e : Nat.ble a b with
  | true => exact Eq.refl _
  | false => exact (not_succ_le_self' _ (le_trans _ _ _ (ble_false' _ _ e) h)).elim

theorem le_add_l (a b : Nat) : Nat.le b (Nat.add a b) :=
  (congrArg (Nat.le b) (add_comm' b a)).mp (le_add b a)

theorem nf (env : Nat → Nat) (e : E) (n : Nat) (h : Nat.le (size e) n) :
    den env e = Nat.add (linEval env (coef e) n) (const e) := by
  induction e with
  | lit k => exact nf_lit env n k
  | atom i => exact nf_atom env n i _ (le_ble _ _ h) (Eq.refl _)
  | succ a ih => exact congrArg Nat.succ (ih h)
  | add a b iha ihb =>
    exact nf_add env n _ (coef a) (const a) _ (coef b) (const b)
      (iha (le_trans _ _ _ (le_add _ _) h)) (ihb (le_trans _ _ _ (le_add_l _ _) h))
  | mul k a ih => exact nf_mul env n k _ (coef a) (const a) (ih h)
  | mulr a k ih => exact nf_mul_r env n _ k (coef a) (const a) (ih h)

/-- Both sums as one expression each. -/
noncomputable def lhsE (c : Cert) : E :=
  Cert.rec (motive := fun _ => E) (fun _ => E.lit 0) (fun w l _ _ a => E.add (E.mul w l) a) c
noncomputable def rhsE (c : Cert) : E :=
  Cert.rec (motive := fun _ => E) (fun s => E.succ s) (fun w _ r _ a => E.add (E.mul w r) a) c

theorem lhs_den (env : Nat → Nat) (c : Cert) : lhs env c = den env (lhsE c) := by
  induction c with
  | rest s => exact Eq.refl _
  | use w l r c ih => exact congrArg (Nat.add (Nat.mul w (den env l))) ih
theorem rhs_den (env : Nat → Nat) (c : Cert) : rhs env c = den env (rhsE c) := by
  induction c with
  | rest s => exact Eq.refl _
  | use w l r c ih => exact congrArg (Nat.add (Nat.mul w (den env r))) ih

/-! ## Equal packed numerals have equal coefficients -/

/-- `B^n`. -/
noncomputable def pw (B n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun _ a => Nat.mul B a) n

theorem mul_one' (a : Nat) : Nat.mul a 1 = a := zero_add' a

theorem power_pw (B i : Nat) : power B i = pw B (Nat.succ i) := by
  induction i with
  | zero => exact (mul_one' B).symm
  | succ i ih => exact congrArg (Nat.mul B) ih

theorem le_mul_pos (B a : Nat) (h : Nat.le 1 B) : Nat.le a (Nat.mul B a) := by
  have m := mul_le_mul_left' a _ _ h
  rw [mul_one', mul_comm' a B] at m
  exact m

theorem packed_le (B : Nat) (h : Nat.le 1 B) (c : Nat → Nat) (k n : Nat) :
    Nat.le (Nat.add (linEval (power B) c n) k) (Nat.mul (pw B n) (Nat.add (linEval one c n) k)) := by
  induction n with
  | zero =>
    show Nat.le (Nat.add 0 k) (Nat.mul 1 (Nat.add 0 k))
    rw [mul_comm' 1, mul_one']
    exact Nat.le.refl
  | succ j ih =>
    show Nat.le (Nat.add (Nat.add (linEval (power B) c j) (Nat.mul (power B j) (c j))) k)
      (Nat.mul (pw B (Nat.succ j)) (Nat.add (Nat.add (linEval one c j) (Nat.mul 1 (c j))) k))
    rw [add_right_comm' _ _ k, add_right_comm' (linEval one c j) _ k, left_distrib', power_pw,
      mul_comm' 1 (c j), mul_one']
    apply add_le_add' _ _ _ _ (le_trans _ _ _ ih ?_) Nat.le.refl
    show Nat.le _ (Nat.mul (Nat.mul B (pw B j)) _)
    rw [mul_assoc']
    exact le_mul_pos _ _ h

theorem split_unique (M lo hi lo' hi' : Nat) (h : Nat.le (Nat.succ lo) M) (h' : Nat.le (Nat.succ lo') M)
    (e : Nat.add lo (Nat.mul M hi) = Nat.add lo' (Nat.mul M hi')) : hi = hi' := by
  -- `hi < hi'` would leave no room for `lo`
  have no : ∀ a b x y : Nat, Nat.le (Nat.succ x) M → Nat.add x (Nat.mul M a) = Nat.add y (Nat.mul M b) →
      Nat.le (Nat.succ a) b → False := by
    intro a b x y hx exy hab
    have m := mul_le_mul_left' M _ _ hab
    have m2 : Nat.le (Nat.add (Nat.mul M a) M) (Nat.add x (Nat.mul M a)) := by
      rw [exy]
      exact le_trans _ _ _ m (le_add_l y _)
    rw [add_comm' x] at m2
    exact not_succ_le_self' _ (le_trans _ _ _ hx (le_cancel' _ _ _ m2))
  exact le_antisymm' _ _ (le_of_not_lt _ _ (no hi' hi lo' lo h' e.symm)) (le_of_not_lt _ _ (no hi hi' lo lo' h e))

theorem add_cancel_r (a b k : Nat) (h : Nat.add a k = Nat.add b k) : a = b :=
  le_antisymm' _ _ (le_of_add_le_add_right' _ _ k (le_of_eq' _ _ h)) (le_of_add_le_add_right' _ _ k (ge_of_eq' _ _ h))

theorem lt_pack (B : Nat) (hB : Nat.le 1 B) (c : Nat → Nat) (k n : Nat)
    (h : Nat.le (Nat.succ (Nat.add (linEval one c n) k)) B) :
    Nat.le (Nat.succ (Nat.add (linEval (power B) c n) k)) (power B n) := by
  have pos : Nat.le 1 (pw B n) := by
    induction n with
    | zero => exact Nat.le.refl
    | succ j ih =>
      have hj : Nat.le (Nat.succ (Nat.add (linEval one c j) k)) B :=
        le_trans _ _ _ (succ_le_succ' _ _ (add_le_add_right' _ _ k (le_add _ _))) h
      exact le_trans _ _ _ (ih hj) (le_mul_pos B _ hB)
  have m := mul_le_mul_left' (pw B n) _ _ h
  rw [show Nat.mul (pw B n) (Nat.succ (Nat.add (linEval one c n) k)) =
    Nat.add (Nat.mul (pw B n) (Nat.add (linEval one c n) k)) (pw B n) from Eq.refl _] at m
  rw [power_pw]
  show Nat.le _ (Nat.mul B (pw B n))
  rw [mul_comm' B]
  exact le_trans _ _ _ (add_le_add' _ _ _ _ (packed_le B hB c k n) pos) m

theorem unpack (B : Nat) (hB : Nat.le 1 B) (env c d : Nat → Nat) (a b n : Nat)
    (hc : Nat.le (Nat.succ (Nat.add (linEval one c n) a)) B) (hd : Nat.le (Nat.succ (Nat.add (linEval one d n) b)) B)
    (e : Nat.add (linEval (power B) c n) a = Nat.add (linEval (power B) d n) b) :
    Nat.add (linEval env c n) a = Nat.add (linEval env d n) b := by
  induction n with
  | zero => exact e
  | succ j ih =>
    have low : ∀ (c : Nat → Nat) (k : Nat), Nat.le (Nat.succ (Nat.add (linEval one c (Nat.succ j)) k)) B →
        Nat.le (Nat.succ (Nat.add (linEval one c j) k)) B := fun c k h =>
      le_trans _ _ _ (succ_le_succ' _ _ (add_le_add_right' _ _ k (le_add _ _))) h
    have e' : Nat.add (Nat.add (linEval (power B) c j) a) (Nat.mul (power B j) (c j)) =
        Nat.add (Nat.add (linEval (power B) d j) b) (Nat.mul (power B j) (d j)) :=
      ((add_right_comm' _ _ _).trans e).trans (add_right_comm' _ _ _)
    have top := split_unique _ _ _ _ _ (lt_pack B hB c a j (low c a hc)) (lt_pack B hB d b j (low d b hd)) e'
    rw [top] at e'
    have rest := ih (low c a hc) (low d b hd) (add_cancel_r _ _ _ e')
    show Nat.add (Nat.add (linEval env c j) (Nat.mul (env j) (c j))) a =
      Nat.add (Nat.add (linEval env d j) (Nat.mul (env j) (d j))) b
    rw [add_right_comm', add_right_comm' (linEval env d j), rest, top]

/-! ## The certificate -/

theorem sum_false (env : Nat → Nat) (c : Cert) (x y : Nat) (h : Nat.le x y)
    (e : Nat.add x (lhs env c) = Nat.add y (rhs env c)) : Refutes env c := by
  induction c generalizing x y with
  | rest s =>
    show False
    have m : Nat.le (Nat.add y (Nat.succ (den env s))) (Nat.add y 0) := by
      show Nat.le _ y
      exact (congrArg (fun t => Nat.le t y) e).mp h
    exact not_succ_le_zero' _ (le_cancel' _ _ _ m)
  | use w l r c ih =>
    intro f
    apply ih (Nat.add x (Nat.mul w (den env l))) (Nat.add y (Nat.mul w (den env r)))
      (add_le_add' _ _ _ _ h (mul_le_mul_left' w _ _ f))
    exact ((add_assoc' _ _ _).trans e).trans (add_assoc' _ _ _).symm

theorem cert (env : Nat → Nat) (B : Nat) (c : Cert) (h : check B c = true) : Refutes env c := by
  have hp := beq_sound' _ _ (and_left' _ _ h)
  have hl := ble_sound' _ _ (and_left' _ _ (and_right' _ _ h))
  have hr := ble_sound' _ _ (and_right' _ _ (and_right' _ _ h))
  have hB : Nat.le 1 B := le_trans _ _ _ (succ_le_succ' _ _ (zero_le' _)) hl
  have n1 : Nat.le (size (lhsE c)) (Nat.add (size (lhsE c)) (size (rhsE c))) := le_add _ _
  have n2 : Nat.le (size (rhsE c)) (Nat.add (size (lhsE c)) (size (rhsE c))) := le_add_l _ _
  rw [lhs_den, rhs_den, nf _ _ _ n1, nf _ _ _ n2] at hp
  rw [lhs_den, nf _ _ _ n1] at hl
  rw [rhs_den, nf _ _ _ n2] at hr
  apply sum_false env c 0 0 Nat.le.refl
  rw [lhs_den, rhs_den, nf env _ _ n1, nf env _ _ n2]
  exact congrArg (Nat.add 0) (unpack B hB env _ _ _ _ _ hl hr hp)

#print axioms cert

#export_definitions exported [
  "Cert.den", den; "Cert.lhs", lhs; "Cert.rhs", rhs; "Cert.power", power; "Cert.one", one;
  "Cert.check", check; "Cert.Refutes", Refutes; "Cert.cert", cert]

/-- The exported definitions and lemmas, each after the constants it uses. -/
def definitions : List ProofKernel.Definition := Exported.parse exported

def inductives : List ProofKernel.Inductive :=
  let E := ProofKernel.Term.constant "Cert.E" []
  let N := ProofKernel.Term.constant "Nat" []
  let C := ProofKernel.Term.constant "Cert" []
  let fn (r : ProofKernel.Term) (ds : List ProofKernel.Term) := ds.foldr .pi r
  [{ name := "Cert.E", params := 0, type := .sort 1,
     ctors := [{ name := "Cert.E.lit", type := fn E [N] }, { name := "Cert.E.atom", type := fn E [N] },
       { name := "Cert.E.succ", type := fn E [E] }, { name := "Cert.E.add", type := fn E [E, E] },
       { name := "Cert.E.mul", type := fn E [N, E] }, { name := "Cert.E.mulr", type := fn E [E, N] }] },
   { name := "Cert", params := 0, type := .sort 1,
     ctors := [{ name := "Cert.rest", type := fn C [E] }, { name := "Cert.use", type := fn C [N, E, E, C] }] }]

end Proverb.CoreSpec.CertLemmas
