import Proverb.CoreSpec.NatLemmas

/-!
# What a `bool` made of connectives decides

`Decides d p` relates a `bool` to the proposition it decides: `p` holds and
`d` is `true`, or `p` fails and `d` is `false`. Proof search reads
`decide!(p || q)` as `p || q` with one lemma for each connective
(`logic.decide`), so its proof grows with the term it reads and not with
the cases of its operands.

Proved over the kernel vocabulary and exported like `NatLemmas`.
-/
namespace Proverb.CoreSpec.BoolLemmas

/-- `d` decides `p`. -/
def Decides (d : Bool) (p : Prop) : Prop := Or (And p (d = true)) (And (p → False) (d = false))

theorem holds (d : Bool) (p : Prop) (x : p) (e : d = true) : Decides d p := Or.inl (And.intro x e)

theorem fails (d : Bool) (p : Prop) (x : p → False) (e : d = false) : Decides d p :=
  Or.inr (And.intro x e)

/-- `p` in each of the two cases. -/
theorem either (d : Bool) (p q : Prop) (h : Decides d p)
    (yes : p → d = true → q) (no : (p → False) → d = false → q) : q :=
  Or.elim h (fun x => yes (And.left x) (And.right x)) (fun x => no (And.left x) (And.right x))

/-- A proposition about `Bool` from its two cases. -/
theorem split (m : Bool → Prop) (no : m false) (yes : m true) (d : Bool) : m d :=
  Bool.rec (motive := m) no yes d

theorem differ (q : Prop) (h : false = true) : q :=
  Eq.rec (motive := fun x _ => Bool.rec (motive := fun _ => Prop) True q x) True.intro h

/-- `false = true` from two values of one `bool`. -/
theorem both (d : Bool) (no : d = false) (yes : d = true) : false = true :=
  Eq.rec (motive := fun x _ => x = true) yes no

theorem symm (a b : Bool) (h : a = b) : b = a :=
  Eq.rec (motive := fun x _ => x = a) (Eq.refl a) h

/-- A decider, from its two lemmas. -/
theorem decider (d : Bool) (p : Prop) (yes : d = true → p) (no : d = false → p → False) :
    Decides d p :=
  split (fun x => (x = true → p) → (x = false → p → False) → Decides x p)
    (fun _ no => fails _ p (no rfl) rfl) (fun yes _ => holds _ p (yes rfl) rfl) d yes no

/-! ## What follows from a decision -/

/-- `p` from `d = true`. -/
theorem sound (d : Bool) (p : Prop) (h : Decides d p) (e : d = true) : p :=
  either d p p h (fun x _ => x) (fun _ f => differ p (both d f e))

/-- `!p` from `d = false`. -/
theorem refute (d : Bool) (p : Prop) (h : Decides d p) (e : d = false) : p → False :=
  either d p (p → False) h (fun _ t => differ _ (both d e t)) (fun x _ => x)

/-- `d = true` from `p`. -/
theorem complete (d : Bool) (p : Prop) (h : Decides d p) (x : p) : d = true :=
  either d p _ h (fun _ t => t) (fun n _ => False.elim (n x))

/-- `d = false` from `!p`. -/
theorem complete_not (d : Bool) (p : Prop) (h : Decides d p) (n : p → False) : d = false :=
  either d p _ h (fun x _ => False.elim (n x)) (fun _ f => f)

/-! ## The connectives -/

/-- A decision by the values of the `bool` of another. -/
theorem by_value (a : Bool) (p : Prop) (m : Bool → Prop) (ha : Decides a p)
    (no : (p → False) → m false) (yes : p → m true) : m a :=
  either a p (m a) ha (fun x t => Eq.rec (motive := fun x _ => m x) (yes x) (symm _ _ t))
    (fun x f => Eq.rec (motive := fun x _ => m x) (no x) (symm _ _ f))

theorem not_decides (a : Bool) (p : Prop) (ha : Decides a p) : Decides (not a) (p → False) :=
  by_value a p (fun a => Decides (not a) (p → False)) ha
    (fun x => holds _ _ x rfl) (fun x => fails _ _ (fun n => n x) rfl)

theorem and_decides (a b : Bool) (p q : Prop) (ha : Decides a p) (hb : Decides b q) :
    Decides (and a b) (And p q) :=
  by_value a p (fun a => Decides (and a b) (And p q)) ha
    (fun x => fails _ _ (fun h => x (And.left h)) rfl)
    (fun x => either b q _ hb (fun y e => holds _ _ (And.intro x y) e)
      (fun y e => fails _ _ (fun h => y (And.right h)) e))

theorem or_decides (a b : Bool) (p q : Prop) (ha : Decides a p) (hb : Decides b q) :
    Decides (or a b) (Or p q) :=
  by_value a p (fun a => Decides (or a b) (Or p q)) ha
    (fun x => either b q _ hb (fun y e => holds _ _ (Or.inr y) e)
      (fun y e => fails _ _ (fun h => Or.elim h x y) e))
    (fun x => holds _ _ (Or.inl x) rfl)

/-- `a ==> b`, which is `!a || b` on `bool`. -/
theorem implies_decides (a b : Bool) (p q : Prop) (ha : Decides a p) (hb : Decides b q) :
    Decides (or (not a) b) (p → q) :=
  by_value a p (fun a => Decides (or (not a) b) (p → q)) ha
    (fun x => holds _ _ (fun y => False.elim (x y)) rfl)
    (fun x => either b q _ hb (fun y e => holds _ _ (fun _ => y) e)
      (fun y e => fails _ _ (fun h => y (h x)) e))

/-- `a === b` of two `bool`s: `b` when `a`, else `!b`. -/
noncomputable def same (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) (not b) b a

/-- `same` where both decide a proposition. -/
theorem same_decides (a b : Bool) (p q : Prop) (ha : Decides a p) (hb : Decides b q) :
    Decides (same a b) (And (p → q) (q → p)) :=
  by_value a p (fun a => Decides (same a b) (And (p → q) (q → p))) ha
    (fun x => by_value b q (fun b => Decides (same false b) (And (p → q) (q → p))) hb
      (fun y => holds _ _ (And.intro (fun h => False.elim (x h)) (fun h => False.elim (y h))) rfl)
      (fun y => fails _ _ (fun h => x (And.right h y)) rfl))
    (fun x => either b q _ hb (fun y e => holds _ _ (And.intro (fun _ => y) (fun _ => x)) e)
      (fun y e => fails _ _ (fun h => y (And.left h x)) e))

/-- `same` of `bool`s that decide nothing but themselves. -/
theorem same_bool_decides (a b : Bool) : Decides (same a b) (a = b) :=
  split (fun a => Decides (same a b) (a = b))
    (split (fun b => Decides (same false b) (false = b)) (holds _ _ rfl rfl)
      (fails _ _ (differ False) rfl) b)
    (split (fun b => Decides (same true b) (true = b))
      (fails _ _ (fun h => differ False (symm _ _ h)) rfl) (holds _ _ rfl rfl) b) a

/-- What holds of `a === b` and `a ^ b` together: one is `true` and the
other `false`. -/
theorem same_or_xor (m : Bool → Bool → Prop) (alike : m true false) (apart : m false true)
    (a b : Bool) : m (same a b) (xor a b) :=
  split (fun a => m (same a b) (xor a b))
    (split (fun b => m (same false b) (xor false b)) alike apart b)
    (split (fun b => m (same true b) (xor true b)) apart alike b) a

/-- `a ^ b` from a decision of `a === b`. -/
theorem xor_decides (a b : Bool) (p : Prop) (h : Decides (same a b) p) :
    Decides (xor a b) (p → False) :=
  same_or_xor (fun s x => Decides s p → Decides x (p → False)) (not_decides true p)
    (not_decides false p) a b h

/-- `!(a ^ b)` from a decision of `a === b`. -/
theorem not_xor_decides (a b : Bool) (p : Prop) (h : Decides (same a b) p) :
    Decides (not (xor a b)) p :=
  same_or_xor (fun s x => Decides s p → Decides (not x) p) (fun h => h) (fun h => h) a b h

/-- The decision of what `true` and `false` say as propositions. -/
theorem true_decides : Decides true True := holds _ _ True.intro rfl

theorem false_decides : Decides false False := fails _ _ (fun h => h) rfl

/-- A decision of `p` by `b` is one of what each is equal to. -/
theorem along (d b : Bool) (f p : Prop) (hd : d = b) (hf : f = p) (h : Decides b p) :
    Decides d f :=
  Eq.rec (motive := fun x _ => Decides x f)
    (Eq.rec (motive := fun x _ => Decides b x) h
      (Eq.rec (motive := fun x _ => x = f) (Eq.refl f) hf))
    (symm _ _ hd)

/-- Two deciders of one proposition are the same `bool`. -/
theorem alike (d b : Bool) (p q : Prop) (h : Decides d p) (e : p = q) (g : Decides b q) : d = b :=
  Eq.rec (motive := fun x _ => Decides b x → d = b)
    (fun g => either d p (d = b) h
      (fun x t => Eq.rec (motive := fun x _ => d = x) t (symm _ _ (complete b p g x)))
      (fun x f => Eq.rec (motive := fun x _ => d = x) f (symm _ _ (complete_not b p g x))))
    e g

/-! ## Connectives whose right side is decided under the left one

`b` stands under the fact that `a` leaves its value to it: the right side of
`p && q` is decided where `p` holds (`logic.facts.flow`). -/

/-- `a && b`, for a `b` that needs `a`. -/
noncomputable def and_then (a : Bool) (b : a = true → Bool) : Bool :=
  Bool.rec (motive := fun x => a = x → Bool) (fun _ => false) b a rfl

/-- `a || b`, for a `b` that needs `!a`. -/
noncomputable def or_else (a : Bool) (b : a = false → Bool) : Bool :=
  Bool.rec (motive := fun x => a = x → Bool) b (fun _ => true) a rfl

/-- `a ==> b`, for a `b` that needs `a`. -/
noncomputable def implies_then (a : Bool) (b : a = true → Bool) : Bool :=
  Bool.rec (motive := fun x => a = x → Bool) (fun _ => true) b a rfl

/-- `and_then` (`d` is `false`) and `implies_then` (`d` is `true`) in the two
cases of `a`. -/
theorem then_cases (d a : Bool) (b : a = true → Bool) (m : Bool → Prop)
    (no : a = false → m d) (yes : (e : a = true) → m (b e)) :
    m (Bool.rec (motive := fun x => a = x → Bool) (fun _ => d) b a rfl) :=
  Bool.rec (motive := fun x => (e : a = x) →
    m (Bool.rec (motive := fun y => a = y → Bool) (fun _ => d) b x e)) no yes a rfl

/-- `or_else` in the two cases of `a`. -/
theorem else_cases (a : Bool) (b : a = false → Bool) (m : Bool → Prop)
    (no : (e : a = false) → m (b e)) (yes : a = true → m true) : m (or_else a b) :=
  Bool.rec (motive := fun x => (e : a = x) →
    m (Bool.rec (motive := fun y => a = y → Bool) b (fun _ => true) x e)) no yes a rfl

theorem and_then_decides (a : Bool) (b : a = true → Bool) (p : Prop) (q : p → Prop)
    (ha : Decides a p) (hb : (h : a = true) → (x : p) → Decides (b h) (q x)) :
    Decides (and_then a b) (And p ((x : p) → q x)) :=
  then_cases false a b (fun d => Decides d (And p ((x : p) → q x)))
    (fun f => fails _ _ (fun h => refute a p ha f (And.left h)) rfl)
    (fun t => (fun x => either (b t) (q x) _ (hb t x)
      (fun y e => holds _ _ (And.intro x (fun _ => y)) e)
      (fun y e => fails _ _ (fun h => y (And.right h x)) e)) (sound a p ha t))

theorem or_else_decides (a : Bool) (b : a = false → Bool) (p : Prop) (q : (p → False) → Prop)
    (ha : Decides a p) (hb : (h : a = false) → (x : p → False) → Decides (b h) (q x)) :
    Decides (or_else a b) (Or p ((x : p → False) → q x)) :=
  else_cases a b (fun d => Decides d (Or p ((x : p → False) → q x)))
    (fun f => (fun x => either (b f) (q x) _ (hb f x)
      (fun y e => holds _ _ (Or.inr (fun _ => y)) e)
      (fun y e => fails _ _ (fun h => Or.elim h x (fun h => y (h x))) e)) (refute a p ha f))
    (fun t => holds _ _ (Or.inl (sound a p ha t)) rfl)

theorem implies_then_decides (a : Bool) (b : a = true → Bool) (p : Prop) (q : p → Prop)
    (ha : Decides a p) (hb : (h : a = true) → (x : p) → Decides (b h) (q x)) :
    Decides (implies_then a b) ((x : p) → q x) :=
  then_cases true a b (fun d => Decides d ((x : p) → q x))
    (fun f => holds _ _ (fun x => (refute a p ha f x).elim) rfl)
    (fun t => (fun x => either (b t) (q x) _ (hb t x)
      (fun y e => holds _ _ (fun _ => y) e)
      (fun y e => fails _ _ (fun h => y (h x)) e)) (sound a p ha t))

/-! ## A bounded `forall` -/

/-- Whether `d` is `true` at every number below `n`. -/
noncomputable def all_below (n : Nat) (d : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i r => and r (d i)) n

/-- `r` where `i < n` and where not. -/
theorem below_or (r : Prop) (i n : Nat) (yes : Nat.le (Nat.succ i) n → r)
    (no : (Nat.le (Nat.succ i) n → False) → r) : r :=
  split (fun x => Nat.ble (Nat.succ i) n = x → r)
    (fun e => no (fun h => NatLemmas.not_succ_le_self' n
      (NatLemmas.le_trans _ _ _ (NatLemmas.ble_false_lt _ _ e) h)))
    (fun e => yes (NatLemmas.ble_true_le _ _ e)) (Nat.ble (Nat.succ i) n) rfl

theorem all_below_first (n : Nat) (d : Nat → Bool) (q : Nat → Prop)
    (h : (i : Nat) → Decides (d i) (q i)) :
    Decides (all_below n d) ((i : Nat) → Nat.le (Nat.succ i) n → q i) := by
  induction n with
  | zero => exact holds _ _ (fun i h => (NatLemmas.not_succ_le_zero' i h).elim) rfl
  | succ n ih =>
    refine by_value (all_below n d) _ (fun a => Decides (and a (d n)) _) ih ?_ ?_
    · exact fun x => fails _ _ (fun h => x (fun i hi => h i (Nat.le.step hi))) rfl
    · refine fun x => either (d n) (q n) _ (h n) (fun y e => holds _ _ ?_ e)
        (fun y e => fails _ _ (fun h => y (h n (Nat.le.refl))) e)
      -- below `n` it is known already, and otherwise `i` is `n`
      exact fun i hi => below_or (q i) i n (x i) (fun no => Eq.rec (motive := fun x _ => q x) y
        (NatLemmas.le_antisymm' n i (NatLemmas.le_of_not_lt n i no)
          (NatLemmas.le_of_succ_le_succ' i n hi)))

/-- `forall i: Nat. q i`, where `q` holds at every `i` that is not below `n`. -/
theorem all_below_decides (n : Nat) (d : Nat → Bool) (q : Nat → Prop)
    (h : (i : Nat) → Decides (d i) (q i))
    (out : (i : Nat) → (Nat.le (Nat.succ i) n → False) → q i) :
    Decides (all_below n d) ((i : Nat) → q i) :=
  either (all_below n d) _ _ (all_below_first n d q h)
    (fun x e => holds _ _ (fun i => below_or (q i) i n (x i) (out i)) e)
    (fun x e => fails _ _ (fun g => x (fun i _ => g i)) e)

#export_definitions exported [
  "Bool.Decides", Decides; "Bool.decides.holds", holds; "Bool.decides.fails", fails;
  "Bool.decides.either", either; "Bool.decides.split", split; "Bool.decides.differ", differ;
  "Bool.decides.both", both; "Bool.decides.symm", symm; "Bool.decides.by_value", by_value;
  "Bool.decides", decider;
  "Bool.decides.sound", sound; "Bool.decides.refute", refute;
  "Bool.decides.complete", complete; "Bool.decides.complete_not", complete_not;
  "Bool.same", same;
  "Bool.not.decides", not_decides; "Bool.and.decides", and_decides; "Bool.or.decides", or_decides;
  "Bool.implies.decides", implies_decides; "Bool.same.decides", same_decides;
  "Bool.same_bool.decides", same_bool_decides; "Bool.xor.cases", same_or_xor;
  "Bool.xor.decides", xor_decides; "Bool.not_xor.decides", not_xor_decides;
  "Bool.true.decides", true_decides; "Bool.false.decides", false_decides;
  "Bool.decides.along", along; "Bool.decides.alike", alike;
  "Bool.and_then", and_then; "Bool.or_else", or_else; "Bool.implies_then", implies_then;
  "Bool.then.cases", then_cases; "Bool.else.cases", else_cases;
  "Bool.and_then.decides", and_then_decides; "Bool.or_else.decides", or_else_decides;
  "Bool.implies_then.decides", implies_then_decides;
  "Nat.all_below", all_below; "Nat.all_below.decides", all_below_decides]

/-- The exported lemmas, each after the library constants it uses. -/
def definitions : List ProofKernel.Definition := Exported.parse exported

end Proverb.CoreSpec.BoolLemmas
