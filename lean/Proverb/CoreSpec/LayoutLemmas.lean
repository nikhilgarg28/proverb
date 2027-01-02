import Proverb.CoreSpec.NatLemmas

/-!
# Array lengths and record field bounds (bytes.value)

These lemmas isolate the two decisions in Layout.make and the zero
case in Layout.array. They also show that each field and each earlier
prefix fits the record. The prelude applies them to its constructors
and checks the applications. No projection of an overflowing layout can
justify a size equation.
-/

namespace Proverb.CoreSpec.LayoutLemmas

noncomputable def select (α : Type) (b : Bool) (fail : α) (pass : b = true → α) : α :=
  Bool.rec (motive := fun v => b = v → α) (fun _ => fail) pass b rfl

theorem selected (α : Type) (p : α → Prop) (b : Bool) (fail : α) (pass : b = true → α)
    (bad : p fail) (good : ∀ h, p (pass h)) : p (select α b fail pass) := by
  cases b
  · exact bad
  · exact good rfl

theorem contradiction (p : Prop) (h : false = true) : p :=
  Eq.rec (motive := fun x _ => Bool.rec (motive := fun _ => Prop) True p x) True.intro h

theorem made (α : Type) (ok : α → Bool) (size : α → Nat) (a b : Bool) (fail : α)
    (pass : a = true → b = true → α) (n : Nat)
    (bad : ok fail = false) (good : ∀ x y, size (pass x y) = n) :
    let r := select α a fail fun x => select α b fail (pass x)
    ok r = true → size r = n := by
  let p := fun r => ok r = true → size r = n
  have empty : p fail := fun h => contradiction _ (bad.symm.trans h)
  exact selected α p a fail _ empty fun x =>
    selected α p b fail (pass x) empty fun y _ => good x y

noncomputable def repeatLayout (α : Type) (empty : α) (build : Nat → α) (n : Nat) : α :=
  Nat.rec (motive := fun _ => α) empty (fun k _ => build (Nat.succ k)) n

theorem extent (α : Type) (ok : α → Bool) (size : α → Nat) (empty : α) (build : Nat → α)
    (factor : Nat) (zero : size empty = 0)
    (step : ∀ k, ok (build k) = true → size (build k) = Nat.mul k factor)
    (count : Nat) :
    ok (repeatLayout α empty build count) = true →
    size (repeatLayout α empty build count) = Nat.mul count factor := by
  induction count with
  | zero => exact fun _ => zero.trans (NatLemmas.zero_mul' factor).symm
  | succ k _ => exact step (Nat.succ k)

theorem inherited (a b : Bool)
    (h : Bool.rec (motive := fun _ => Bool) false b a = true) : And (a = true) (b = true) := by
  cases a
  · exact contradiction _ h
  · exact And.intro rfl h

theorem array (α : Type) (ok : α → Bool) (size : α → Nat) (empty : α) (build : Nat → α)
    (factor : Nat) (zero : size empty = 0)
    (step : ∀ k, ok (build k) = true → size (build k) = Nat.mul k factor)
    (n m : Nat) (elem : Bool) :
    let r := repeatLayout α empty build (Nat.mul n m)
    Bool.rec (motive := fun _ => Bool) false (ok r) elem = true →
    And (elem = true) (size r = Nat.mul n (Nat.mul m factor)) :=
  fun h =>
    let hs := inherited elem _ h
    And.intro hs.left ((extent α ok size empty build factor zero step _ hs.right).trans
      (NatLemmas.mul_assoc' n m factor))


/-- An array's writer uses its length even without the premise for
element validity. Either the product was retained or no bytes remain. -/
theorem nonemptyMade (α : Type) (size : α → Nat) (a b : Bool) (fail : α)
    (pass : a = true → b = true → α) (n : Nat)
    (bad : size fail = 0) (good : ∀ x y, size (pass x y) = n) :
    let r := select α a fail fun x => select α b fail (pass x)
    (size r = 0 → False) → size r = n := by
  let p := fun r => (size r = 0 → False) → size r = n
  have empty : p fail := fun h => False.elim (h bad)
  exact selected α p a fail _ empty fun x =>
    selected α p b fail (pass x) empty fun y _ => good x y

theorem nonemptyArray (α : Type) (size : α → Nat) (empty : α) (build : Nat → α)
    (factor : Nat) (zero : size empty = 0)
    (step : ∀ k, (size (build k) = 0 → False) → size (build k) = Nat.mul k factor)
    (n m : Nat) :
    let r := repeatLayout α empty build (Nat.mul n m)
    (size r = 0 → False) → size r = Nat.mul n (Nat.mul m factor) := by
  have atCount : ∀ k, (size (repeatLayout α empty build k) = 0 → False) →
      size (repeatLayout α empty build k) = Nat.mul k factor := by
    intro k
    cases k with
    | zero => exact fun _ => zero.trans (NatLemmas.zero_mul' factor).symm
    | succ k => exact step (Nat.succ k)
  exact fun h => (atCount _ h).trans (NatLemmas.mul_assoc' n m factor)

/-- Compare two arrays without assuming either fits. The empty extent
and either failed test give size zero. Otherwise only the requested
size and alignment enter the calculation. -/
noncomputable def clipped (max align n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0
    (Bool.rec (motive := fun _ => Nat) 0 n (Nat.ble align (Nat.succ max))) (Nat.ble n max)

theorem madeClipped (α : Type) (size : α → Nat) (a b : Bool) (fail : α)
    (pass : a = true → b = true → α) (n : Nat)
    (bad : size fail = 0) (good : ∀ x y, size (pass x y) = n) :
    size (select α a fail fun x => select α b fail (pass x)) =
      Bool.rec (motive := fun _ => Nat) 0 (Bool.rec (motive := fun _ => Nat) 0 n b) a := by
  cases a
  · exact bad
  · cases b
    · exact bad
    · exact good rfl rfl

theorem clippedArray (α : Type) (size : α → Nat) (empty : α)
    (max factor : Nat) (build : Nat → α) (zero : size empty = 0)
    (step : ∀ k, size (build k) = clipped max factor (Nat.mul k factor))
    (n m : Nat) : size (repeatLayout α empty build (Nat.mul n m)) =
      clipped max factor (Nat.mul n (Nat.mul m factor)) := by
  have atCount (k : Nat) : size (repeatLayout α empty build k) =
      clipped max factor (Nat.mul k factor) := by
    cases k with
    | zero =>
      have h : clipped max factor 0 = 0 := by
        unfold clipped
        cases Nat.ble factor (Nat.succ max) <;> cases Nat.ble 0 max <;> rfl
      exact zero.trans (h.symm.trans
        (congrArg (clipped max factor) (NatLemmas.zero_mul' factor).symm))
    | succ k => exact step (Nat.succ k)
  exact (atCount _).trans (congrArg (clipped max factor) (NatLemmas.mul_assoc' n m factor))

theorem sameSize (max x y a b n u v : Nat)
    (left : u = clipped max a (Nat.mul n x))
    (right : v = clipped max b (Nat.mul n y))
    (sizes : x = y) (alignments : a = b) : u = v :=
  left.trans ((congrArg (fun k => clipped max k (Nat.mul n x)) alignments).trans
    ((congrArg (fun s => clipped max b (Nat.mul n s)) sizes).trans right.symm))

open NatLemmas

/-- Rounding to the next aligned address never moves a cursor back.
Keep the division definition used by the evaluator, including at zero. -/
theorem rounded (n k : Nat) :
    let a := pow2' k
    Nat.le n (Nat.mul (natDiv (Nat.sub (Nat.add n a) 1) a) a) := by
  let a := pow2' k
  let m := Nat.sub (Nat.add n a) 1
  let start := Nat.mul (natDiv m a) a
  have ha : Nat.le 1 a := pow2_pos k
  have h : Nat.le 1 (Nat.add n a) :=
    NatLemmas.le_trans _ _ _ ha (NatLemmas.le_trans _ _ _ (le_add a n) (le_of_eq' _ _ (add_comm' a n)))
  have e : Nat.add n a = Nat.add start (Nat.succ (natMod m a)) :=
    (sub_add_cancel' _ _ h).symm.trans (congrArg Nat.succ (div_mod_eq m a))
  exact le_of_add_le_add_right' n start a
    (NatLemmas.le_trans _ _ _ (le_of_eq' _ _ e) (add_le_add_left' start _ a (mod_lt m a ha)))

/-- Layout.make can replace an oversized extent by zero. It can never
increase the requested size, even if the size test is still open. -/
theorem madeLe (α : Type) (size : α → Nat) (a b : Bool) (fail : α)
    (pass : a = true → b = true → α) (n : Nat)
    (bad : size fail = 0) (good : ∀ x y, size (pass x y) = n) :
    Nat.le (size (select α a fail fun x => select α b fail (pass x))) n :=
  let p := fun r => Nat.le (size r) n
  have empty : p fail := NatLemmas.le_trans _ _ _ (le_of_eq' _ _ bad) (zero_le' _)
  selected α p a fail _ empty fun x =>
    selected α p b fail (pass x) empty fun y => le_of_eq' _ _ (good x y)

/-- The zero cases of Layout.offset only decrease the result. -/
theorem cursor (used count start : Nat) :
    Nat.le (Nat.rec (motive := fun _ => Nat) 0
      (fun _ _ => Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => start) count)
      used) start := by
  cases used with
  | zero => exact zero_le' _
  | succ _ =>
    cases count with
    | zero => exact zero_le' _
    | succ _ => exact Nat.le.refl

/-- Both facts about a prefix that the rest of the proof needs. -/
theorem finish (ok fit : Bool) (bytes k total : Nat)
    (hsize : fit = true → total =
      Nat.mul (natDiv (Nat.sub (Nat.add bytes (pow2' k)) 1) (pow2' k)) (pow2' k))
    (h : Bool.rec (motive := fun _ => Bool) false fit ok = true) :
    And (ok = true) (Nat.le bytes total) :=
  let both := inherited ok fit h
  And.intro both.left (NatLemmas.le_trans _ _ _ (rounded bytes k)
    (le_of_eq' _ _ (hsize both.right).symm))

/-- The last field and the earlier fields are contained even when
the field size is zero. The cursor rounds only the earlier bytes. -/
theorem previous (ok fit : Bool) (used k width total : Nat)
    (h : And (Bool.rec (motive := fun _ => Bool) false fit ok = true)
      (Nat.le (Nat.add (Nat.mul (natDiv (Nat.sub (Nat.add used (pow2' k)) 1)
        (pow2' k)) (pow2' k)) width) total)) :
    And (ok = true) (Nat.le used total) :=
  And.intro (inherited ok fit h.left).left
    (NatLemmas.le_trans _ _ _ (rounded used k) (NatLemmas.le_trans _ _ _ (le_add _ _) h.right))

theorem inside (ok fit : Bool) (used k width total count offset : Nat)
    (h : And (Bool.rec (motive := fun _ => Bool) false fit ok = true)
      (Nat.le (Nat.add (Nat.mul (natDiv (Nat.sub (Nat.add used (pow2' k)) 1)
        (pow2' k)) (pow2' k)) width) total))
    (off : Nat.le offset (Nat.mul (Nat.rec (motive := fun _ => Nat) 0
        (fun _ _ => Nat.rec (motive := fun _ => Nat) 0 (fun _ _ =>
          Nat.mul (natDiv (Nat.sub (Nat.add used (pow2' k)) 1) (pow2' k)) (pow2' k))
          count) used) 1)) :
    And (fit = true) (Nat.le (Nat.add offset width) total) :=
  let start := Nat.mul (natDiv (Nat.sub (Nat.add used (pow2' k)) 1) (pow2' k)) (pow2' k)
  have atMost : Nat.le offset start :=
    NatLemmas.le_trans _ _ _ off
      (NatLemmas.le_trans _ _ _ (le_of_eq' _ _ (zero_add' _)) (cursor used count start))
  And.intro (inherited ok fit h.left).right
    (NatLemmas.le_trans _ _ _ (add_le_add_right' _ _ width atMost) h.right)

/-- Identical generic fields are represented by an array layout. Each
prefix ends on an element boundary, so aligning it adds no padding. -/
theorem scale (a b k : Nat) (h : Nat.le a b) : Nat.le (Nat.mul a k) (Nat.mul b k) := by
  induction h with
  | refl => exact Nat.le.refl
  | @step n _ ih =>
    exact NatLemmas.le_trans _ _ _ ih
      (NatLemmas.le_trans _ _ _ (le_add _ k) (le_of_eq' _ _ (succ_mul' n k).symm))

theorem aligned (used k q : Nat) (h : used = Nat.mul q (pow2' k)) :
    Nat.mul (natDiv (Nat.sub (Nat.add used (pow2' k)) 1) (pow2' k)) (pow2' k) = used := by
  let a := pow2' k
  let m := Nat.sub (Nat.add used a) 1
  let i := natDiv m a
  apply le_antisymm' _ _ _ (rounded used k)
  have hm : Nat.le 1 (Nat.add used a) :=
    NatLemmas.le_trans _ _ _ (pow2_pos k) (NatLemmas.le_trans _ _ _ (le_add a used) (le_of_eq' _ _ (add_comm' a used)))
  have hi : Nat.le (Nat.mul i a) m :=
    NatLemmas.le_trans _ _ _ (le_add _ (natMod m a)) (le_of_eq' _ _ (div_mod_eq m a).symm)
  have bound : Nat.le i q := le_of_not_lt _ _ fun out =>
    let e := (congrArg (fun n => Nat.add n a) h).trans (succ_mul' q a).symm
    let over := NatLemmas.le_trans _ _ _ (le_of_eq' _ _ ((sub_add_cancel' _ _ hm).trans e)) (scale _ _ a out)
    not_succ_le_self' m (NatLemmas.le_trans _ _ _ over hi)
  exact NatLemmas.le_trans _ _ _ (scale _ _ a bound) (le_of_eq' _ _ h.symm)

theorem uniformStart (width : Nat) :
    And (true = true) (0 = Nat.mul 0 width) :=
  And.intro rfl (zero_mul' width).symm

theorem uniformStep (used k m i : Nat) (ok fit : Bool)
    (prev : And (ok = true) (used = Nat.mul i (Nat.mul m (pow2' k)))) (h : fit = true) :
    And (Bool.rec (motive := fun _ => Bool) false fit ok = true)
      (Nat.add (Nat.mul (natDiv (Nat.sub (Nat.add used (pow2' k)) 1) (pow2' k)) (pow2' k))
        (Nat.mul m (pow2' k)) = Nat.mul (Nat.succ i) (Nat.mul m (pow2' k))) :=
  let atBoundary := aligned used k (Nat.mul i m) (prev.right.trans (mul_assoc' _ _ _).symm)
  And.intro (Eq.rec (motive := fun x _ => Bool.rec (motive := fun _ => Bool) false fit x = true) h prev.left.symm)
    ((congrArg (fun n => Nat.add n (Nat.mul m (pow2' k))) (atBoundary.trans prev.right)).trans
      (succ_mul' _ _).symm)

theorem uniformEnd (used width i n total : Nat) (ok fit : Bool)
    (prev : And (ok = true) (used = Nat.mul i width))
    (arr : And (fit = true) (total = Nat.mul n width)) (le : Nat.le i n) :
    And (ok = true) (Nat.le used total) :=
  And.intro prev.left (NatLemmas.le_trans _ _ _ (le_of_eq' _ _ prev.right)
    (NatLemmas.le_trans _ _ _ (scale _ _ width le) (le_of_eq' _ _ arr.right.symm)))

theorem bleOfLe (a b : Nat) (h : Nat.le a b) : Nat.ble a b = true := by
  cases e : Nat.ble a b with
  | false => exact False.elim (not_succ_le_self' b
      (NatLemmas.le_trans _ _ _ (ble_false_lt a b e) h))
  | true => rfl

theorem selectedYes (α : Type) (p : α → Prop) (b : Bool) (fail : α) (pass : b = true → α)
    (ok : b = true) (good : ∀ h, p (pass h)) : p (select α b fail pass) := by
  cases b
  · exact contradiction _ ok
  · exact good rfl

/-- The extent of a byte offset which is known to fit. -/
theorem madeOffset (α : Type) (size : α → Nat) (max n : Nat) (fail : α)
    (pass : Nat.ble (Nat.mul n 1) max = true → Nat.ble 1 (Nat.succ max) = true → α)
    (good : ∀ x y, size (pass x y) = Nat.mul n 1) (le : Nat.le n max) :
    size (select α (Nat.ble (Nat.mul n 1) max) fail fun x =>
      select α (Nat.ble 1 (Nat.succ max)) fail (pass x)) = n :=
  let p := fun t => size t = n
  have one : Nat.mul n 1 = n := zero_add' n
  selectedYes α p _ fail _ (bleOfLe _ _ (NatLemmas.le_trans _ _ _ (le_of_eq' _ _ one) le))
    fun x => selectedYes α p _ fail (pass x) rfl fun y => (good x y).trans one

theorem exactCursor (used count start align : Nat) (alignedAt : start = used)
    (bound : Nat.le used (Nat.mul count align)) :
    Nat.rec (motive := fun _ => Nat) 0
      (fun _ _ => Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => start) count) used = used := by
  cases used with
  | zero => rfl
  | succ j =>
    cases count with
    | zero => exact False.elim (not_succ_le_zero' j
        (NatLemmas.le_trans _ _ _ bound (le_of_eq' _ _ (zero_mul' align))))
    | succ _ => exact alignedAt

theorem uniformOffset (used k m i count align max offset : Nat)
    (atIndex : used = Nat.mul i (Nat.mul m (pow2' k)))
    (bound : Nat.le used (Nat.mul count align))
    (fits : Nat.le (Nat.mul count align) max)
    (atByte : (fun pos : Nat => Nat.le pos max → offset = pos) (Nat.rec (motive := fun _ => Nat) 0
      (fun _ _ => Nat.rec (motive := fun _ => Nat) 0 (fun _ _ =>
        Nat.mul (natDiv (Nat.sub (Nat.add used (pow2' k)) 1) (pow2' k)) (pow2' k)) count) used)) :
    offset = Nat.mul i (Nat.mul m (pow2' k)) :=
  let boundary := aligned used k (Nat.mul i m) (atIndex.trans (mul_assoc' _ _ _).symm)
  let cursorEq := exactCursor used count _ align boundary bound
  let le := NatLemmas.le_trans _ _ _ (le_of_eq' _ _ cursorEq)
    (NatLemmas.le_trans _ _ _ bound fits)
  (atByte le).trans (cursorEq.trans atIndex)

/-! ## Two layouts of one extent

A slot and its payload, and two records of such parts, have layouts that
agree in the exponent, the count and the range flag. They need not be one
term: only the payload may be marked as a pointer. -/

theorem cancelLe (i q a : Nat) (ha : Nat.le 1 a) (h : Nat.mul i a = Nat.mul q a) : Nat.le i q :=
  le_of_not_lt _ _ fun out =>
    let over := NatLemmas.le_trans _ _ _ (le_of_eq' _ _ (succ_mul' q a).symm)
      (NatLemmas.le_trans _ _ _ (scale _ _ a out) (le_of_eq' _ _ h))
    not_succ_le_self' _ (NatLemmas.le_trans _ _ _ (add_le_add_left' (Nat.mul q a) 1 a ha) over)

/-- `m` units of `2^k` bytes are counted as `m`. -/
theorem counted (k m : Nat) :
    natDiv (Nat.sub (Nat.add (Nat.mul m (pow2' k)) (pow2' k)) 1) (pow2' k) = m :=
  let h := aligned (Nat.mul m (pow2' k)) k m rfl
  le_antisymm' _ _ (cancelLe _ _ _ (pow2_pos k) h) (cancelLe _ _ _ (pow2_pos k) h.symm)

/-- An extent within both limits passes both tests of Layout.make. -/
theorem madeExact (α : Type) (lg ct : α → Nat) (fit : α → Bool) (max k m : Nat) (fail : α)
    (pass : Nat.ble (Nat.mul m (pow2' k)) max = true →
      Nat.ble (pow2' k) (Nat.succ max) = true → α)
    (good : ∀ x y, And (lg (pass x y) = k) (And (ct (pass x y) = m) (fit (pass x y) = true)))
    (h : And (Nat.le (Nat.mul m (pow2' k)) max) (Nat.le (pow2' k) (Nat.succ max))) :
    let r := select α (Nat.ble (Nat.mul m (pow2' k)) max) fail fun x =>
      select α (Nat.ble (pow2' k) (Nat.succ max)) fail (pass x)
    And (lg r = k) (And (ct r = m) (fit r = true)) :=
  let p := fun r => And (lg r = k) (And (ct r = m) (fit r = true))
  selectedYes α p _ fail _ (bleOfLe _ _ h.left)
    fun x => selectedYes α p _ fail (pass x) (bleOfLe _ _ h.right) fun y => good x y

/-- Parts with the extent of one layout make that layout's extent. -/
theorem settled (α : Type) (lg ct : α → Nat) (fit : α → Bool) (make : Nat → Nat → α)
    (max bytes log k m : Nat) (ok f : Bool)
    (made : ∀ k m, And (Nat.le (Nat.mul m (pow2' k)) max) (Nat.le (pow2' k) (Nat.succ max)) →
      And (lg (make k m) = k) (And (ct (make k m) = m) (fit (make k m) = true)))
    (h : And (bytes = Nat.mul m (pow2' k)) (And (log = k) (ok = f)))
    (within : And (Nat.le (Nat.mul m (pow2' k)) max) (Nat.le (pow2' k) (Nat.succ max))) :
    let r := make log (natDiv (Nat.sub (Nat.add bytes (pow2' log)) 1) (pow2' log))
    And (lg r = k) (And (ct r = m) (Bool.rec (motive := fun _ => Bool) false (fit r) ok = f)) := by
  rw [h.left, h.right.left, h.right.right, counted k m]
  have e := made k m within
  refine And.intro e.left (And.intro e.right.left ?_)
  rw [e.right.right]
  cases f <;> rfl

theorem largerZero (n : Nat) : Bool.rec (motive := fun _ => Nat) 0 n (Nat.ble 0 n) = n := by
  rw [bleOfLe 0 n (zero_le' n)]

/-- The first field of a record starts at 0. -/
theorem firstField (k size : Nat) (f : Bool) :
    And (Nat.add (Nat.mul (natDiv (Nat.sub (Nat.add 0 (pow2' k)) 1) (pow2' k)) (pow2' k)) size = size)
      (And (Bool.rec (motive := fun _ => Nat) 0 k (Nat.ble 0 k) = k)
        (Bool.rec (motive := fun _ => Bool) false f true = f)) := by
  refine And.intro ?_ (And.intro (largerZero k) rfl)
  rw [aligned 0 k 0 (zero_mul' (pow2' k)).symm]
  exact zero_add' size

theorem firstVariant (k size : Nat) (f : Bool) :
    And (Bool.rec (motive := fun _ => Nat) 0 size (Nat.ble 0 size) = size)
      (And (Bool.rec (motive := fun _ => Nat) 0 k (Nat.ble 0 k) = k)
        (Bool.rec (motive := fun _ => Bool) false f true = f)) :=
  And.intro (largerZero size) (And.intro (largerZero k) rfl)

/-- A part is placed by the three numbers of the parts before it and by
its own three. -/
theorem placedSame (place : Nat → Nat → Nat → Nat) (b b' g g' k k' m m' : Nat) (o o' f f' : Bool)
    (parts : And (b = b') (And (g = g') (o = o')))
    (part : And (k = k') (And (m = m') (f = f'))) :
    And (place b k (Nat.mul m (pow2' k)) = place b' k' (Nat.mul m' (pow2' k')))
      (And (Bool.rec (motive := fun _ => Nat) g k (Nat.ble g k) =
          Bool.rec (motive := fun _ => Nat) g' k' (Nat.ble g' k'))
        (Bool.rec (motive := fun _ => Bool) false f o =
          Bool.rec (motive := fun _ => Bool) false f' o')) := by
  rw [parts.left, parts.right.left, parts.right.right, part.left, part.right.left, part.right.right]
  exact And.intro rfl (And.intro rfl rfl)

theorem builtSame (α : Type) (lg ct : α → Nat) (fit : α → Bool) (build : Nat → Nat → α)
    (x x' y y' : Nat) (o o' : Bool) (h : And (x = x') (And (y = y') (o = o'))) :
    And (lg (build x y) = lg (build x' y')) (And (ct (build x y) = ct (build x' y'))
      (Bool.rec (motive := fun _ => Bool) false (fit (build x y)) o =
        Bool.rec (motive := fun _ => Bool) false (fit (build x' y')) o')) := by
  rw [h.left, h.right.left, h.right.right]
  exact And.intro rfl (And.intro rfl rfl)

theorem threeRefl (x y : Nat) (z : Bool) : And (x = x) (And (y = y) (z = z)) :=
  And.intro rfl (And.intro rfl rfl)

theorem threeSymm (x x' y y' : Nat) (z z' : Bool) (h : And (x = x') (And (y = y') (z = z'))) :
    And (x' = x) (And (y' = y) (z' = z)) :=
  And.intro h.left.symm (And.intro h.right.left.symm h.right.right.symm)

theorem threeTrans (x x' x'' y y' y'' : Nat) (z z' z'' : Bool)
    (h : And (x = x') (And (y = y') (z = z'))) (g : And (x' = x'') (And (y' = y'') (z' = z''))) :
    And (x = x'') (And (y = y'') (z = z'')) :=
  And.intro (h.left.trans g.left)
    (And.intro (h.right.left.trans g.right.left) (h.right.right.trans g.right.right))

/-- What `layout_size`, `layout_align` and `layout_fits` read. -/
theorem threeRead (k k' m m' : Nat) (f f' : Bool) (h : And (k = k') (And (m = m') (f = f'))) :
    And (Nat.mul m (pow2' k) = Nat.mul m' (pow2' k')) (And (pow2' k = pow2' k')
      (And (f = true → f' = true) (f' = true → f = true))) := by
  rw [h.left, h.right.left, h.right.right]
  exact And.intro rfl (And.intro rfl (And.intro (fun x => x) (fun x => x)))

#export_definitions exported [
  "Layout.made_exact", madeExact; "Layout.settled", settled;
  "Layout.first_field", firstField; "Layout.first_variant", firstVariant;
  "Layout.placed_same", placedSame; "Layout.built_same", builtSame;
  "Layout.three_refl", threeRefl; "Layout.three_symm", threeSymm;
  "Layout.three_trans", threeTrans; "Layout.three_read", threeRead;
  "Layout.made_offset", madeOffset; "Layout.uniform_offset_eq", uniformOffset;
  "Layout.made_clipped", madeClipped; "Layout.clipped_array", clippedArray;
  "Layout.same_size", sameSize;
  "Layout.nonempty_made", nonemptyMade; "Layout.nonempty_repeat", nonemptyArray;
  "Layout.uniform_start", uniformStart; "Layout.uniform_step", uniformStep;
  "Layout.uniform_end", uniformEnd;
  "Layout.checked_size", made; "Layout.repeat_size", array;
  "Layout.round_le", rounded; "Layout.made_le", madeLe; "Layout.cursor_le", cursor;
  "Layout.finish", finish; "Layout.previous", previous; "Layout.inside", inside]

def definitions : List ProofKernel.Definition := Exported.parse exported

end Proverb.CoreSpec.LayoutLemmas
