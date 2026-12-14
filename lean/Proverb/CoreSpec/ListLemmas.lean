import Proverb.CoreSpec.NatLemmas

/-!
# The prelude's list operations and their length lemmas

The contents of arrays and slices are lists (RFC 0031), and Core reads and
writes them through these operations (`core.check.element`,
`core.check.len`):

* `List.get T l i h`, the element at `i`, given `h : i < List.length T l`;
* `List.modify T l i f`, the list with the element `x` at `i` replaced by
  `f x` (the list itself where `i` is past its end): a write through a
  path that goes through an element (`core.check.call.part`);
* `List.take T n l` and `List.drop T n l`, the first `n` elements and the
  rest; the range `lo..hi` of `l` is `List.drop T lo (List.take T hi l)`;
* `List.replicate T n v`, `n` copies of `v`.

The lemmas carry a snapshot's length fact across them: a slice's snapshot
holds the proof that its length fits `usize`, an array's that its length is
its type's.

Each is written over `PList`, a mirror of the prelude's `List` that the
export writes as the prelude's own type, constructors and recursor
(`Exported.listAliases`), and `length`, written as `List.length`. The
definitions are terms of the recursors, so that they export over the
vocabulary; the lemmas are proved with tactics and exported like
`NatLemmas`.
-/
namespace Proverb.CoreSpec.ListLemmas
open NatLemmas

inductive PList (T : Type) : Type where
  | Nil : PList T
  | Cons : T → PList T → PList T

/-- `List.length`, as the prelude defines it (`Lists.length`). -/
noncomputable def length {T : Type} (l : PList T) : Nat :=
  PList.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih + 1) l

noncomputable def get {T : Type} (l : PList T) : (i : Nat) → i < length l → T :=
  PList.rec (motive := fun l => (i : Nat) → i < length l → T)
    (fun i h => False.elim (not_succ_le_zero' i h))
    (fun x r ih i => Nat.rec (motive := fun i => i < length (PList.Cons x r) → T)
      (fun _ => x) (fun j _ h => ih j (le_of_succ_le_succ' (Nat.succ j) (length r) h)) i)
    l

noncomputable def modify {T : Type} (l : PList T) (i : Nat) (f : T → T) : PList T :=
  PList.rec (motive := fun _ => Nat → PList T) (fun _ => PList.Nil)
    (fun x r ih i => Nat.rec (motive := fun _ => PList T) (PList.Cons (f x) r) (fun j _ => PList.Cons x (ih j)) i)
    l i

noncomputable def take {T : Type} (n : Nat) (l : PList T) : PList T :=
  PList.rec (motive := fun _ => Nat → PList T) (fun _ => PList.Nil)
    (fun x _ ih n => Nat.rec (motive := fun _ => PList T) PList.Nil (fun j _ => PList.Cons x (ih j)) n)
    l n

noncomputable def drop {T : Type} (n : Nat) (l : PList T) : PList T :=
  Nat.rec (motive := fun _ => PList T → PList T) (fun l => l)
    (fun _ ih l => PList.rec (motive := fun _ => PList T) PList.Nil (fun _ r _ => ih r) l)
    n l

noncomputable def replicate {T : Type} (n : Nat) (v : T) : PList T :=
  Nat.rec (motive := fun _ => PList T) PList.Nil (fun _ r => PList.Cons v r) n

/-- `length (modify l i f) = length l`. -/
theorem length_modify {T : Type} (l : PList T) : (i : Nat) → (f : T → T) → length (modify l i f) = length l := by
  induction l with
  | Nil => intro _ _; exact Eq.refl _
  | Cons x r ih =>
    intro i f
    cases i with
    | zero => exact Eq.refl _
    | succ j => exact congrArg (fun n => Nat.add n 1) (ih j f)

/-- A fact of a list's length holds of the length of the list with one
element replaced: a slice's `usize` range and an array's length. -/
theorem modify_keeps (T : Type) (P : Nat → Prop) (l : PList T) (i : Nat) (f : T → T) (h : P (length l)) :
    P (length (modify l i f)) :=
  Eq.rec (motive := fun n _ => P n) h (length_modify l i f).symm

/-- `length (replicate n v) = n`. -/
theorem length_replicate (T : Type) (n : Nat) (v : T) : length (replicate n v) = n := by
  induction n with
  | zero => exact Eq.refl _
  | succ k ih => exact congrArg (fun n => Nat.add n 1) ih

/-- Every in-bounds read of a repeated value yields that value. -/
theorem get_replicate (T : Type) (n : Nat) (v : T) (j : Nat)
    (h : j < length (replicate n v)) : get (replicate n v) j h = v := by
  induction n generalizing j with
  | zero => exact False.elim (not_succ_le_zero' j h)
  | succ n ih =>
    cases j with
    | zero => exact Eq.refl _
    | succ j => exact ih j (le_of_succ_le_succ' (Nat.succ j) (length (replicate n v)) h)

theorem take_le {T : Type} (l : PList T) : (n : Nat) → Nat.le (length (take n l)) n := by
  induction l with
  | Nil => intro n; exact zero_le' n
  | Cons x r ih =>
    intro n
    cases n with
    | zero => exact Nat.le.refl
    | succ j => exact succ_le_succ' _ _ (ih j)

theorem drop_le {T : Type} (n : Nat) : (l : PList T) → Nat.le (length (drop n l)) (length l) := by
  induction n with
  | zero => intro l; exact Nat.le.refl
  | succ k ih =>
    intro l
    cases l with
    | Nil => exact Nat.le.refl
    | Cons x r => exact Nat.le.step (ih r)

/-- The range `lo..hi` of a list is at most `hi` long, so a range of an
array or a slice fits `usize` when `hi` does. -/
theorem range_le (T : Type) (lo hi : Nat) (l : PList T) :
    Nat.le (length (drop lo (take hi l))) hi :=
  le_trans _ _ _ (drop_le lo (take hi l)) (take_le l hi)

/-- `i < n` and `length l = n` give `i < length l`: an index in an array's
bounds is in its list's. -/
theorem index_lt (T : Type) (l : PList T) (i n : Nat) (h : Nat.le (Nat.succ i) n) (e : length l = n) :
    Nat.le (Nat.succ i) (length l) :=
  Eq.rec (motive := fun m _ => Nat.le (Nat.succ i) m) h e.symm

/-- Read a position through a write. Both indices are naturals. The
recursors compute to the update exactly at the written position. -/
noncomputable def atIndex (T : Type) (i j : Nat) (f : T → T) (x : T) : T :=
  Nat.rec (motive := fun _ => Nat → T)
    (fun j => Nat.rec (motive := fun _ => T) (f x) (fun _ _ => x) j)
    (fun _ ih j => Nat.rec (motive := fun _ => T) x (fun k _ => ih k) j)
    i j

theorem before_modify (T : Type) (l : PList T) (i : Nat) (f : T → T) (j : Nat)
    (h : j < length (modify l i f)) : j < length l :=
  Eq.rec (motive := fun n _ => Nat.le (Nat.succ j) n) h (length_modify l i f)

theorem get_modify (T : Type) (l : PList T) (i : Nat) (f : T → T) (j : Nat)
    (h : j < length (modify l i f)) (old : j < length l) :
    get (modify l i f) j h = atIndex T i j f (get l j old) := by
  induction l generalizing i j with
  | Nil => exact False.elim (not_succ_le_zero' j old)
  | Cons x r ih =>
    cases i with
    | zero => cases j <;> exact Eq.refl _
    | succ k =>
      cases j with
      | zero => exact Eq.refl _
      | succ m =>
        exact ih k m
          (le_of_succ_le_succ' (Nat.succ m) (length (modify r k f)) h)
          (le_of_succ_le_succ' (Nat.succ m) (length r) old)

/-- Specialize the read-back theorem without reducing a symbolic index. -/
theorem at_same (T : Type) (i : Nat) (f : T → T) (x : T) :
    atIndex T i i f x = f x := by
  induction i with
  | zero => exact Eq.refl _
  | succ _ ih => exact ih

theorem at_other (T : Type) (i j : Nat) (f : T → T) (x : T)
    (apart : i = j → False) : atIndex T i j f x = x := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact False.elim (apart (Eq.refl _))
    | succ _ => exact Eq.refl _
  | succ i ih =>
    cases j with
    | zero => exact Eq.refl _
    | succ j => exact ih j (fun h => apart (congrArg Nat.succ h))

theorem get_same (T : Type) (l : PList T) (i : Nat) (f : T → T) (j : Nat)
    (h : j < length (modify l i f)) (old : j < length l) (same : i = j) :
    get (modify l i f) j h = f (get l j old) :=
  (get_modify T l i f j h old).trans
    (Eq.rec (motive := fun k _ => atIndex T i k f (get l j old) = f (get l j old))
      (at_same T i f (get l j old)) same)

theorem get_other (T : Type) (l : PList T) (i : Nat) (f : T → T) (j : Nat)
    (h : j < length (modify l i f)) (old : j < length l) (apart : i = j → False) :
    get (modify l i f) j h = get l j old :=
  (get_modify T l i f j h old).trans (at_other T i j f _ apart)

/-- Replace a borrowed interval in the parent's snapshot. Map over the
parent, so its length is independent of the replacement list. Keep the
old element if the replacement is short, and never use a replacement
element beyond the end of the interval. -/
noncomputable def mapIndex {T : Type} (l : PList T) (f : Nat → T → T) : PList T :=
  PList.rec (motive := fun _ => (Nat → T → T) → PList T) (fun _ => PList.Nil)
    (fun x _ ih g => PList.Cons (g 0 x) (ih (fun i => g (Nat.succ i)))) l f

theorem length_mapIndex {T : Type} (l : PList T) (f : Nat → T → T) :
    length (mapIndex l f) = length l := by
  induction l generalizing f with
  | Nil => rfl
  | Cons x r ih => exact congrArg (fun n => Nat.add n 1) (ih (fun i => f (Nat.succ i)))

theorem get_mapIndex {T : Type} (l : PList T) (f : Nat → T → T) (j : Nat)
    (h : j < length (mapIndex l f)) (old : j < length l) :
    get (mapIndex l f) j h = f j (get l j old) := by
  induction l generalizing f j with
  | Nil => exact False.elim (not_succ_le_zero' j old)
  | Cons x r ih =>
    cases j with
    | zero => rfl
    | succ j =>
      let g := fun i => f (Nat.succ i)
      exact ih g j (le_of_succ_le_succ' _ (length (mapIndex r g)) h)
        (le_of_succ_le_succ' _ (length r) old)

noncomputable def getOr {T : Type} (l : PList T) (j : Nat) (x : T) : T :=
  PList.rec (motive := fun _ => Nat → T) (fun _ => x)
    (fun y _ ih i => Nat.rec (motive := fun _ => T) y (fun k _ => ih k) i) l j

theorem getOr_eq {T : Type} (l : PList T) (j : Nat) (x : T) (h : j < length l) :
    getOr l j x = get l j h := by
  induction l generalizing j with
  | Nil => exact False.elim (not_succ_le_zero' j h)
  | Cons y r ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j (le_of_succ_le_succ' _ (length r) h)

noncomputable def inRange {T : Type} (lo hi : Nat) (xs : PList T) (j : Nat) (x : T) : T :=
  Bool.rec (motive := fun _ => T) x
    (Bool.rec (motive := fun _ => T) (getOr xs (Nat.sub j lo) x) x (Nat.ble hi j))
    (Nat.ble lo j)

noncomputable def splice {T : Type} (l : PList T) (lo hi : Nat) (xs : PList T) : PList T :=
  mapIndex l (inRange lo hi xs)

theorem length_splice {T : Type} (l : PList T) (lo hi : Nat) (xs : PList T) :
    length (splice l lo hi xs) = length l :=
  length_mapIndex l (inRange lo hi xs)

theorem splice_keeps (T : Type) (P : Nat → Prop) (l : PList T) (lo hi : Nat) (xs : PList T)
    (h : P (length l)) : P (length (splice l lo hi xs)) :=
  Eq.rec (motive := fun n _ => P n) h (length_splice l lo hi xs).symm

theorem before_splice (T : Type) (l : PList T) (lo hi : Nat) (xs : PList T) (j : Nat)
    (h : j < length (splice l lo hi xs)) : j < length l :=
  Eq.rec (motive := fun n _ => Nat.le (Nat.succ j) n) h (length_splice l lo hi xs)

theorem get_splice (T : Type) (l : PList T) (lo hi : Nat) (xs : PList T) (j : Nat)
    (h : j < length (splice l lo hi xs)) (old : j < length l) :
    get (splice l lo hi xs) j h = inRange lo hi xs j (get l j old) :=
  get_mapIndex l (inRange lo hi xs) j h old

theorem ble_of_le (a b : Nat) (h : a ≤ b) : Nat.ble a b = true := by
  cases hb : Nat.ble a b with
  | true => rfl
  | false => exact False.elim (not_succ_le_self' b (le_trans _ _ _ (ble_false_lt a b hb) h))

theorem ble_of_gt (a b : Nat) (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact False.elim (not_succ_le_self' b (le_trans _ _ _ h (ble_true_le a b hb)))

theorem get_splice_inside (T : Type) (l : PList T) (lo hi : Nat) (xs : PList T) (j : Nat)
    (h : j < length (splice l lo hi xs)) (old : j < length l)
    (left : lo ≤ j) (right : j < hi) (k : Nat.sub j lo < length xs) :
    get (splice l lo hi xs) j h = get xs (Nat.sub j lo) k := by
  refine (get_splice T l lo hi xs j h old).trans ?_
  unfold inRange
  rw [ble_of_le lo j left, ble_of_gt hi j right]
  exact getOr_eq xs _ _ k

theorem get_splice_left (T : Type) (l : PList T) (lo hi : Nat) (xs : PList T) (j : Nat)
    (h : j < length (splice l lo hi xs)) (old : j < length l)
    (apart : j < lo) :
    get (splice l lo hi xs) j h = get l j old := by
  refine (get_splice T l lo hi xs j h old).trans ?_
  unfold inRange
  rw [ble_of_gt lo j apart]

theorem get_splice_right (T : Type) (l : PList T) (lo hi : Nat) (xs : PList T) (j : Nat)
    (h : j < length (splice l lo hi xs)) (old : j < length l)
    (apart : hi ≤ j) :
    get (splice l lo hi xs) j h = get l j old := by
  refine (get_splice T l lo hi xs j h old).trans ?_
  unfold inRange
  rw [ble_of_le hi j apart]
  cases Nat.ble lo j <;> rfl

#export_definitions exported [
  "List.get", get; "List.modify", modify; "List.take", take; "List.drop", drop; "List.replicate", replicate;
  "List.length_modify", length_modify; "List.modify_keeps", modify_keeps; "List.length_replicate", length_replicate;
  "List.get_replicate", get_replicate; "List.take_le", take_le; "List.drop_le", drop_le; "List.range_le", range_le; "List.index_lt", index_lt;
  "List.atIndex", atIndex; "List.before_modify", before_modify; "List.get_modify", get_modify;
  "List.at_same", at_same; "List.at_other", at_other; "List.get_same", get_same; "List.get_other", get_other;
  "List.mapIndex", mapIndex; "List.length_mapIndex", length_mapIndex; "List.get_mapIndex", get_mapIndex;
  "List.getOr", getOr; "List.getOr_eq", getOr_eq; "List.inRange", inRange; "List.splice", splice;
  "List.length_splice", length_splice; "List.splice_keeps", splice_keeps; "List.before_splice", before_splice;
  "List.get_splice", get_splice; "List.get_splice_inside", get_splice_inside; "List.get_splice_left", get_splice_left;
  "List.get_splice_right", get_splice_right]

/-- The exported operations and lemmas, each after the library constants
it uses. -/
def definitions : List ProofKernel.Definition := Exported.parse exported

end Proverb.CoreSpec.ListLemmas
