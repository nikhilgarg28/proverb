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

universe u

inductive PList (T : Type u) : Type u where
  | Nil : PList T
  | Cons : T → PList T → PList T

/-- `List.length`, as the prelude defines it. -/
noncomputable def length {T : Type u} (l : PList T) : Nat :=
  PList.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih + 1) l

noncomputable def get {T : Type u} (l : PList T) : (i : Nat) → i < length l → T :=
  PList.rec (motive := fun l => (i : Nat) → i < length l → T)
    (fun i h => False.elim (not_succ_le_zero' i h))
    (fun x r ih i => Nat.rec (motive := fun i => i < length (PList.Cons x r) → T)
      (fun _ => x) (fun j _ h => ih j (le_of_succ_le_succ' (Nat.succ j) (length r) h)) i)
    l

noncomputable def modify {T : Type u} (l : PList T) (i : Nat) (f : T → T) : PList T :=
  PList.rec (motive := fun _ => Nat → PList T) (fun _ => PList.Nil)
    (fun x r ih i => Nat.rec (motive := fun _ => PList T) (PList.Cons (f x) r) (fun j _ => PList.Cons x (ih j)) i)
    l i

noncomputable def take {T : Type u} (n : Nat) (l : PList T) : PList T :=
  PList.rec (motive := fun _ => Nat → PList T) (fun _ => PList.Nil)
    (fun x _ ih n => Nat.rec (motive := fun _ => PList T) PList.Nil (fun j _ => PList.Cons x (ih j)) n)
    l n

noncomputable def drop {T : Type u} (n : Nat) (l : PList T) : PList T :=
  Nat.rec (motive := fun _ => PList T → PList T) (fun l => l)
    (fun _ ih l => PList.rec (motive := fun _ => PList T) PList.Nil (fun _ r _ => ih r) l)
    n l

noncomputable def replicate {T : Type u} (n : Nat) (v : T) : PList T :=
  Nat.rec (motive := fun _ => PList T) PList.Nil (fun _ r => PList.Cons v r) n

/-- `length (modify l i f) = length l`. -/
theorem length_modify {T : Type u} (l : PList T) : (i : Nat) → (f : T → T) → length (modify l i f) = length l := by
  induction l with
  | Nil => intro _ _; exact Eq.refl _
  | Cons x r ih =>
    intro i f
    cases i with
    | zero => exact Eq.refl _
    | succ j => exact congrArg (fun n => Nat.add n 1) (ih j f)

/-- A fact of a list's length holds of the length of the list with one
element replaced: a slice's `usize` range and an array's length. -/
theorem modify_keeps (T : Type u) (P : Nat → Prop) (l : PList T) (i : Nat) (f : T → T) (h : P (length l)) :
    P (length (modify l i f)) :=
  Eq.rec (motive := fun n _ => P n) h (length_modify l i f).symm

/-- Restore in place. Stop at the cut even if the replacement is longer.
A short input leaves the remainder unchanged. No element is inserted or removed. -/
noncomputable def overwrite {T : Type u} (xs : PList T) (l : PList T) (i : Nat) : PList T :=
  PList.rec (motive := fun _ => PList T → Nat → PList T) (fun a _ => a)
    (fun x _ ih a j => ih (modify a j (fun _ => x)) (Nat.succ j)) xs l i

theorem length_overwrite {T : Type u} (xs : PList T) :
    (l : PList T) → (i : Nat) → length (overwrite xs l i) = length l := by
  induction xs with
  | Nil => intro _ _; exact Eq.refl _
  | Cons x _ ih =>
    intro l i
    exact (ih (modify l i (fun _ => x)) (Nat.succ i)).trans (length_modify l i (fun _ => x))

noncomputable def splice {T : Type u} (l : PList T) (lo hi : Nat) (xs : PList T) : PList T :=
  overwrite (take (Nat.sub hi lo) xs) l lo

theorem splice_keeps (T : Type u) (P : Nat → Prop) (l : PList T) (lo hi : Nat) (xs : PList T)
    (h : P (length l)) : P (length (splice l lo hi xs)) :=
  Eq.rec (motive := fun n _ => P n) h (length_overwrite (take (Nat.sub hi lo) xs) l lo).symm

/-- `length (replicate n v) = n`. -/
theorem length_replicate (T : Type u) (n : Nat) (v : T) : length (replicate n v) = n := by
  induction n with
  | zero => exact Eq.refl _
  | succ k ih => exact congrArg (fun n => Nat.add n 1) ih

/-- Each element of `replicate n v` is `v`. -/
theorem get_replicate (T : Type u) (n : Nat) (v : T) : (i : Nat) → (h : i < length (replicate n v)) → get (replicate n v) i h = v := by
  induction n with
  | zero => exact fun i h => False.elim (not_succ_le_zero' i h)
  | succ k ih =>
    intro i
    cases i with
    | zero => exact fun _ => Eq.refl _
    | succ j => exact fun h => ih j (le_of_succ_le_succ' (Nat.succ j) (length (replicate k v)) h)

/-- What a write at `i` leaves at an index equal to `i`. -/
theorem get_modify_same (T : Type u) (l : PList T) (f : T → T) (i j : Nat) (e : i = j) :
    (h : j < length (modify l i f)) → (h' : j < length l) → get (modify l i f) j h = f (get l j h') :=
  Eq.rec (motive := fun j _ => (h : j < length (modify l i f)) → (h' : j < length l) →
      get (modify l i f) j h = f (get l j h'))
    ((by
      induction l with
      | Nil => exact fun i _ h' => False.elim (not_succ_le_zero' i h')
      | Cons x r ih =>
        intro i
        cases i with
        | zero => exact fun _ _ => Eq.refl _
        | succ k =>
          exact fun h h' => ih k (le_of_succ_le_succ' (Nat.succ k) (length (modify r k f)) h)
            (le_of_succ_le_succ' (Nat.succ k) (length r) h') :
      (i : Nat) → (h : i < length (modify l i f)) → (h' : i < length l) →
        get (modify l i f) i h = f (get l i h')) i)
    e

/-- A write at `i` leaves the element at any other index as it was. -/
theorem get_modify_other (T : Type u) (l : PList T) (f : T → T) :
    (i j : Nat) → (ne : i = j → False) → (h : j < length (modify l i f)) → (h' : j < length l) →
      get (modify l i f) j h = get l j h' := by
  induction l with
  | Nil => exact fun _ j _ _ h' => False.elim (not_succ_le_zero' j h')
  | Cons x r ih =>
    intro i j
    cases i with
    | zero =>
      cases j with
      | zero => exact fun ne _ _ => False.elim (ne (Eq.refl _))
      | succ k => exact fun _ _ _ => Eq.refl _
    | succ m =>
      cases j with
      | zero => exact fun _ _ _ => Eq.refl _
      | succ k =>
        exact fun ne h h' => ih m k (fun e => ne (congrArg Nat.succ e))
          (le_of_succ_le_succ' (Nat.succ k) (length (modify r m f)) h)
          (le_of_succ_le_succ' (Nat.succ k) (length r) h')

theorem take_le {T : Type u} (l : PList T) : (n : Nat) → Nat.le (length (take n l)) n := by
  induction l with
  | Nil => intro n; exact zero_le' n
  | Cons x r ih =>
    intro n
    cases n with
    | zero => exact Nat.le.refl
    | succ j => exact succ_le_succ' _ _ (ih j)

theorem drop_le {T : Type u} (n : Nat) : (l : PList T) → Nat.le (length (drop n l)) (length l) := by
  induction n with
  | zero => intro l; exact Nat.le.refl
  | succ k ih =>
    intro l
    cases l with
    | Nil => exact Nat.le.refl
    | Cons x r => exact Nat.le.step (ih r)

/-- The range `lo..hi` of a list is at most `hi` long, so a range of an
array or a slice fits `usize` when `hi` does. -/
theorem range_le (T : Type u) (lo hi : Nat) (l : PList T) :
    Nat.le (length (drop lo (take hi l))) hi :=
  le_trans _ _ _ (drop_le lo (take hi l)) (take_le l hi)

/-- `length (take n l) = n` where `l` has as many. -/
theorem length_take {T : Type u} (l : PList T) :
    (n : Nat) → Nat.le n (length l) → length (take n l) = n := by
  induction l with
  | Nil =>
    intro n h
    cases n with
    | zero => exact Eq.refl _
    | succ j => exact (not_succ_le_zero' j h).elim
  | Cons x r ih =>
    intro n h
    cases n with
    | zero => exact Eq.refl _
    | succ j => exact congrArg (fun n => Nat.add n 1) (ih j (le_of_succ_le_succ' _ _ h))

/-- `length (drop n l) + n = length l` where `l` has `n`. -/
theorem length_drop {T : Type u} (n : Nat) :
    (l : PList T) → Nat.le n (length l) → Nat.add (length (drop n l)) n = length l := by
  induction n with
  | zero => intro l _; exact Eq.refl _
  | succ k ih =>
    intro l h
    cases l with
    | Nil => exact (not_succ_le_zero' k h).elim
    | Cons x r => exact congrArg (fun n => Nat.add n 1) (ih r (le_of_succ_le_succ' _ _ h))

/-- The range `lo..hi` of a list of length `n` is `hi - lo` long, as the
bounds proof of a range place gives it: a fact of every range borrowed. -/
theorem length_range (T : Type u) (l : PList T) (lo hi n : Nat)
    (h : And (Nat.le lo hi) (Nat.le hi n)) (e : length l = n) :
    Nat.add (length (drop lo (take hi l))) lo = hi :=
  have k : length (take hi l) = hi := length_take l hi (Eq.rec (motive := fun m _ => Nat.le hi m) h.right e.symm)
  (length_drop lo (take hi l) (Eq.rec (motive := fun m _ => Nat.le lo m) h.left k.symm)).trans k

/-- `i < n` and `length l = n` give `i < length l`: an index in an array's
bounds is in its list's. -/
theorem index_lt (T : Type u) (l : PList T) (i n : Nat) (h : Nat.le (Nat.succ i) n) (e : length l = n) :
    Nat.le (Nat.succ i) (length l) :=
  Eq.rec (motive := fun m _ => Nat.le (Nat.succ i) m) h e.symm

#export_definitions exported [
  "List.length", length; "List.get", get; "List.modify", modify; "List.take", take; "List.drop", drop; "List.replicate", replicate;
  "List.length_modify", length_modify; "List.modify_keeps", modify_keeps; "List.length_replicate", length_replicate; "List.get_replicate", get_replicate;
  "List.get_modify_same", get_modify_same; "List.get_modify_other", get_modify_other;
  "List.overwrite", overwrite; "List.length_overwrite", length_overwrite;
  "List.splice", splice; "List.splice_keeps", splice_keeps;
  "List.take_le", take_le; "List.drop_le", drop_le; "List.range_le", range_le;
  "List.length_take", length_take; "List.length_drop", length_drop; "List.length_range", length_range;
  "List.index_lt", index_lt]

/-- The exported operations and lemmas, each after the library constants
it uses. -/
def definitions : List ProofKernel.Definition := Exported.parse exported

/- The model of a sequence applies the element model pointwise. These
checks mirror Kernel.listMap. They do not add constants to the prelude. -/
section
variable {E M : Type}

noncomputable def modelList (f : E → M) (xs : PList E) : PList M :=
  PList.rec (motive := fun _ => PList M) PList.Nil (fun x _ ys => PList.Cons (f x) ys) xs

theorem model_length (f : E → M) (xs : PList E) :
    length (modelList f xs) = length xs := by
  induction xs with
  | Nil => rfl
  | Cons _ _ ih => exact congrArg Nat.succ ih

/-- A bound on the original sequence suffices to read its model. The
result agrees with modeling the runtime read, even for a noninjective
element model. This is a property of Core's get, independent of std. -/
theorem model_get (f : E → M) (xs : PList E) (i : Nat) (h : i < length xs) :
    get (modelList f xs) i (by rw [model_length]; exact h) = f (get xs i h) := by
  induction xs generalizing i with
  | Nil => exact False.elim (not_succ_le_zero' i h)
  | Cons x rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (le_of_succ_le_succ' (Nat.succ j) (length rest) h)

end

end Proverb.CoreSpec.ListLemmas
