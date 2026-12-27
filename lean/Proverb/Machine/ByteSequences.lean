import Proverb.Machine.ByteViews

/-!
# The array and slice laws of `bytes.value`

The element reader may ignore padding. An array carries its element count
even at stride zero. A slice needs a positive stride and a bounded count
in order to recover that count from the number of bytes.
-/

namespace Proverb.Machine
namespace ByteSequences

variable {A : Type}

/-- Concatenation of the element representations in address order. -/
def bytes (encode : A → List AByte) (xs : List A) := xs.flatMap encode

def part (bs : List AByte) (start count : Nat) := (bs.drop start).take count

theorem bytes_len (encode : A → List AByte) (stride : Nat)
    (len : ∀ x, (encode x).length = stride) (xs : List A) :
    (bytes encode xs).length = xs.length * stride := by
  induction xs with
  | nil => simp [bytes]
  | cons x xs ih =>
    simp only [bytes, List.flatMap_cons, List.length_append, len, List.length_cons,
      Nat.succ_mul] at *
    omega

/-- The same calculation for a slice and a representable array. This also
covers an element of size zero, whose part is the empty list. -/
theorem element_part (encode : A → List AByte) (stride : Nat)
    (len : ∀ x, (encode x).length = stride) (xs : List A) (i : Nat) (hi : i < xs.length) :
    part (bytes encode xs) (i * stride) stride = encode xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [part, bytes, List.flatMap_cons, Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
      rw [← len x, List.take_left]
    | succ i =>
      have h : i < xs.length := by simpa using hi
      simp only [part, bytes, List.flatMap_cons, Nat.succ_mul, List.getElem_cons_succ]
      rw [Nat.add_comm, ← List.drop_drop, show List.drop stride (encode x ++ xs.flatMap encode) =
          xs.flatMap encode by rw [← len x, List.drop_left]]
      exact ih i h

/-- The interpretation of `fits<[U]>`. -/
def sliceFits (stride limit n : Nat) : Prop :=
  0 < stride ∧ n % stride = 0 ∧ n / stride ≤ limit

theorem slice_value_fits (stride limit n : Nat) (h : n ≤ limit) :
    sliceFits stride limit (n * stride) ↔ 0 < stride := by
  refine ⟨fun hx => hx.1, fun pos => ⟨pos, Nat.mul_mod_left _ _, ?_⟩⟩
  rwa [Nat.mul_div_cancel _ pos]

/-- A valid array has exactly the given number of readable elements.
The recursion decreases the count even when the element has no bytes. -/
def valid (read : List AByte → Option A) (stride : Nat) : Nat → List AByte → Prop
  | 0, bs => bs = []
  | n + 1, bs => stride ≤ bs.length ∧ (read (bs.take stride)).isSome = true ∧
      valid read stride n (bs.drop stride)

def decode (read : List AByte → Option A) (stride : Nat) : Nat → List AByte → Option (List A)
  | 0, bs => if bs.isEmpty then some [] else none
  | n + 1, bs =>
    if stride ≤ bs.length then do
      let head ← read (bs.take stride)
      let tail ← decode read stride n (bs.drop stride)
      return head :: tail
    else none

theorem valid_iff_reads (read : List AByte → Option A) (stride n : Nat) (bs : List AByte) :
    valid read stride n bs ↔ ∃ xs, decode read stride n bs = some xs := by
  induction n generalizing bs with
  | zero => cases bs <;> simp [decode, valid]
  | succ n ih =>
    rw [valid, ih]
    by_cases h : stride ≤ bs.length
    · cases hx : read (bs.take stride) <;> cases ht : decode read stride n (bs.drop stride) <;>
        simp [decode, h, hx, ht]
    · simp [decode, h]

theorem valid_length (read : List AByte → Option A) (stride n : Nat) (bs : List AByte)
    (v : valid read stride n bs) : bs.length = n * stride := by
  induction n generalizing bs with
  | zero => simp [show bs = [] from v]
  | succ n ih =>
    obtain ⟨h, _, tail⟩ := v
    have eq := ih _ tail
    rw [List.length_drop] at eq
    rw [Nat.succ_mul]
    omega

/-- An unreadable field of size zero cannot be dropped while checking a
nonempty array, even when all the bytes are already consumed. -/
theorem empty_guard (read : List AByte → Option A) (h : read [] = none) (n : Nat) :
    ¬valid read 0 (n + 1) [] := by simp [valid, h]

theorem reads_bytes (encode : A → List AByte) (read : List AByte → Option A)
    (stride : Nat) (len : ∀ x, (encode x).length = stride)
    (inverse : ∀ x, read (encode x) = some x) (xs : List A) :
    decode read stride xs.length (bytes encode xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : stride ≤ (encode x ++ bytes encode xs).length := by simp [len]
    have take : (encode x ++ bytes encode xs).take stride = encode x := by rw [← len x, List.take_left]
    have drop : (encode x ++ bytes encode xs).drop stride = bytes encode xs := by rw [← len x, List.drop_left]
    change decode read stride (xs.length + 1) (encode x ++ bytes encode xs) = some (x :: xs)
    rw [decode, ite_eq_left h, take, drop, inverse, ih]
    rfl

/-- For elements with no ignored bytes, reading cannot change the input.
For padded elements this implication need not hold. -/
theorem bytes_read (encode : A → List AByte) (read : List AByte → Option A)
    (stride : Nat) (inverse : ∀ bs x, read bs = some x → encode x = bs)
    (n : Nat) (bs : List AByte) (xs : List A) (r : decode read stride n bs = some xs) :
    bytes encode xs = bs := by
  induction n generalizing bs xs with
  | zero =>
    cases bs <;> simp [decode] at r
    subst xs
    rfl
  | succ n ih =>
    by_cases h : stride ≤ bs.length
    · cases hx : read (bs.take stride) <;> cases ht : decode read stride n (bs.drop stride) <;>
        simp [decode, h, hx, ht] at r
      subst xs
      simp only [bytes, List.flatMap_cons]
      rw [inverse _ _ hx, show List.flatMap encode _ = _ from ih _ _ ht, List.take_append_drop]
    · simp [decode, h] at r

/-- Only data bytes are promised by `FromBytes`. Padding, provenance
and uninitialized memory cannot be assumed to be data. -/
theorem valid_any (read : List AByte → Option A) (stride : Nat)
    (total : ∀ bs, bs.length = stride → (∀ c ∈ bs, c.isData) → ∃ x, read bs = some x)
    (n : Nat) (bs : List AByte) (h : bs.length = n * stride)
    (data : ∀ c ∈ bs, c.isData) : valid read stride n bs := by
  induction n generalizing bs with
  | zero => simpa [valid] using h
  | succ n ih =>
    rw [Nat.succ_mul] at h
    have left : ∀ c ∈ bs.take stride, c.isData := by
      intro c hc
      apply data c
      rw [← List.take_append_drop stride bs]
      exact List.mem_append.mpr (.inl hc)
    have right : ∀ c ∈ bs.drop stride, c.isData := by
      intro c hc
      apply data c
      rw [← List.take_append_drop stride bs]
      exact List.mem_append.mpr (.inr hc)
    obtain ⟨x, hx⟩ := total _ (by rw [List.length_take]; omega) left
    exact ⟨by omega, by rw [hx]; rfl, ih _ (by rw [List.length_drop]; omega) right⟩

end ByteSequences
end Proverb.Machine
