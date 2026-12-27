import Proverb.CoreSpec.Prim

/-!
# Native-order integer bytes (`bytes.order`)

Use the same integer operations as the Core interpreter. The width is
a whole number of bytes, including when it is the pointer width.
-/

namespace Proverb.CoreSpec.Prim

/-- Native order and least-significant-first order differ by an
involution. Apply it once on each side of a round trip. -/
def orderBytes (bigEndian : Bool) (bs : List Int) : List Int :=
  if bigEndian then bs.reverse else bs

theorem orderBytes_twice (be : Bool) (bs : List Int) :
    orderBytes be (orderBytes be bs) = bs := by
  cases be <;> simp [orderBytes]

private def digits (n v : Nat) : List Int :=
  (List.range n).map fun i => (v / 256 ^ i % 256 : Nat)

private def sumBytes (bs : List Int) : Int := bs.foldr (fun b acc => b + 256 * acc) 0

private theorem digits_succ (n v : Nat) :
    digits (n + 1) v = (↑(v % 256) : Int) :: digits n (v / 256) := by
  simp only [digits, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
    Nat.pow_zero, Nat.div_one, Nat.pow_succ', Nat.div_div_eq_div_mul]

/-- The recursive writer in foundation::mem takes one low octet at
a time. In big endian order that octet goes after the remaining digits. -/
def writeDigits (be : Bool) (v : Nat) : Nat → List Int
  | 0 => []
  | n + 1 =>
    let rest := writeDigits be (v / 256) n
    let b : Int := v % 256
    if be then rest ++ [b] else b :: rest

private theorem writeDigits_eq (be : Bool) (n v : Nat) :
    writeDigits be v n = orderBytes be (digits n v) := by
  induction n generalizing v with
  | zero => simp [writeDigits, digits, orderBytes]
  | succ n ih =>
    rw [writeDigits, digits_succ, ih]
    cases be <;> simp [orderBytes]

/-- Agreement with the interpreter at any width, including a leading
zero octet, either order, and negative signed inputs. -/
theorem writer_agrees (be : Bool) (n : Nat) (x : Int) :
    writeDigits be (bits (8 * n) x) n = orderBytes be (toLeBytes (8 * n) x) := by
  rw [writeDigits_eq]
  simp only [digits, toLeBytes, Nat.mul_div_cancel_left n (by decide : 0 < 8)]

#guard writeDigits true 0x0102 4 == [0, 0, 1, 2]
#guard writeDigits false 0x0102 4 == [2, 1, 0, 0]
#guard writeDigits true (bits 16 (-2)) 2 == [255, 254]

private theorem sum_digits (n v : Nat) (h : v < 256 ^ n) :
    sumBytes (digits n v) = v := by
  induction n generalizing v with
  | zero =>
    have hv : v = 0 := by simpa using h
    subst v
    rfl
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.div_lt_iff_lt_mul (by decide : 0 < 256)] at h
    rw [digits_succ]
    change (↑(v % 256) : Int) + 256 * sumBytes (digits n (v / 256)) = v
    rw [ih _ h]
    omega

/-- The unsigned value is exactly the positional sum, including for
negative signed values interpreted as their two's-complement bits. -/
theorem sum_of_bytes (n : Nat) (a : Int) :
    (toLeBytes (8 * n) a).foldr (fun b acc => b + 256 * acc) 0 = (bits (8 * n) a : Int) := by
  have size : 256 ^ n = (2 ^ (8 * n) : Nat) := by rw [Nat.pow_mul]
  have pos : (0 : Int) < 2 ^ (8 * n) := Int.pow_pos (by decide)
  have h : bits (8 * n) a < 256 ^ n := by
    rw [size, bits, ← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (2 : Int) ^ (8 * n) ≠ 0)),
      Int.natCast_pow]
    exact Int.emod_lt_of_pos _ pos
  simp only [toLeBytes, Nat.mul_div_cancel_left n (by decide : 0 < 8)]
  exact sum_digits n _ h

theorem native_round_trip (be signed : Bool) (n : Nat) (x : Int) :
    fromLeBytes (8 * n) signed (orderBytes be (orderBytes be (toLeBytes (8 * n) x))) =
      wrap (8 * n) signed x := by
  have pos : (0 : Int) < 2 ^ (8 * n) := Int.pow_pos (by decide)
  rw [orderBytes_twice, fromLeBytes, sum_of_bytes, bits,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (2 : Int) ^ (8 * n) ≠ 0))]
  simp only [wrap, Int.emod_emod]

private theorem digits_sum (bs : List Int) (data : ∀ b ∈ bs, 0 ≤ b ∧ b < 256) :
    ∃ v : Nat, sumBytes bs = v ∧ v < 256 ^ bs.length ∧ digits bs.length v = bs := by
  induction bs with
  | nil => exact ⟨0, rfl, by decide, rfl⟩
  | cons b bs ih =>
    have hb := data b (by simp)
    obtain ⟨n, hs, hn, hd⟩ := ih (fun c hc => data c (by simp [hc]))
    refine ⟨b.toNat + 256 * n, ?_, ?_, ?_⟩
    · change b + 256 * sumBytes bs = _
      omega
    · rw [List.length_cons, Nat.pow_succ]
      omega
    · rw [List.length_cons, digits_succ, show (b.toNat + 256 * n) / 256 = n by omega, hd]
      congr 1
      omega

private theorem wrap_mod (w : Nat) (signed : Bool) (x : Int) :
    wrap w signed x % 2 ^ w = x % 2 ^ w := by
  simp only [wrap]
  split
  · rw [Int.sub_emod]
    simp
  · exact Int.emod_emod _ _

/-- Every data byte is recovered. The sign of the intermediate integer
has no bearing on the result. -/
theorem native_bytes_read (be signed : Bool) (bs : List Int)
    (data : ∀ b ∈ bs, 0 ≤ b ∧ b < 256) :
    let w := 8 * bs.length
    orderBytes be (toLeBytes w (fromLeBytes w signed (orderBytes be bs))) = bs := by
  have len : (orderBytes be bs).length = bs.length := by cases be <;> simp [orderBytes]
  have ok : ∀ b ∈ orderBytes be bs, 0 ≤ b ∧ b < 256 := by
    cases be <;> simpa [orderBytes] using data
  obtain ⟨v, hs, hv, hd⟩ := digits_sum _ ok
  rw [len] at hv hd
  have size : 256 ^ bs.length = (2 ^ (8 * bs.length) : Nat) := by rw [Nat.pow_mul]
  rw [size] at hv
  have bound : (v : Int) < 2 ^ (8 * bs.length) := by
    rw [← Int.ofNat_lt] at hv
    simpa using hv
  let w := 8 * bs.length
  have h : bits w (fromLeBytes w signed (orderBytes be bs)) = v := by
    change (wrap w signed (sumBytes (orderBytes be bs)) % 2 ^ w).toNat = v
    rw [hs, wrap_mod, Int.emod_eq_of_lt (by omega) bound, Int.toNat_natCast]
  unfold w at h
  simp only [toLeBytes, Nat.mul_div_cancel_left bs.length (by decide : 0 < 8), h]
  change orderBytes be (digits bs.length v) = bs
  rw [hd, orderBytes_twice]

example : fromLeBytes 32 false (orderBytes false [1, 0, 0, 0]) = 1 := by decide
example : fromLeBytes 32 false (orderBytes true [1, 0, 0, 0]) = 16777216 := by decide

end Proverb.CoreSpec.Prim
