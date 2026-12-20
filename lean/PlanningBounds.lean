import Init

namespace Proverb.Planning
theorem crossWidth (x n capacity wx wc : Nat)
    (inside : x < n) (fits : n ≤ capacity)
    (xExact : x < 2^wx) (cExact : capacity < 2^wc) :
    (x % 2^wx) % (capacity % 2^wc) = x ∧
    (x % 2^wx) / (capacity % 2^wc) = 0 := by
  rw [Nat.mod_eq_of_lt xExact, Nat.mod_eq_of_lt cExact]
  have h := Nat.lt_of_lt_of_le inside fits
  exact ⟨Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h⟩

theorem highBits (x k : Nat) (h : x < 2^k) : x >>> k = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

theorem lowBits (x k : Nat) (h : x < 2^k) : x &&& (2^k - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
end Proverb.Planning
