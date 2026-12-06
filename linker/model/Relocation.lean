import Std

namespace ProverbLink

-- The kernel subtracts two base-65536 numbers with a biased carry. The
-- signed extension contributes one final digit beyond the four stored digits.
def value : List Int → Int → Int
  | [], extension => extension
  | digit :: rest, extension => digit + 65536 * value rest extension

def accepts : List Int → Int → Int → Prop
  | [], carry, extension => carry - 2 + extension = 0
  | digit :: rest, carry, extension =>
    let word := digit + 131070 + carry
    word % 65536 = 0 ∧ accepts rest (word / 65536) extension

theorem accepts_iff {digits : List Int} {carry extension : Int} :
    accepts digits carry extension ↔ carry - 2 + value digits extension = 0 := by
  induction digits generalizing carry with
  | nil => rfl
  | cons digit rest next =>
    simp only [accepts, next, value]
    omega

-- Masked input digits and carries in [0, 4) make every intermediate fit u32.
theorem limb_bounds {s a p f carry : Int}
    (hs : 0 ≤ s ∧ s < 65536) (ha : 0 ≤ a ∧ a < 65536)
    (hp : 0 ≤ p ∧ p < 65536) (hf : 0 ≤ f ∧ f < 65536)
    (hc : 0 ≤ carry ∧ carry < 4) :
    0 ≤ s + a + 131070 + carry - p - f ∧
    s + a + 131070 + carry - p - f < 262144 := by omega

def subtract (s a p f : Int) : Int := s + a - p - f

def pc32Digits (sh sl ah al ph pl field : Int) : List Int :=
  let ext := if 2147483648 ≤ field then 65535 else 0
  [subtract (sl % 65536) (al % 65536) (pl % 65536) (field % 65536),
   subtract (sl / 65536) (al / 65536) (pl / 65536) (field / 65536),
   subtract (sh % 65536) (ah % 65536) (ph % 65536) ext,
   subtract (sh / 65536) (ah / 65536) (ph / 65536) ext]

def negative32 (word : Int) : Int := if 2147483648 ≤ word then 1 else 0

theorem signed32_bounds {word : Int} (bound : 0 ≤ word ∧ word < 4294967296) :
    -2147483648 ≤ word - negative32 word * 4294967296 ∧
    word - negative32 word * 4294967296 < 2147483648 := by
  unfold negative32
  split <;> omega

theorem pc32_iff (sh sl ah al ph pl field : Int) :
    accepts (pc32Digits sh sl ah al ph pl field) 2 (negative32 field - negative32 ah) ↔
      (sh * 4294967296 + sl) + (ah * 4294967296 + al - negative32 ah * 18446744073709551616)
        - (ph * 4294967296 + pl) = field - negative32 field * 4294967296 := by
  rw [accepts_iff]
  simp only [pc32Digits, value, subtract, negative32]
  split <;> split <;> omega

end ProverbLink
