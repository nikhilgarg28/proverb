/-! Bytes, and 64-bit little-endian reads and writes. -/
namespace Asm

abbrev W64 := BitVec 64
abbrev Mem := W64 → BitVec 8

/-- The eight bytes at `a`, low byte first. -/
def read64 (m : Mem) (a : W64) : W64 :=
  m (a+7) ++ m (a+6) ++ m (a+5) ++ m (a+4) ++ m (a+3) ++ m (a+2) ++ m (a+1) ++ m a

/-- `x` is one of the eight bytes at `a`. -/
def InWord (a x : W64) : Prop := (x - a).toNat < 8

instance (a x : W64) : Decidable (InWord a x) := inferInstanceAs (Decidable (_ < _))

def write64 (m : Mem) (a v : W64) : Mem := fun x =>
  if InWord a x then v.extractLsb' (8 * (x - a).toNat) 8 else m x

/-- The eight bytes at `a` and at `b` do not overlap. -/
def Apart (a b : W64) : Prop := 8 ≤ (a - b).toNat ∧ 8 ≤ (b - a).toNat

/-- Every byte of the word at `a` satisfies `p`. -/
def all8 (p : W64 → Bool) (a : W64) : Bool :=
  p a && p (a+1) && p (a+2) && p (a+3) && p (a+4) && p (a+5) && p (a+6) && p (a+7)

theorem inWord_cases {a x : W64} (h : InWord a x) :
    x = a ∨ x = a+1 ∨ x = a+2 ∨ x = a+3 ∨ x = a+4 ∨ x = a+5 ∨ x = a+6 ∨ x = a+7 := by
  simp only [InWord] at h; bv_omega

theorem all8_inWord {p : W64 → Bool} {a x : W64} (h : all8 p a = true) (hx : InWord a x) :
    p x = true := by
  simp only [all8, Bool.and_eq_true] at h
  rcases inWord_cases hx with h' | h' | h' | h' | h' | h' | h' | h' <;> subst h' <;> simp only [h]

theorem write64_other {m : Mem} {a v x : W64} (h : ¬ InWord a x) : write64 m a v x = m x := by
  simp [write64, h]

theorem write64_byte (m : Mem) (a v : W64) (i : W64) (hi : i.toNat < 8) :
    write64 m a v (a + i) = v.extractLsb' (8 * i.toNat) 8 := by
  have e : a + i - a = i := by bv_omega
  simp [write64, InWord, e, hi]

theorem read64_write64 (m : Mem) (a v : W64) : read64 (write64 m a v) a = v := by
  have e0 : write64 m a v a = v.extractLsb' 0 8 := by
    simpa using write64_byte m a v 0 (by decide)
  simp only [read64, e0, write64_byte m a v _ (by decide : (7 : W64).toNat < 8),
    write64_byte m a v _ (by decide : (6 : W64).toNat < 8),
    write64_byte m a v _ (by decide : (5 : W64).toNat < 8),
    write64_byte m a v _ (by decide : (4 : W64).toNat < 8),
    write64_byte m a v _ (by decide : (3 : W64).toNat < 8),
    write64_byte m a v _ (by decide : (2 : W64).toNat < 8),
    write64_byte m a v _ (by decide : (1 : W64).toNat < 8)]
  have j {s1 l1 s2 l2 : Nat} (h : s1 = s2 + l2) :
      v.extractLsb' s1 l1 ++ v.extractLsb' s2 l2 = v.extractLsb' s2 (l1 + l2) :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' h
  show v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v
  rw [j (s1 := 56) (l1 := 8) (s2 := 48) (l2 := 8) rfl,
    j (s1 := 48) (l1 := 16) (s2 := 40) (l2 := 8) rfl, j (s1 := 40) (l1 := 24) (s2 := 32) (l2 := 8) rfl,
    j (s1 := 32) (l1 := 32) (s2 := 24) (l2 := 8) rfl, j (s1 := 24) (l1 := 40) (s2 := 16) (l2 := 8) rfl,
    j (s1 := 16) (l1 := 48) (s2 := 8) (l2 := 8) rfl, j (s1 := 8) (l1 := 56) (s2 := 0) (l2 := 8) rfl]
  exact BitVec.extractLsb'_eq_self

theorem read64_write64_apart {m : Mem} {a b v : W64} (h : Apart a b) :
    read64 (write64 m a v) b = read64 m b := by
  obtain ⟨h1, h2⟩ := h
  have k : ∀ i : W64, i.toNat < 8 → write64 m a v (b + i) = m (b + i) := by
    intro i hi
    refine write64_other ?_
    simp only [InWord]
    bv_omega
  have k0 : write64 m a v b = m b := by simpa using k 0 (by decide)
  simp only [read64, k0, k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide),
    k 5 (by decide), k 6 (by decide), k 7 (by decide)]

end Asm
