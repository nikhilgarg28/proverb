import AsmPlaces.Mem
/-! Numbers stored as 64-bit limbs, low limb first. -/
namespace Asm

/-- The address of limb `i`. -/
def limb (a : W64) (i : Nat) : W64 := a + BitVec.ofNat 64 (8 * i)

/-- The number held in the first `i` limbs at `a`. -/
def val (m : Mem) (a : W64) : Nat → Nat
  | 0 => 0
  | i + 1 => val m a i + (read64 m (limb a i)).toNat * 2 ^ (64 * i)

theorem val_congr {m m' : Mem} {a b : W64} {i : Nat}
    (h : ∀ j < i, read64 m' (limb b j) = read64 m (limb a j)) : val m' b i = val m a i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [val, ih (fun j hj => h j (by omega)), h i (by omega)]

/-- Limbs of one array do not overlap each other. -/
theorem limb_apart {a : W64} {n i j : Nat} (hn : 8 * n ≤ 2^64) (hi : i < n) (hj : j < n)
    (h : i ≠ j) : Apart (limb a i) (limb a j) := by
  simp only [Apart, limb]
  constructor <;> bv_omega

/-- Storing limb `i` leaves the number in the limbs below it alone. -/
theorem val_write {m : Mem} {a v : W64} {n i : Nat} (hn : 8 * n ≤ 2^64) (hi : i < n) :
    val (write64 m (limb a i) v) a (i+1) = val m a i + v.toNat * 2 ^ (64 * i) := by
  simp only [val, read64_write64]
  rw [val_congr (fun j hj => read64_write64_apart (limb_apart hn hi (by omega) (by omega)))]

end Asm
