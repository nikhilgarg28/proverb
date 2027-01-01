import Proverb.Coerce

/-!
Erasing a checked structural loan. The parts per element determine the
only possible metadata. This calculation consumes a proof of same parts.
It cannot establish that proof, even if both counts are identical.
-/
namespace Proverb.CoreSpec.Kernel.Protection

/-- One join or cut at the descriptor. Identity is multiplication by one. -/
def countChange (s d : Nat) : Option (Bool × Nat) :=
  if d ∣ s then some (true, s / d)
  else if s ∣ d then some (false, d / s)
  else none

theorem ratio_exact {s d : Nat} {join : Bool} {k : Nat}
    (h : countChange s d = some (join,k)) :
    if join then s = k * d else d = k * s := by
  unfold countChange at h
  split at h
  · next div =>
      cases h
      exact (Nat.div_mul_cancel div).symm
  · split at h
    · next div =>
        cases h
        exact (Nat.div_mul_cancel div).symm
    · contradiction

/-- No assumptions on byte sizes. The empty-array marker, a unit and
a zero-sized protected type each contribute a positive part count.
The target length is representable, and division has zero remainder. -/
theorem loan_count {K : Proverb.Coerce.Basis} {A B : Proverb.Coerce.Ty K}
    {max : Nat} {x : (Proverb.Coerce.slice max A).Val} {y : (Proverb.Coerce.slice max B).Val}
    (parts : Proverb.Coerce.Same (Proverb.Coerce.slice max A) (Proverb.Coerce.slice max B) x y)
    {join : Bool} {k : Nat} (ratio : countChange A.count B.count = some (join,k)) :
    0 < k ∧ y.1.length ≤ max ∧
    (if join then y.1.length = x.1.length * k
     else x.1.length % k = 0 ∧ y.1.length = x.1.length / k) := by
  have eq := congrArg List.length parts
  change (Proverb.Coerce.flat A.toShape x.1).length =
         (Proverb.Coerce.flat B.toShape y.1).length at eq
  rw [Proverb.Coerce.flat_length, Proverb.Coerce.flat_length] at eq
  have exactRatio := ratio_exact ratio
  cases join
  · change B.count = k * A.count at exactRatio
    have pos : 0 < k := Nat.pos_of_mul_pos_right (exactRatio ▸ B.pos : 0 < k * A.count)
    rw [exactRatio, ← Nat.mul_assoc] at eq
    have count := Nat.eq_of_mul_eq_mul_right A.pos eq
    refine ⟨pos, y.2, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    rw [count, Nat.mul_mod_left, Nat.mul_div_cancel _ pos]
    exact ⟨rfl,rfl⟩
  · change A.count = k * B.count at exactRatio
    have pos : 0 < k := Nat.pos_of_mul_pos_right (exactRatio ▸ A.pos : 0 < k * B.count)
    rw [exactRatio, ← Nat.mul_assoc] at eq
    exact ⟨pos,y.2,(Nat.eq_of_mul_eq_mul_right B.pos eq).symm⟩

end Proverb.CoreSpec.Kernel.Protection
