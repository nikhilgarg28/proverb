import Proverb.Machine.Charter

namespace Proverb.Machine
open Charter

/-- A slot contributes exactly the stake of its payload. As in Heap,
    none represents Uninit. The array itself owns no allocation. -/
def slotStake {α R : Type} [Charter R] (stake : α → R) : Option α → R
  | none => empty
  | some x => stake x

/-- Ending the owned array leaves the surrounding stake unchanged,
    even when an initialized payload would hold a linear resource. -/
theorem forget_empty {α R : Type} [Charter R] (stake : α → R) (rest : R)
    (a : List (Option α)) (h : ∀ i, ∀ b : i < a.length, a[i] = none) :
    join rest (big a (slotStake stake)) = rest := by
  have eq := big_congr a (slotStake stake) (fun _ => (empty : R)) (by
    intro x hx
    obtain ⟨i, b, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [h i b]
    rfl)
  rw [eq, big_empty, unit]

end Proverb.Machine
