import Reference.Validity.ViewRange

/-! Only compare width policies on equally typed unsigned endpoints.
The English bounds obligation itself is independent of that choice.
See issues/core-index-widths.md on the design branch. -/
namespace Reference.Validity.PartWidth
open ViewSnapshot ViewRange

-- spec: core.check.element core.check.len
def OperandFits (bits : Nat) (r : Span) := r.lo < 2^bits ∧ r.hi < 2^bits

-- spec: core.check.element core.check.len
theorem endpoints {s : Snap w A} {r : Span} (ok : Bounded s r) :
    OperandFits w r := by
  have hi := Nat.lt_of_le_of_lt ok.2 s.fits
  exact ⟨Nat.lt_of_le_of_lt ok.1 hi,hi⟩

-- spec: core.check.element core.check.len
theorem single {s : Snap w A} {i : Nat} (ok : i < s.items.length) : i < 2^w :=
  Nat.lt_trans ok s.fits

-- spec: core.check.element
def ByValue (s : Snap w A) (r : Span) (bits : Nat) :=
  OperandFits bits r ∧ Bounded s r

-- spec: core.check.element
def ByType (s : Snap w A) (r : Span) (bits : Nat) :=
  bits ≤ w ∧ ByValue s r bits

-- spec: core.check.element core.check.len
theorem distinct :
    let s : Snap 32 Nat := ⟨[1,2,3],by decide⟩
    let r : Span := ⟨0,3⟩
    ByValue s r 64 ∧ ¬ ByType s r 64 ∧ OperandFits 32 r ∧
    ViewRange.range s r = .ok s := by
  intro s r
  have h : Bounded s r := ⟨by decide,by decide⟩
  exact ⟨⟨⟨by decide,by decide⟩,h⟩, fun e => (by decide : ¬ (64 ≤ 32)) e.1,
    endpoints h,ViewRange.whole s⟩

end Reference.Validity.PartWidth
