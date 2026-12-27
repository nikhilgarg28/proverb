import Reference.Check
import Reference.Validity.Conversion

/-! Proof-slot classification for resolved integer casts. This concerns the
frontend's portable question ("could this fail on some supported target?").
The obligation itself always uses just one target. -/
namespace Reference.Validity.Integer
open Reference.Types

/-- Both operands are laid out on the *same* machine. -/
-- spec: ops.by.ops ops.as.value
def MayFail (a b : String) : Prop :=
  ∃ p, (p = 32 ∨ p = 64) ∧ ∃ s w t d x,
    Format p a s w ∧ Format p b t d ∧ InRange s w x ∧ ¬ InRange t d x

-- spec: ops.by.ops ops.as.value
private theorem limits {n : String} (ok : n ∈ intNames) :
    (if n.endsWith "size" then (32, 64) else
      ((n.drop 1).toString.toNat!, (n.drop 1).toString.toNat!)) = (width n 32, width n 64) ∧
    0 < width n 32 ∧ width n 32 ≤ width n 64 ∧
    (width n 32 = width n 64 ∨
      (width n 32 = 32 ∧ width n 64 = 64 ∧ n = if signed n then "isize" else "usize")) := by
  obtain ⟨_, _, h⟩ := (names n 32).mp ok
  cases h <;> simp only [String.toNat!, String.Slice.toNat!, String.Slice.isNat,
    String.Slice.forIn_eq_forIn_toList, String.Slice.foldl_eq_foldl_toList] <;> decide +kernel

-- spec: ops.by.ops ops.as.value
private theorem portable {a b : String} (src : a ∈ intNames) (dst : b ∈ intNames) :
    narrows a b = true ↔ Narrow (signed a) (width a 64) (signed b) (width b 32) := by
  simp only [narrows, (limits src).1, (limits dst).1]
  cases signed a <;> cases signed b <;> simp [Narrow]

-- spec: ops.by.ops ops.as.value
private theorem atTarget {a b : String} (src : a ∈ intNames) (dst : b ∈ intNames)
    (p : Nat) (hp : p = 32 ∨ p = 64) :
    Narrow (signed a) (width a p) (signed b) (width b p) ↔
      ∃ s w t d x, Format p a s w ∧ Format p b t d ∧ InRange s w x ∧ ¬ InRange t d x := by
  have pos : ∀ n ∈ intNames, 0 < width n p := by
    intro n h
    have ⟨_, lo, hi, _⟩ := limits h
    rcases hp with rfl | rfl <;> omega
  rw [narrow_iff _ _ (pos a src) _ _ (pos b dst)]
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨s, w, ha⟩ := (names a p).mp src
    obtain ⟨t, d, hb⟩ := (names b p).mp dst
    rw [(layout ha).1, (layout ha).2, (layout hb).1, (layout hb).2] at h
    exact ⟨_, _, _, _, x, ha, hb, h⟩
  · rintro ⟨_, _, _, _, x, ha, hb, h⟩
    rw [(layout ha).1, (layout ha).2, (layout hb).1, (layout hb).2]
    exact ⟨x, h⟩

/-- The exception is the unfixed classifier on the two word-sized
identity casts. Fixed-width identities are included. -/
-- spec: ops.by.ops ops.as.value
theorem narrows_iff {a b : String} (src : a ∈ intNames) (dst : b ∈ intNames)
    (domain : a = b → width a 32 = width a 64) :
    narrows a b = true ↔ MayFail a b := by
  rw [portable src dst]
  obtain ⟨_, _, ha, fa⟩ := limits src
  obtain ⟨_, _, hb, fb⟩ := limits dst
  constructor
  · intro h
    rcases fa with ea | ⟨la, ua, na⟩
    · refine ⟨32, .inl rfl, (atTarget src dst 32 (.inl rfl)).mp ?_⟩
      rwa [ea]
    rcases fb with eb | ⟨lb, ub, nb⟩
    · refine ⟨64, .inr rfl, (atTarget src dst 64 (.inr rfl)).mp ?_⟩
      rwa [← eb]
    have diff : signed a ≠ signed b := by
      intro eq
      rw [eq] at na
      have := domain (na.trans nb.symm)
      omega
    refine ⟨32, .inl rfl, (atTarget src dst 32 (.inl rfl)).mp ?_⟩
    rw [la, lb]
    revert diff
    cases signed a <;> cases signed b <;> simp [Narrow]
  · rintro ⟨p, hp, witness⟩
    have h := (atTarget src dst p hp).mpr witness
    revert h
    rcases hp with rfl | rfl <;> cases signed a <;> cases signed b <;>
      simp [Narrow] <;> omega

end Reference.Validity.Integer
