import Reference.Validity.GrantBundle
import Reference.Validity.SealValue

/-! One concrete library interpretation for a sealed lifetime view. Live is exclusive. Ended agrees with itself. This witnesses how a library can track a hidden share while its public representation exposes no stake. -/
namespace Reference.Validity.GrantLife
open Proverb GrantShare

-- spec: perm.define
inductive Phase where
  | empty | live | ended | conflict
  deriving DecidableEq

-- spec: perm.define
def combine : Phase → Phase → Phase
  | .empty,b => b
  | a,.empty => a
  | .ended,.ended => .ended
  | _,_ => .conflict

-- spec: perm.define
abbrev valid (x : Phase) := x ≠ .conflict

-- spec: perm.define perm.charter
abbrev law : Charter Phase where
  join := combine
  valid := valid
  empty := .empty
  comm a b := by cases a <;> cases b <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  unit a := by cases a <;> rfl
  valid_part a b := by cases a <;> cases b <;> decide
  valid_empty := by decide

attribute [local instance] law

-- spec: perm.define perm.charter
theorem live_frame (f : Phase) : valid (combine .live f) ↔ f = .empty := by
  cases f <;> decide

-- spec: perm.define perm.charter
theorem end_frame (f : Phase) : valid (combine .live f) → valid (combine .ended f) := by
  intro h
  rw [(live_frame f).mp h]; decide

-- spec: perm.define perm.charter
theorem cannot_revive :
    ¬ (∀ f, valid (combine .ended f) → valid (combine .live f)) :=
  fun h => Phase.noConfusion ((live_frame .ended).mp (h .ended (by decide)))

variable (s : StakeStore.State Phase) {i j k : Nat} {v : Phase}

-- spec: perm.define perm.deed perm.rules
theorem no_reverse (present : (s.pool k)[i]? = some .ended) :
    ¬ ∃ out, StakeCertificate.Permitted s (.update ⟨k,i⟩ .live) out := by
  rintro ⟨_,_,rule,h⟩
  cases rule with
  | update actual =>
    cases Option.some.inj (actual.symm.trans present)
    exact cannot_revive h

-- spec: perm.define perm.deed perm.invariant
theorem exclusive (safe : StakeStore.Safe s)
    (a : (s.pool k)[i]? = some .live) (b : (s.pool k)[j]? = some v) (ne : i ≠ j) :
    v = .empty := by
  have pair := StakeOccurrence.pair a b ne
  exact (live_frame _).mp (Charter.validate_two (l := k) safe.2 pair)

-- spec: perm.define perm.deed perm.rules perm.invariant
theorem lifetime (safe : StakeStore.Safe s) :
    let fresh := s.next
    let first := StakeStore.issue s .live
    let final := StakeStore.replace first fresh [.ended]
    StakeCertificate.Permitted s (.create .live) ⟨first,.created fresh .live⟩ ∧
    StakeStore.Safe first ∧
    StakeCertificate.Permitted first (.update ⟨fresh,0⟩ .ended) ⟨final,.updated fresh .ended⟩ ∧
    StakeStore.Safe final ∧
    ¬ ∃ out, StakeCertificate.Permitted final (.update ⟨fresh,0⟩ .live) out := by
  intro fresh first final
  have ok : Charter.valid Phase.live := by change valid .live; decide
  have present : (first.pool fresh)[0]? = some .live := by
    simp [first,fresh,StakeStore.issue,Charter.Ledger.set]
  have firstSafe := (StakeStore.created safe .live).mpr ok
  have use : StakeCertificate.Permitted first (.update ⟨fresh,0⟩ .ended)
      ⟨final,.updated fresh .ended⟩ := by
    have rest : (first.pool fresh).eraseIdx 0 = [] := by
      simp [first,fresh,StakeStore.issue,Charter.Ledger.set]
    unfold final
    rw [show [Phase.ended] = Phase.ended :: (first.pool fresh).eraseIdx 0 by rw [rest]]
    exact ⟨_,.update present,end_frame⟩
  have ended : (final.pool fresh)[0]? = some .ended := by
    simp [final,StakeStore.replace,Charter.Ledger.set]
  exact ⟨⟨_,.create,ok⟩,firstSafe,use,(StakeCertificate.safe firstSafe use).1,
    no_reverse final ended⟩

end Reference.Validity.GrantLife
