import Reference.Validity.StakeHistory
import Reference.Validity.EntryStore

/-! Counterexamples for the boundaries of the trusted operations. A
command reads positions selected from live bindings. Moving the old
binding into Update removes it before a result can occupy its old slot. -/
namespace Reference.Validity.StakeBoundary
open Proverb Proverb.Charter StakeStore StakePlan StakeCertificate

variable {R : Type} [Charter R] {i : Nat}

-- spec: perm.asset perm.rules
theorem carrier (env : StakeAsset.Classes) (h : StakeAsset.Eligible env c) (v : R)
    (s : State R) (witness : valid v) :
    (StakeAsset.stage env).check (.type c) = .ok (.logical c) ∧
    Permitted s (.create v) ⟨issue s v,.created s.next v⟩ :=
  ⟨(StakeAsset.formed ..).mpr h,_,.create,witness⟩

-- spec: perm.rules
theorem unrelated (s : State R) (h : k ≠ j) (i n : Nat) :
    (StakeCheck.planStage s).check (.join ⟨k,i⟩ ⟨j,n⟩) = .error () ∧
    (StakeCheck.planStage s).check (.oneOrTwo ⟨k,i⟩ ⟨j,n⟩) = .error () := by
  constructor <;> rw [Stage.errors] <;> rintro ⟨_,r⟩ <;> cases r <;> exact h rfl

-- spec: perm.rules
theorem spent (s : State R) (a : (s.pool k)[i]? = some v)
    (frame : ∀ f, valid (join v f) → valid (join z f))
    (old fresh : EntryValue.Token) :
    (∃ out, Permitted s (.update ⟨k,i⟩ z) out) ∧
    EntryStore.run (some ([],old)) [.give,.borrow] = .error () ∧
    EntryStore.run (some ([],fresh)) [.borrow] = .ok (some ([],fresh)) :=
  ⟨⟨_,_,.update a,frame⟩,rfl,rfl⟩

-- spec: perm.rules
theorem absent (s : State R) (h : (s.pool k)[i]? = none) :
    (StakeCheck.planStage s).check (.validate ⟨k,i⟩) = .error () := by
  rw [Stage.errors]; rintro ⟨_,r⟩
  cases r with
  | validate found => rw [h] at found; cases found

open ScopeTupleExclusive (quota)

-- spec: perm.invariant perm.rules
theorem wrong_split :
    letI := quota 1
    let s := issue initial (1 : Nat)
    Safe s ∧ (∃ out, Permitted s (.split ⟨0,0⟩ 0 1) out) ∧
      ¬ ∃ out, Permitted s (.split ⟨0,0⟩ 1 1) out := by
  letI := quota 1
  have stored : ((issue initial (1 : Nat)).pool 0)[0]? = some 1 := rfl
  refine ⟨(created start 1).mpr (Nat.le_refl 1),⟨_,_,.split stored,rfl⟩,?_⟩
  rintro ⟨_,_,rule,proof⟩
  cases rule with
  | split present =>
    cases Option.some.inj (present.symm.trans stored)
    exact Nat.ne_of_lt (Nat.lt_succ_self 1) proof

-- spec: perm.invariant perm.rules
theorem all_frames :
    letI := quota 1
    let s := issue initial (0 : Nat)
    Safe s ∧ valid (1 : Nat) ∧
      ¬ ∃ out, Permitted s (.update ⟨0,0⟩ 1) out := by
  letI := quota 1
  have stored : ((issue initial (0 : Nat)).pool 0)[0]? = some 0 := rfl
  refine ⟨(created start 0).mpr (Nat.zero_le _),Nat.le_refl 1,?_⟩
  rintro ⟨_,_,rule,proof⟩
  cases rule with
  | update present =>
    cases Option.some.inj (present.symm.trans stored)
    exact Nat.not_succ_le_self 1 (proof 1 (Nat.le_refl 1))

-- spec: perm.charter.empty perm.invariant perm.rules
theorem missing_proof :
    letI := quota 1
    let ev : StakeCheck.Evidence Nat := fun _ => none
    (StakeCheck.stage initial ev).check (.create 0) = .error () ∧
    (∃ out, Permitted initial (.create (0 : Nat)) out) := by
  letI := quota 1
  refine ⟨?_,(create ..).mpr (Nat.zero_le _)⟩
  rw [Stage.errors]; rintro ⟨_,_,rule,paid⟩
  cases rule
  cases paid with
  | proof eq => cases eq

end Reference.Validity.StakeBoundary
