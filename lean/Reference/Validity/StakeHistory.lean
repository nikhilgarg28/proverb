import Reference.Validity.StakeGhost
import Reference.Validity.StakeProof

/-! A single resource history for the generic Share example. Start with
the selected occurrence in an arbitrary frame. Split it, borrow the two
outputs, join them again, update and validate the replacement. The
occurrences below are relative to each live pool in turn. -/
namespace Reference.Validity.StakeHistory
open Proverb Proverb.Charter StakePlan StakeCertificate StakeStore
variable {R : Type} [Charter R] {s : State R} {i k : Nat} {v : R}

-- spec: perm.charter.empty perm.invariant perm.rules
theorem empty (s : State R) (h : Safe s) :
    let v : R := Charter.empty
    let next := issue s v
    Permitted s (.create v) ⟨next,.created s.next v⟩ ∧ Safe next ∧
    Permitted next (.validate ⟨s.next,0⟩) ⟨next,.validated v⟩ ∧ valid v := by
  have present : ((issue s Charter.empty).pool s.next)[0]? = some Charter.empty := by
    simp [issue,Ledger.set]
  exact ⟨⟨_,.create,valid_empty⟩,(created h _).mpr valid_empty,
    ⟨_,.validate present,True.intro⟩,valid_empty⟩

-- spec: perm.invariant perm.rules
theorem inspect (h : Safe s) (a : (s.pool k)[i]? = some v) :
    Permitted s (.validate ⟨k,i⟩) ⟨s,.validated v⟩ ∧ valid v :=
  ⟨⟨_,.validate a,True.intro⟩,Charter.validate h.2 (StakeOccurrence.extract a)⟩

-- spec: perm.invariant perm.rules perm.rules.validate-two.borrowed
theorem both (h : Safe s) (a : (s.pool k)[0]? = some x) (b : (s.pool k)[1]? = some y)
    (distinct : x ≠ y) :
    Permitted s (.oneOrTwo ⟨k,0⟩ ⟨k,1⟩) ⟨s,.alternatives x y⟩ ∧ valid (join x y) :=
  ⟨⟨_,.oneOrTwo a b,True.intro⟩,
    ScopeTupleShares.validate h.2 (List.mem_of_getElem? a) (List.mem_of_getElem? b) distinct⟩

-- spec: perm.invariant perm.rules
theorem operations (h : Safe s) (paid : (s.pool k)[i]? = some v)
    (eq : v = join x y) (distinct : x ≠ y)
    (frame : ∀ f, valid (join (join x y) f) → valid (join z f)) :
    let remain := (s.pool k).eraseIdx i
    let split := replace s k (x :: y :: remain)
    let united := replace split k (join x y :: remain)
    let changed := replace united k (z :: remain)
    Permitted s (.split ⟨k,i⟩ x y) ⟨split,.split k x y⟩ ∧
    Permitted split (.oneOrTwo ⟨k,0⟩ ⟨k,1⟩) ⟨split,.alternatives x y⟩ ∧
    valid (join x y) ∧ Permitted split (.validate ⟨k,0⟩) ⟨split,.validated x⟩ ∧
    Permitted split (.join ⟨k,0⟩ ⟨k,1⟩) ⟨united,.joined k x y (join x y)⟩ ∧
    Permitted united (.update ⟨k,0⟩ z) ⟨changed,.updated k z⟩ ∧
    Safe changed ∧ Permitted changed (.validate ⟨k,0⟩) ⟨changed,.validated z⟩ ∧ valid z := by
  intro remain divided united changed
  have p : Permitted s (.split ⟨k,i⟩ x y) ⟨divided,.split k x y⟩ :=
    ⟨_,.split paid,eq⟩
  have inv : Safe divided := (safe h p).1
  have first : (divided.pool k)[0]? = some x := by simp [divided,replace,Ledger.set]
  have second : (divided.pool k)[1]? = some y := by simp [divided,replace,Ledger.set]
  have old := both inv first second distinct
  have merged : Permitted divided (.join ⟨k,0⟩ ⟨k,1⟩) ⟨united,.joined k x y (join x y)⟩ := by
    have tail : StakeOccurrence.rest (divided.pool k) 0 1 = remain := by
      simp [StakeOccurrence.rest,StakeOccurrence.shifted,divided,replace,Ledger.set]
    unfold united; rw [← tail]
    exact ⟨_,.join first second Nat.zero_ne_one,True.intro⟩
  have unitedInv : Safe united := (safe inv merged).1
  have replaced : Permitted united (.update ⟨k,0⟩ z) ⟨changed,.updated k z⟩ := by
    have ready : (united.pool k)[0]? = some (join x y) := by simp [united,replace,Ledger.set]
    have tail : (united.pool k).eraseIdx 0 = remain := by simp [united,replace,Ledger.set]
    unfold changed; rw [← tail]
    exact ⟨_,.update ready,frame⟩
  have finalInv : Safe changed := (safe unitedInv replaced).1
  have last : (changed.pool k)[0]? = some z := by simp [changed,replace,Ledger.set]
  exact ⟨p,old.1,old.2,(inspect inv first).1,merged,replaced,finalInv,inspect finalInv last⟩

end Reference.Validity.StakeHistory
