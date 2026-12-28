import Proverb.Identity
import Reference.Validity.StakeEmpty
import Reference.Validity.StakeOccurrence

/-! One store per charter. A numeric key is a private semantic name,
allocated monotonically even if all earlier shares are surrendered.
The counter permits a deterministic fresh representative. A client
sees only the opaque asset at the chosen charter. -/
namespace Reference.Validity.StakeStore
open Proverb Proverb.Charter

variable {R : Type} {i : Nat}

-- spec: perm.asset perm.invariant perm.rules
structure State (R : Type) where
  next : Nat
  pool : Ledger R

-- spec: perm.invariant perm.rules
def initial : State R := ⟨0,fun _ => []⟩

-- spec: perm.asset perm.invariant perm.rules
def Fresh (s : State R) := ∀ k, s.next ≤ k → s.pool k = []

-- spec: perm.invariant perm.rules
def Safe [Charter R] (s : State R) := Fresh s ∧ Inv s.pool

-- spec: perm.asset perm.invariant perm.rules
def issue (s : State R) (v : R) : State R :=
  ⟨s.next + 1,s.pool.set s.next [v]⟩

-- spec: perm.invariant perm.rules
def replace (s : State R) (k : Nat) (xs : List R) : State R :=
  ⟨s.next,s.pool.set k xs⟩

-- spec: perm.invariant perm.rules
def delete (s : State R) (k i : Nat) := replace s k ((s.pool k).eraseIdx i)

-- spec: perm.asset perm.invariant perm.rules
def world (s : State R) : World R := ⟨s.pool,(List.range s.next).reverse⟩

-- spec: perm.asset perm.invariant perm.rules
theorem known (s : State R) (k : Nat) : k ∈ (world s).issued ↔ k < s.next := by
  simp [world]

-- spec: perm.asset perm.invariant perm.rules
theorem accounted (s : State R) : (world s).Accounted ↔ Fresh s := by
  simp only [World.Accounted, known, Nat.not_lt, Fresh]
  rfl

-- spec: perm.asset perm.invariant perm.rules
theorem issue_world (s : State R) (v : R) :
    world (issue s v) = ⟨s.pool.set s.next [v],s.next :: (world s).issued⟩ := by
  simp [issue,world,List.range_succ]

-- spec: perm.asset perm.invariant perm.rules
theorem discard_world (s : State R) (k i : Nat) :
    (world (delete s k i)).issued = (world s).issued := rfl

-- spec: perm.asset perm.invariant perm.rules
theorem issued {s : State R} (h : Fresh s) (present : (s.pool k)[i]? = some v) :
    k < s.next := by
  apply Nat.lt_of_not_le
  intro late
  rw [h _ late] at present
  cases present

-- spec: perm.asset perm.invariant perm.rules
theorem advance {s : State R} (h : Fresh s) (v : R) : Fresh (issue s v) := by
  intro k bound
  change s.next + 1 ≤ k at bound
  simp [issue,Ledger.set,show k ≠ s.next by omega,h k (by omega)]

-- spec: perm.invariant perm.rules
theorem stays {s : State R} (h : Fresh s) (active : k < s.next) (xs : List R) :
    Fresh (replace s k xs) := by
  intro j late
  change s.next ≤ j at late
  simp [replace,Ledger.set,show j ≠ k by omega,h j late]

-- spec: perm.invariant perm.rules
theorem local_change (s : State R) (xs : List R) :
    (replace s k xs).pool k = xs ∧ ∀ j, j ≠ k → (replace s k xs).pool j = s.pool j :=
  ⟨by simp [replace,Ledger.set],fun _ ne => by simp [replace,Ledger.set,ne]⟩

variable [Charter R] {s : State R}

-- spec: perm.charter.empty perm.invariant
theorem start : Safe (initial : State R) := ⟨fun _ _ => rfl,StakeEmpty.base⟩

-- spec: perm.charter.empty perm.invariant perm.rules
theorem created (h : Safe s) (v : R) : Safe (issue s v) ↔ valid v := by
  constructor
  · intro next
    have single := next.2 s.next
    simp [issue,Ledger.set,sum,unit] at single
    exact single
  · intro hv
    exact ⟨advance h.1 v,step_inv h.2 (.create _ _ _ (h.1 _ (Nat.le_refl _)) hv)⟩

-- spec: perm.charter.empty perm.invariant
theorem drop (h : Safe s) (a : (s.pool k)[i]? = some v) : Safe (delete s k i) :=
  ⟨stays h.1 (issued h.1 a) _, discard_inv h.2 (StakeOccurrence.extract a)⟩

-- spec: perm.charter.empty perm.invariant
theorem no_owner (h : Safe s) (none : s.pool k = []) :
    valid (sum (s.pool k)) ∧ sum (s.pool k) = empty ∧
    ¬ ∃ v : R, ∃ i : Nat, (s.pool k)[i]? = some v := by
  exact ⟨h.2 _,by rw [none]; rfl,by simp [none]⟩

-- spec: perm.asset perm.charter.empty perm.invariant perm.rules
theorem last (h : Safe s) (v : R) (ok : valid v) :
    let after := delete (issue s v) s.next 0
    Safe after ∧ after.pool s.next = [] ∧ after.next ≠ s.next := by
  have first : ((issue s v).pool s.next)[0]? = some v := by simp [issue,Ledger.set]
  refine ⟨drop ((created h v).mpr ok) first,?_,Nat.succ_ne_self _⟩
  simp [delete,replace,issue,Ledger.set]

end Reference.Validity.StakeStore
