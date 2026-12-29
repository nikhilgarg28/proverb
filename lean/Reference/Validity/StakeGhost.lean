import Reference.Validity.StakeCertificate
import Reference.Validity.ScopeTupleExclusive
import Proverb.Machine.Bytes

/-! The trusted defining module is assumed to use only the six share
actions and affine weakening. Erasing an interleaving of those actions
preserves each runtime step. A one-byte model illustrates why the state
of a byte and the ownership of the right to use it are separate. -/
namespace Reference.Validity.StakeGhost
open Proverb Proverb.Charter Proverb.Machine StakeStore StakeEvent

variable {R X A : Type} [Charter R]

-- spec: perm.invariant core.ghost
inductive Run (runtime : X → A → X → Prop) :
    (X × State R) → List (Sum A (Event R)) → (X × State R) → Prop where
  | stop : Run runtime p [] p
  | host : runtime x act y → Run runtime (y,s) rest out →
      Run runtime (x,s) (.inl act :: rest) out
  | ledger : StakeEvent.Step s ev r → Run runtime (x,r.store) rest out →
      Run runtime (x,s) (.inr ev :: rest) out

-- spec: core.ghost
inductive Visible (runtime : X → A → X → Prop) : X → List A → X → Prop where
  | stop : Visible runtime x [] x
  | more : runtime x act y → Visible runtime y rest out → Visible runtime x (act :: rest) out

-- spec: core.ghost
def erase (xs : List (Sum A (Event R))) := xs.filterMap Sum.getLeft?

-- spec: perm.invariant core.ghost
theorem erasure {runtime : X → A → X → Prop} {p q : X × State R}
    (run : Run runtime p xs q) (h : Safe p.2) :
    Visible runtime p.1 (erase xs) q.1 ∧ Safe q.2 := by
  induction run with
  | stop => exact ⟨.stop,h⟩
  | host cpu _ ih =>
    obtain ⟨body,last⟩ := ih h
    exact ⟨.more cpu body,last⟩
  | ledger event _ ih => exact ih (preserves h event).1

-- spec: core.ghost
theorem no_ledger {runtime : X → A → X → Prop} (s : State R)
    (run : Visible runtime x acts y) :
    Run runtime (x,s) (acts.map Sum.inl) (y,s) := by
  induction run with
  | stop => exact .stop
  | more cpu _ ih => exact .host cpu ih

-- spec: core.ghost
def balance (s : State R) (k : Nat) := sum (s.pool k)

-- spec: perm.invariant core.ghost
theorem aggregate (s : State R) (h : Safe s) (perm : (s.pool k).Perm xs) :
    valid (balance s k) ∧ balance s k = sum xs :=
  ⟨h.2 k,sum_perm perm⟩

-- spec: perm.charter.empty perm.invariant core.ghost
theorem no_write (runtime : Raw.Mem) (s : State R) (ev : Event R)
    (step : StakeEvent.Step s ev r) :
    Run (fun _ (_ : Unit) _ => False) (runtime,s) [.inr ev] (runtime,r.store) :=
  .ledger step .stop

-- spec: perm.charter.empty
def byte : Raw.Block := ⟨1,1,true,fun _ => .uninit⟩

-- spec: perm.charter.empty perm.invariant
theorem uninitialized :
    letI := ScopeTupleExclusive.quota 1
    let initialState : State Nat := initial
    let owns := issue initialState 1
    let gone := delete owns 0 0
    byte.read 0 1 = [.uninit] ∧ Safe owns ∧ Safe gone ∧
    balance owns 0 = 1 ∧ balance gone 0 = empty ∧
    (owns.pool 0)[0]? = some 1 ∧ (∀ i : Nat, (gone.pool 0)[i]? = none) := by
  letI := ScopeTupleExclusive.quota 1
  have h := (created (start (R := Nat)) 1).mpr (Nat.le_refl 1)
  exact ⟨rfl,h,StakeStore.drop h (i := 0) (k := 0) (v := 1) rfl,
    rfl,rfl,rfl,fun i => by cases i <;> rfl⟩

-- spec: perm.charter.empty perm.invariant perm.rules
theorem preparation :
    letI := ScopeTupleExclusive.quota 1
    let s : State Nat := initial
    let v := join (1 : Nat) 1
    v = 2 ∧ Safe s ∧ ¬ ∃ out, StakeCertificate.Permitted s (.create v) out := by
  letI := ScopeTupleExclusive.quota 1
  refine ⟨rfl,start,?_⟩
  rw [StakeCertificate.create]
  exact Nat.not_succ_le_self 1

end Reference.Validity.StakeGhost
