import Reference.Validity.RootGrant
import Reference.Validity.StakeCertificate

/-! Root duplication and charter operations in the same world. The caller supplies disjoint, already resolved operands. Each plan updates its own part of the state. Compare both orders, retaining the exact returned values as well as both updated stores. -/
namespace Reference.Validity.RootFrame
open Proverb StakePlan StakeCheck
variable {R : Type} [Charter R]

-- spec: perm.root perm.root.duplicate perm.rules
structure Context (R : Type) where
  shares : StakeStore.State R
  tokens : RootDuplicate.Store

-- spec: perm.root perm.root.duplicate perm.rules
structure Pair (R : Type) where
  call : Call R
  i : Nat
  method : RootDuplicate.Use

-- spec: perm.root perm.root.duplicate perm.rules
structure Output (R : Type) where
  share : Outcome R
  root : RootDuplicate.Result

-- spec: perm.root perm.root.duplicate perm.rules
inductive Fault where
  | root | share

variable (s : Context R) (ev : Evidence R)

-- spec: perm.root perm.root.duplicate perm.rules
def receiver (q : Pair R) : RootDuplicate.Request := ⟨s.tokens,q.i,q.method⟩

-- spec: perm.root perm.root.duplicate perm.rules
def Valid (q : Pair R) (o : Output R) :=
  Legal s.shares ev q.call o.share ∧ RootDuplicate.Valid (receiver s q) o.root

-- spec: perm.root perm.root.duplicate perm.rules
def sharesFirst (q : Pair R) : Except Fault (Output R) := do
  let a ← (run s.shares ev q.call).mapError (fun _ => .share)
  let b ← (RootDuplicate.check (receiver s q)).mapError (fun _ => .root)
  .ok ⟨a,b⟩

-- spec: perm.root perm.root.duplicate perm.rules
def rootsFirst (q : Pair R) : Except Fault (Output R) := do
  let b ← (RootDuplicate.check (receiver s q)).mapError (fun _ => .root)
  let a ← (run s.shares ev q.call).mapError (fun _ => .share)
  .ok ⟨a,b⟩

-- spec: perm.root perm.root.duplicate perm.rules
theorem first (q : Pair R) (o : Output R) :
    sharesFirst s ev q = .ok o ↔ Valid s ev q o := by
  cases o
  unfold Valid
  rw [← ran,← RootDuplicate.checked]
  unfold sharesFirst
  cases run s.shares ev q.call <;> cases RootDuplicate.check (receiver s q) <;>
    simp [Except.mapError,Except.bind,bind]

-- spec: perm.root perm.root.duplicate perm.rules
theorem second (q : Pair R) (o : Output R) :
    rootsFirst s ev q = .ok o ↔ Valid s ev q o := by
  cases o
  unfold Valid
  rw [← ran,← RootDuplicate.checked]
  unfold rootsFirst
  cases run s.shares ev q.call <;> cases RootDuplicate.check (receiver s q) <;>
    simp [Except.mapError,Except.bind,bind]

-- spec: perm.root perm.root.duplicate perm.rules
def left := Stage.ofDecision (sharesFirst s ev) (Valid s ev) (first s ev)

-- spec: perm.root perm.root.duplicate perm.rules
def right := Stage.ofDecision (rootsFirst s ev) (Valid s ev) (second s ev)

-- spec: perm.root perm.root.duplicate perm.rules
theorem order (q : Pair R) : (left s ev).check q = (right s ev).check q := by
  cases h : (left s ev).check q with
  | ok o => exact (((right s ev).accepts ..).mpr (((left s ev).accepts ..).mp h)).symm
  | error e => exact (((right s ev).errors ..).mpr (((left s ev).errors ..).mp h)).symm

-- spec: perm.root perm.root.duplicate perm.rules
theorem overlap (q : Pair R) (badShare : ¬ ∃ o, Legal s.shares ev q.call o)
    (badRoot : ¬ ∃ o, RootDuplicate.Valid (receiver s q) o) :
    sharesFirst s ev q = .error .share ∧ rootsFirst s ev q = .error .root := by
  unfold sharesFirst rootsFirst
  cases h : run s.shares ev q.call with
  | ok o => exact False.elim (badShare ⟨o,(ran ..).mp h⟩)
  | error =>
    cases e : RootDuplicate.check (receiver s q) with
    | ok o => exact False.elim (badRoot ⟨o,(RootDuplicate.checked ..).mp e⟩)
    | error => exact ⟨rfl,rfl⟩

-- spec: perm.root perm.root.duplicate perm.rules
theorem stays (q : Pair R) (o : Output R) (ok : Valid s ev q o)
    (safe : StakeStore.Safe s.shares) :
    StakeStore.Safe o.share.store ∧ StakePreserve.Returned o.share.store o.share.value ∧
    o.root.store.filter RootEffects.keep = s.tokens.filter RootEffects.keep ∧
    ∀ k, RootDuplicate.Token.root k ∈ o.root.store ↔ RootDuplicate.Token.root k ∈ s.tokens := by
  obtain ⟨inv,returned⟩ := StakeCertificate.safe safe (StakeCertificate.supplied ok.1)
  have chosen : q.method = .duplicateMut := ok.2.1
  have effect : RootEffects.Operation s.tokens o.root.store := by
    refine ⟨q.i,o.root,?_,rfl⟩
    rw [← chosen]
    exact ok.2
  exact ⟨inv,returned,RootEffects.conserves effect⟩

end Reference.Validity.RootFrame
