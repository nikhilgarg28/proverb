import Reference.Validity.RootHistory
import Reference.Validity.RootLaunch
import Reference.Validity.RootOrder
import Reference.Validity.ScopeTupleExclusive

/-! Projections at the permission boundary. Unrelated bodies, the choice of a thread handle and the acceptance of the external entry are independent inputs. -/
namespace Reference.Validity.RootCases
open RootKind RootDuplicate

-- spec: perm.root
def owner : OpeningAccess.Home := ⟨0,[2]⟩

-- spec: perm.root
def launch : RootGrant.Request := ⟨⟨owner,1,false⟩,[.abort]⟩

-- spec: perm.root
theorem borrowed :
    (RootGrant.stage owner [.abort]).check launch = .ok [.root .abort] ∧
    RootPlace.stage.check ⟨some (.abort,.localPlace 0),.localPlace 0,.lend⟩ =
      .ok ⟨some (.abort,.localPlace 0),some .abort⟩ ∧
    RootPower.stage.check ⟨.stop .abort,[.abort],[]⟩ = .ok (.stop .abort) :=
  ⟨rfl,rfl,rfl⟩

-- spec: perm.root
theorem wrapped :
    (RootGrant.stage owner [.abort]).check launch = .ok [.root .abort] ∧
    RootPlace.stage.check ⟨some (.abort,.localPlace 0),.localPlace 0,
      .move (.member (.localPlace 1) 0)⟩ = .ok ⟨some (.abort,.member (.localPlace 1) 0),none⟩ ∧
    RootPlace.stage.check ⟨some (.abort,.member (.localPlace 1) 0),.member (.localPlace 1) 0,
      .discard⟩ = .ok ⟨none,none⟩ :=
  ⟨rfl,rfl,rfl⟩

-- spec: perm.root perm.struct
theorem invented :
    (SealBoundary.pipeline (schema owner)).check ⟨⟨⟨1,[]⟩,0,false⟩,.build⟩ =
      .error (.inl ()) ∧
    RootPlace.stage.check ⟨none,.localPlace 0,.literal⟩ = .error () ∧
    (RootGrant.stage owner []).check launch = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: perm.root.spawn
theorem parallel (a : Nat) :
    (RootLaunch.stage Nat).check ⟨a,[.spawn,.abort],some 3⟩ = .ok (.started 3 a) ∧
    (RootLaunch.stage Nat).check ⟨a,[.spawn,.abort],none⟩ = .ok (.failed a) := ⟨rfl,rfl⟩

-- spec: perm.root.spawn
theorem quiet (a : Nat) (outcome : Option Nat) :
    (RootLaunch.stage Nat).check ⟨a,[.abort],outcome⟩ = .error () := rfl

-- spec: perm.root.deadlock
theorem guard :
    RootWait.stage.check ⟨.acquire false,[.deadlock]⟩ = .ok (.guard false) ∧
    RootWait.stage.check ⟨.trustedEvent,[]⟩ = .ok .ordered := ⟨rfl,rfl⟩

-- spec: perm.root.deadlock
theorem try_guard :
    RootWait.stage.check ⟨.acquire true,[]⟩ = .error () ∧
    RootWait.stage.check ⟨.acquire true,[.deadlock]⟩ = .ok (.guard true) := ⟨rfl,rfl⟩

-- spec: perm.root.spawn perm.root.duplicate
theorem job (n : Nat) :
    RootDuplicate.stage.check ⟨[.root .spawn,.root .abort],1,.duplicateMut⟩ =
      .ok ⟨[.root .spawn,.root .abort,.root .abort],2,.abort⟩ ∧
    (RootLaunch.stage (Nat × Store)).check ⟨(n,[.root .abort]),[.spawn],some 5⟩ =
      .ok (.started 5 (n,[.root .abort])) ∧
    RootPower.stage.check ⟨.stop .abort,RootEffects.borrowed [.root .abort],[]⟩ =
      .ok (.stop .abort) := ⟨rfl,rfl,rfl⟩

-- spec: perm.root.duplicate
theorem shared : RootDuplicate.stage.check ⟨[.root .heap],0,.duplicateShared⟩ = .error () := rfl

-- spec: trust.import.roots.give
theorem pass :
    let s : RootGive.Signature := ⟨[.owned .abort],.absent,[.own .abort]⟩
    RootGive.stage.check ⟨none,s⟩ = .ok s := rfl

-- spec: trust.import.roots.give
theorem concealed :
    RootGive.stage.check ⟨none,⟨[],.group (.own .abort) .absent,[]⟩⟩ = .error () := rfl

-- spec: trust.import.roots.give
theorem grant :
    RootGive.stage.check ⟨none,⟨[],.absent,[.own .abort]⟩⟩ = .error () := rfl

-- spec: perm.root perm.root.duplicate perm.rules
theorem two_faults :
    letI := ScopeTupleExclusive.quota 1
    let no : StakeCheck.Evidence Nat := fun _ => none
    let start : RootFrame.Context Nat := ⟨StakeStore.initial,[]⟩
    let q : RootFrame.Pair Nat := ⟨.validate ⟨0,0⟩,0,.duplicateMut⟩
    RootFrame.sharesFirst start no q = .error .share ∧
    RootFrame.rootsFirst start no q = .error .root ∧
    (RootFrame.left start no).check q = (RootFrame.right start no).check q :=
  ⟨rfl,rfl,rfl⟩

-- spec: perm.root perm.root.duplicate perm.rules
theorem two_successes :
    letI := ScopeTupleExclusive.quota 1
    let no : StakeCheck.Evidence Nat := fun _ => none
    let s := StakeStore.issue StakeStore.initial (1 : Nat)
    let start : RootFrame.Context Nat := ⟨s,[.root .heap]⟩
    let q : RootFrame.Pair Nat := ⟨.validate ⟨0,0⟩,0,.duplicateMut⟩
    let o : RootFrame.Output Nat := ⟨⟨s,.validated 1⟩,⟨[.root .heap,.root .heap],1,.heap⟩⟩
    RootFrame.sharesFirst start no q = .ok o ∧ RootFrame.rootsFirst start no q = .ok o :=
  ⟨rfl,rfl⟩

end Reference.Validity.RootCases
