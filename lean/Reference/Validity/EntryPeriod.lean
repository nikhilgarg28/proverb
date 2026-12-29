import Reference.Validity.EntryCases

/-! One period, two distinct Body results. Lending and returning use ordinary permission movement. A successful end supplies the very proof both exits require, including after the token has gone through a helper. -/
namespace Reference.Validity.EntryPeriod
open EntryMethod EntryCases EntryStore

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def k : Key := ⟨8,3⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def pin (writing : Bool) : Pin :=
  if writing then ⟨⟨1,7,.exclusive⟩,2,write,k,[]⟩ else ⟨⟨9,6,.shared⟩,1,read,k,[]⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def first (writing : Bool) : EntryOpen.Input :=
  ⟨pin writing,entry (pin writing),some k,some 53,2,[3,4]⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def last (writing : Bool) (proof : Key) : EntryClose.Call :=
  let p := pin writing
  ⟨EntryMethod.exit p,p.self,k,⟨some ⟨if writing then 32 else 31,4⟩,.move⟩,some proof,[]⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def site (uses : List PeriodGuard.Attempt) : EntryPair.Site :=
  ⟨env,fun | .atom t => t | _ => 0,PeriodCases.context,⟨3,2,uses⟩,[],[]⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def input (proof : Key) : EntryPair.Input :=
  ⟨⟨PeriodCases.onlyMutable,.mutable,⟨YieldExamples.a,.atom 7,.exclusive,some 2⟩⟩,
    first true,last true proof⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def closeBoth (ops : List Op) : Except Unit (Nat × Nat) := do
  let s ← run (some ([],⟨53,11⟩)) ops
  let (proof,_) ← EntryClose.finish env k (direct s)
  let o ← EntryPair.run (site []) (input proof)
  let _ ← EntryTrace.run env (pin false).self .fresh
    [.enter ctx (first false),.leave (last false proof),.release]
  return (o.run.startCall.initial,o.run.released.2)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem shared :
    closeBoth [] = .ok (2,6) ∧
    (EntryOpen.stage env (pin false).self ctx).check (first false) =
      .ok ⟨pin false,(2,21),[(3,.permission 31),(4,.entered 1 k 9 2)]⟩ ∧
    (EntryOpen.stage env (pin true).self ctx).check (first true) =
      .ok ⟨pin true,(2,22),[(3,.permission 32),(4,.entered 2 k 1 2)]⟩ := ⟨rfl,rfl,rfl⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem old :
    (EntryPair.stage (site [])).check (input k) = .ok o →
    o.run.released.2 ≠ o.run.startCall.initial := by
  intro h
  have v : EntryPair.Valid (site []) (input k) o := (Stage.accepts ..).mp h
  have m : PeriodChoice.receiver o.run.held.kind = .exclusive := by rw [← v.2.1]; rfl
  obtain ⟨_,_,a,b,_⟩ := PeriodRun.exclusive v.1 m
  omega

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem in_use :
    (EntryPair.stage (site [⟨[],.current .runtime ⟨YieldExamples.a,.read⟩⟩])).check
      (input k) = .error () := rfl

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem evidence :
    (EntryOpen.stage env (pin true).self ctx).check {(first true) with shared := none} = .error () ∧
    (EntryOpen.stage env (pin true).self ctx).check {(first true) with keyArg := none} = .error () ∧
    (EntryOpen.stage env (pin true).self ctx).check {(first true) with shared := some 54} = .error () ∧
    (EntryPair.stage (site [])).check (input ⟨8,4⟩) = .error () ∧
    (EntryClose.stage env (pin false)).check {(last false k) with over := none} = .error () ∧
    (EntryClose.stage env (pin true)).check
      {(last true k) with payment := ⟨some ⟨31,4⟩,.move⟩} = .error () ∧
    (EntryClose.stage env (pin true)).check
      {(last true k) with payment := ⟨some ⟨32,4⟩,.copy⟩} = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem borrowed : closeBoth [.borrow] = .ok (2,6) := rfl
-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem stash : closeBoth [.pack 4,.unpack 4] = .ok (2,6) := rfl
-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem helper : closeBoth [.relay ⟨53,73⟩] = .ok (2,6) := rfl
-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem hidden : closeBoth [.pack 4,.give] = .error () := rfl
-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem missing : closeBoth [.give] = .error () := rfl

end Reference.Validity.EntryPeriod
