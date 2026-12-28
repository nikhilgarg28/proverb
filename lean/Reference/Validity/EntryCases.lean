import Reference.Validity.EntryPaths
import Reference.Validity.EntryStore
import Reference.Validity.PeriodCases

/-! Counter has a constant key and unit permission at every key. The two other instances share period 8. Concrete decisions exercise the resolved calls, including changes that preserve the permission type while invalidating the call. -/
namespace Reference.Validity.EntryCases
open EntryMethod EntryStep EntryTrace

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def counter : Decl := ⟨4,.scope,10,11,5⟩
-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def read : Decl := ⟨6,.during 8,12,13,0⟩
-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def write : Decl := ⟨7,.duringMut 8,14,15,0⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def env : Env where
  impl
    | 0 => some counter
    | 1 => some read
    | 2 => some write
    | _ => none
  extras := fun _ _ => []
  inside := fun i _ => i+20
  held := fun _ _ => 0
  body := fun i _ => i+30
  periodHeld := fun k => k.term+50
  copyable := fun n => decide (n = 0)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def ctx : EntryOpen.Context := ⟨SepCases.solve,[],[8]⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def own : Pin := ⟨⟨1,4,.shared⟩,0,counter,⟨5,0⟩,[]⟩
-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def start : EntryOpen.Input := ⟨own,.enter 0 10,none,none,2,[3,4,5]⟩
-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def stop : EntryClose.Call := ⟨.exit 0 11,own.self,own.key,⟨some ⟨0,91⟩,.copy⟩,none,[]⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def finish (c : EntryOpen.Context) (i : EntryOpen.Input) (a : EntryClose.Call) :=
  (EntryTrace.stage env own.self .fresh).check [.enter c i,.leave a,.release]

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem constant :
    finish ctx start stop = .ok .released ∧
    (EntryOpen.stage env own.self ctx).check start =
      .ok ⟨own,(2,20),[(3,.key ⟨5,0⟩),(4,.permission 0),(5,.entered 0 ⟨5,0⟩ 1 2)]⟩ ∧
    (EntryClose.stage env own).check stop = .ok (some ⟨0,91⟩) := ⟨rfl,rfl,rfl⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem fresh_names :
    finish {ctx with bound := [2,3,4,5]} {start with result := 6, names := [7,8,9]} stop =
      .ok .released ∧
    finish ctx {start with names := [2,3,4]} stop = .error () ∧
    finish ctx {start with names := [3,4,8]} stop = .error () ∧
    finish ctx {start with names := [3,4]} stop = .error () := ⟨rfl,rfl,rfl,rfl⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem wrong_key :
    env.held 0 own.key = env.held 0 ⟨5,1⟩ ∧
    finish ctx start {stop with key := ⟨5,1⟩} = .error () ∧
    finish ctx start {stop with fn := .exit 1 11} = .error () ∧
    finish ctx start {stop with fn := .exit 0 12} = .error () ∧
    finish ctx start {stop with self := {own.self with name := 9}} = .error () ∧
    finish ctx start {stop with self := {own.self with mode := .exclusive}} = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem wrong_entry :
    finish ctx {start with fn := .other 10} stop = .error () ∧
    finish ctx {start with fn := .tupleEnter} stop = .error () ∧
    finish ctx {start with keyArg := some own.key} stop = .error () ∧
    finish ctx {start with pin := {own with decl := {counter with exit := 66}}} stop = .error () ∧
    finish ctx {start with pin := {own with self := {own.self with type := 2}}} stop = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem conflict :
    finish {ctx with prior := [⟨⟨1,[.field 2]⟩,.write⟩]} start stop = .error () ∧
    finish {ctx with prior := [⟨⟨1,[]⟩,.read⟩]} start stop = .ok .released :=
  ⟨rfl,rfl⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem order :
    let s := EntryTrace.stage env own.self .fresh
    s.check [.enter ctx start,.release] = .error () ∧
    s.check [.leave stop] = .error () ∧
    s.check [.enter ctx start,.enter ctx start] = .error () ∧
    s.check [.enter ctx start,.leave stop,.leave stop] = .error () ∧
    s.check [.enter ctx start,.leave stop,.enter ctx start] = .error () ∧
    s.check [.release,.enter ctx start] = .error () ∧ s.check [.release] = .ok .released :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: core.check.enter.key core.check.enter.pinned
theorem payment :
    finish ctx start {stop with payment := ⟨some ⟨0,21⟩,.move⟩} = .ok .released ∧
    finish ctx start {stop with payment := ⟨some ⟨0,42⟩,.move⟩} = .ok .released ∧
    finish ctx start {stop with payment := ⟨some ⟨0,42⟩,.borrow⟩} = .error () ∧
    finish ctx start {stop with payment := ⟨some ⟨99,42⟩,.move⟩} = .error () ∧
    finish ctx start {stop with payment := ⟨none,.move⟩} = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.EntryCases
