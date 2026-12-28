import Reference.Validity.EntryPeriod
import Reference.Validity.YieldAliases

/-! Examples at control boundaries. The alias of p.a remains live only when a result uses it. The linear permission can disappear while its hold record remains unchanged, which is why both join projections must hold. -/
namespace Reference.Validity.EntryControl
open EntryCases EntryMerge EntryPaths EntryStep

-- spec: core.check.hold.exit
def x : Record := ⟨⟨1,3,.exclusive⟩,.place (0,[.field 0]),[],none⟩
-- spec: core.check.hold.exit
def y : Record := ⟨⟨2,4,.exclusive⟩,.place (0,[.field 1]),[],none⟩
-- spec: core.check.hold.exit
def hist (h : Record) (acts : List Action) : History := ⟨h.parent,h.origin,h.components,acts⟩
-- spec: core.check.hold.exit
def active : Record := ⟨own.self,.place (0,[]),[],some (own,false)⟩

-- spec: core.check.hold.exit
theorem branches :
    (returning env (YieldExamples.one .exclusive YieldExamples.b)).check
      [hist x [.release]] = .ok [] ∧
    (returning env (YieldExamples.one .exclusive ⟨1,[.field 1]⟩)).check
      [hist x []] = .ok [x] ∧
    (returning env (YieldExamples.one .exclusive YieldExamples.b)).check
      [hist x []] = .error (.inr ()) := ⟨rfl,rfl,rfl⟩

-- spec: core.check.hold.exit
theorem parts :
    let b := YieldAliases.child 1 0
    let c := YieldAliases.child 1 1
    let both := YieldAliases.made b c
    (returning env both).check [hist y [.release],hist x []] = .ok [x] ∧
    (EntryReturn.accessor YieldAliases.heldA YieldAliases.both [x]).check
      (YieldAliases.pair b c) = .ok [x] ∧
    (returning env both).check [hist y [],hist x []] = .error (.inr ()) :=
  ⟨rfl,rfl,rfl⟩

-- spec: core.check.hold.exit
theorem transitive :
    let parent := Record.mk ⟨3,4,.exclusive⟩ (.accessor 8 [(.exclusive,(1,[]))] 10)
      [⟨4,5,.shared⟩,⟨5,6,.exclusive⟩] none
    (EntryReturn.stage (YieldExamples.one .shared ⟨4,[]⟩)).check [parent,x] =
      .ok [parent,x] ∧
    (EntryReturn.stage (YieldExamples.one .shared ⟨4,[]⟩)).check [parent,y] =
      .error () := ⟨rfl,rfl⟩

-- spec: core.check.hold.exit
theorem gate :
    (EntryMerge.stage [active]).check [(.jump,[active]),(.jump,[active])] = .ok [active] ∧
    (EntryStore.joinAt (some ([],⟨42,1⟩))).check none = .error () ∧
    (EntryStore.joinAt (some ([],⟨42,1⟩))).check (some ([],⟨42,2⟩)) = .ok (some ([],42)) :=
  ⟨rfl,rfl,rfl⟩

-- spec: core.check.hold.exit
theorem loop :
    let s := EntryMerge.stage [active]
    s.check [(.continueLoop,[active])] = .ok [active] ∧
    s.check [(.jump,[]),(.jump,[])] = .error () ∧
    s.check [(.continueLoop,[{active with call := some (own,true)}])] = .error () ∧
    s.check [(.jump,[{active with call := some ({own with key := ⟨5,1⟩},false)}])] = .error () ∧
    s.check [(.continueLoop,[{active with origin := .place (0,[.field 3])}])] = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem released :
    let s := returning env YieldColumns.empty
    let actions := [Action.enter ctx start,Action.leave stop]
    s.check [hist active actions] = .error (.inr ()) ∧
    s.check [hist active (actions ++ [.release])] = .ok [] ∧
    s.check [hist active [.enter ctx start,.release]] = .error (.inl ()) :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.EntryControl
