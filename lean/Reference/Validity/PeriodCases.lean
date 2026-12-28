import Reference.Validity.PeriodStore

/-! Selected receiver and exclusion examples. The numbers in Core are symbolic contents. The second entry reads the variable left by the first exit. The footprints at the parent root and at the internal hold name remain reserved until then. -/
namespace Reference.Validity.PeriodCases
open PeriodHold PeriodChoice PeriodRun AliasKeys
open YieldExamples (a b)
open SepCases (solve root)

-- spec: ops.using.exclusive
def context : Context := ⟨solve,[],fun _ => .literal 0,1,2⟩

-- spec: ops.using.exclusive
def onlyMutable : Candidates := ⟨none,some (.period 8)⟩

-- spec: ops.using.exclusive
def both : Candidates := ⟨some .ordinary,some .ordinary⟩

-- spec: ops.using.exclusive
def input (path : SepPath.Place) (m : Mark) : Site :=
  ⟨onlyMutable,m,⟨path,.atom 1,.exclusive,some 2⟩⟩

-- spec: ops.using.exclusive ops.using.head
theorem borrowed :
    (PeriodChoice.stage both .exclusive).check .amp = .ok .scope ∧
    (PeriodChoice.stage both .exclusive).check .mutable = .ok .scopeMut ∧
    (PeriodChoice.stage both .exclusive).check .plain = .ok .scope ∧
    (PeriodChoice.stage ⟨some .ordinary,none⟩ .exclusive).check .mutable = .ok .scope ∧
    (PeriodChoice.stage ⟨some .ordinary,none⟩ .shared).check .mutable = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: ops.using.exclusive ops.using.period
theorem forbidden :
    (PeriodChoice.stage onlyMutable .exclusive).check .amp = .error () ∧
    (PeriodChoice.stage ⟨some .ordinary,some (.period 2)⟩ .exclusive).check .plain = .error () :=
  ⟨rfl,rfl⟩

-- spec: ops.using.exclusive
theorem insufficient :
    (PeriodChoice.stage onlyMutable .shared).check .plain = .error () ∧
    (PeriodChoice.stage ⟨none,some .ordinary⟩ .shared).check .plain = .error () := ⟨rfl,rfl⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem twice :
    (PeriodRun.stage context ⟨3,0,[⟨[],.current .runtime ⟨a,.write⟩⟩]⟩).check
      (input a .plain) = .error () ∧
    (PeriodRun.stage context ⟨3,0,[⟨[],.current .runtime ⟨⟨1,[]⟩,.read⟩⟩]⟩).check
      (input a .plain) = .error () ∧
    (PeriodHold.stage {context with prior := [⟨a,.write⟩]}).check (input a .plain) = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem logical :
    (PeriodRun.stage context ⟨3,0,[⟨[],.current .logical ⟨root,.read⟩⟩]⟩).check
      (input a .plain) = .error () := rfl

-- spec: ops.using.exclusive core.check.enter.exclusive ops.using.head
theorem mixed :
    let view : Held := ⟨.duringMut 8,⟨AliasBind.bind context.operands 1 2 .exclusive a (.atom 1),2⟩⟩
    (PeriodRun.stage context ⟨3,2,[⟨[],.snapshot 0⟩,⟨[],.current .runtime ⟨b,.read⟩⟩]⟩).check
        (input a .mutable) = .ok (finish context view ⟨3,6,7⟩) ∧
    (PeriodHold.stage {context with prior := [⟨a,.write⟩]}).check
      ⟨⟨some (.period 8),none⟩,.plain,⟨b,.atom 1,.shared,some 5⟩⟩ =
      .ok ⟨.during 8,⟨AliasBind.bind context.operands 1 2 .shared b (.atom 1),5⟩⟩ :=
  ⟨rfl,rfl⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
def cell : AliasStore.Site (Option Nat) Nat :=
  ⟨root,.atom 1,.exclusive,fun _ _ => AliasFocus.whole _⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
def runAt (next : Nat) (x : Option Nat) :=
  Prod.snd <$> (PeriodStore.stage context ⟨next,0,[]⟩ cell onlyMutable .plain).check x

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem again :
    runAt 3 (some 2) = .ok (some 4) ∧
    (runAt 3 (some 2) >>= runAt 5) = .ok (some 6) ∧
    (runAt 3 (some 2) >>= runAt 4) = .error () := ⟨rfl,rfl,rfl⟩

end Reference.Validity.PeriodCases
