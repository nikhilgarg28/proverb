import Reference.Validity.PeriodFlow
import Reference.Validity.PeriodStack
import Reference.Validity.PeriodCases
import Reference.Validity.PeriodTuple
import Reference.Validity.PeriodAccess

/-! Examples at resolved entry and cleanup boundaries. The drop service in these cases checks the exact list of locals reserved before drops and the order of remaining local drops. A token's identity may change and its type must still match. -/
namespace Reference.Validity.PeriodExitCases
open PeriodSchedule PeriodCleanup AliasKeys PeriodTake

-- spec: ops.using.order ops.using.period.one
def policy : Policy := ⟨forward,forward⟩

-- spec: ops.using.order values.drop.order ops.using.deed
def drops (expected : Request) (post : After) : Stage Request After Unit where
  check req :=
    if req.saved = expected.saved ∧ req.drops = expected.drops then .ok post else .error ()
  valid req out := req = expected ∧ post = out
  rejects req _ := req ≠ expected
  accepts req out := by
    cases req; cases expected
    simp [guard_success]
  errors req e := by
    cases req; cases expected
    split <;> simp_all

-- spec: ops.using.order ops.using.period.one
def pair : List Component := [.during 5,.duringMut 5]

-- spec: ops.using.order ops.using.period.one
def first : PeriodSlots.Slot := ⟨0,.during 5⟩
-- spec: ops.using.order ops.using.period.one
def second : PeriodSlots.Slot := ⟨1,.duringMut 5⟩

-- spec: ops.using.order ops.using.period.one
def pairBlock : Block :=
  ⟨pair,[7,8],fun _ => ⟨some 1,none⟩,drops ⟨[],[8,7]⟩ (fun _ => some 2)⟩

-- spec: ops.using.order ops.using.period.one
def result : Exit :=
  ⟨[],[(.period 5,.slotAfter 2)],
    [.drop 8,.drop 7,.stop 5,.leave second (.period 5),.leave first (.period 5),
      .release second,.release first]⟩

-- spec: ops.using.order ops.using.period.one
theorem ordered :
    (PeriodSchedule.stage policy).check pair =
      .ok ⟨[.hold first,.hold second,.start 5,.enter first (.period 5),.enter second (.period 5)],
        [.period 5],[.stop 5,.leave second (.period 5),.leave first (.period 5),
          .release second,.release first]⟩ := rfl

-- spec: ops.using.order ops.using.period.one values.drop.order ops.using.deed
theorem cleanup :
    (PeriodCleanup.stage policy).check pairBlock = .ok result := rfl

-- spec: ops.using.order elab.hold
theorem nested :
    (PeriodStack.stage policy).check [.scope 1 pairBlock,.localVar 3,.alias 4,.scope 2 pairBlock] =
      .ok [.endScope 2 result,.release 4,.drop 3,.endScope 1 result] := rfl

-- spec: ops.using.order ops.using.period.one ops.using.deed
def gone : Block :=
  ⟨pair,[],fun _ => ⟨none,none⟩,drops ⟨[],[]⟩ (fun _ => none)⟩

-- spec: ops.using.order ops.using.period.one ops.using.deed
theorem lost :
    (PeriodCleanup.stage policy).check gone = .error () := rfl

-- spec: ops.using.order ops.using.period.one values.drop.order elab.hold
theorem escape (j : BundleExtent.Jump) :
    (PeriodFlow.stage policy).check ⟨2,pairBlock,[.other,.jump j [.block 2],.other]⟩ =
      .ok ⟨⟨[.other],some (.jump j [.block 2]),[.other]⟩,some result⟩ ∧
    (PeriodFlow.stage policy).check ⟨2,gone,[.jump j [.block 1]]⟩ =
      .ok ⟨⟨[.jump j [.block 1]],none,[]⟩,none⟩ ∧
    (PeriodFlow.every policy).check
      [⟨2,pairBlock,[.endOf (.block 2)]⟩,⟨2,gone,[.returning []]⟩] = .error () := ⟨rfl,rfl,rfl⟩

-- spec: ops.using.deed values.drop.order elab.hold
theorem named :
    let b := {pairBlock with
        initial := fun _ => ⟨none,some 4⟩
        drop := drops ⟨[(.period 5,4)],[8,7]⟩ (fun _ => none)}
    (PeriodCleanup.stage policy).check b =
      .ok {result with saved := [(.period 5,4)],payments := [(.period 5,.localBefore 4)]} := rfl

-- spec: ops.using.exclusive ops.using.deed
theorem relay :
    PeriodChoice.choose PeriodCases.onlyMutable .exclusive .plain = .ok (.duringMut 8) ∧
    ((PeriodUse.stage (fun _ => some 1) (.period 8)).check .move >>= fun t =>
      (PeriodUse.stage t (.period 8)).check (.fill 2)) =
      .ok (PeriodUse.write (fun _ => some 1) (.period 8) (some 2)) :=
  ⟨rfl,PeriodUse.relay _ _ rfl 2⟩

-- spec: ops.using.order
theorem pick :
    let b : Block := ⟨[.during 0],[3],fun _ => ⟨some 1,none⟩,drops ⟨[],[3]⟩ (fun _ => some 1)⟩
    (PeriodCleanup.stage policy).check b =
      .ok ⟨[],[(.period 0,.slotAfter 1)],
        [.drop 3,.stop 0,.leave ⟨0,.during 0⟩ (.period 0),.release ⟨0,.during 0⟩]⟩ := rfl

end Reference.Validity.PeriodExitCases
