import Reference.Validity.ScopeTupleDispatch
import Reference.Validity.ScopeTupleCharter
import Reference.Validity.EntryPeriod

/-! The earlier lending examples exercise different boundaries. A pair of lends can be entered directly with one lifetime. It cannot discharge an ordinary Scope bound or accept two lifetime names. Losing the period token also fails on a correctly bound head. -/
namespace Reference.Validity.ScopeTupleConflict
open ScopeTupleWitness

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem binders :
    (AliasBinder.pipeline (.tuple [1,2])).check [.during 8,.during 8] = .error (.inr ()) ∧
    (AliasBinder.pipeline (.single 1)).check [.during 8,.during 8] =
      .ok ⟨[.period 8],[(.period 8,1)]⟩ ∧
    (AliasBinder.pipeline (.tuple [1,2])).check [.scope,.scope] =
      .ok ⟨[.own 0,.own 1],[(.own 0,1),(.own 1,2)]⟩ := ⟨rfl,rfl,rfl⟩

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem relay :
    (AliasBinder.pipeline (.tuple [1,2])).check [.during 8,.during 8] = .error (.inr ()) ∧
    EntryPeriod.closeBoth [.relay ⟨53,73⟩] = .ok (2,6) := ⟨binders.1,EntryPeriod.helper⟩

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem lost :
    (AliasBinder.pipeline (.tuple [1,2])).check [.during 8,.during 8] = .error (.inr ()) ∧
    EntryPeriod.closeBoth [.give] = .error () := ⟨binders.1,EntryPeriod.missing⟩

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem lends :
    let policy := PeriodSchedule.Policy.mk PeriodSchedule.forward PeriodSchedule.forward
    let ks := [AliasKeys.Component.during 8,.during 8]
    (ScopeTupleMode.stage policy ks).check .direct = .ok (PeriodSchedule.plan policy ks) ∧
    (PeriodSchedule.plan policy ks).permissions = [.period 8] ∧
    (ScopeTupleDerive.builtin ScopeTupleCases.table [.leaf 6,.leaf 6]).check (.bound .shared) =
      .error () := ⟨direct.2.1,direct.2.2,no_lending_pair⟩

end Reference.Validity.ScopeTupleConflict
