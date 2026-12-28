import Reference.Validity.PeriodStore
import Reference.Validity.PeriodAccess

/-! The generated methods in a checked receiver trace must belong to the same component, use the same hold, and have the mode selected by its trait. Reading the entry's final variable in the exit record describes the prior symbolic binding, not equality of runtime values. -/
namespace Reference.Validity.PeriodCalls
open PeriodChoice PeriodRun PeriodOnly

-- spec: ops.using.exclusive core.check.enter.exclusive ops.using.period.only
theorem exact_pair (h : Valid ctx p i o) :
    o.startCall.method = .enter o.held.kind ∧ o.endCall.method = .leave o.held.kind ∧
    o.startCall.self = ctx.name ∧ o.endCall.self = ctx.name ∧
    o.startCall.mode = (PeriodContract.members o.held.kind).receiverMode ∧
    o.endCall.mode = (PeriodContract.members o.held.kind).receiverMode ∧
    o.startCall.initial = o.held.start.initial := by
  obtain ⟨held,_,_,_,eq⟩ := h
  have auth := (PeriodHold.receiver_mode held).1
  have name : o.held.start.name.key = ctx.name := by
    rw [held.2.2.2.2.2.2]; rfl
  rw [eq]
  exact ⟨rfl,rfl,name,name,auth,auth,rfl⟩

-- spec: ops.using.exclusive core.check.enter.exclusive ops.using.only
theorem authorized (h : Valid ctx p i o) :
    PeriodOnly.stage.check [.inserted o.startCall.method,.inserted o.endCall.method] =
      .ok [.inserted (.enter o.held.kind),.inserted (.leave o.held.kind)] ∧
    ∀ u, PeriodOnly.stage.check [.written u (.protocol o.startCall.method)] = .error () := by
  obtain ⟨a,b,_⟩ := exact_pair h
  rw [a,b]
  exact ⟨rfl,fun _ => rfl⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem finals (h : Valid ctx p i o) (m : receiver o.held.kind = .exclusive) :
    o.startCall.finalValue = p.next ∧ o.endCall.finalValue = p.next + 1 + p.inside ∧
    o.released = (i.arg.actual,o.endCall.finalValue) ∧ o.next = o.endCall.finalValue + 1 := by
  have home := (released h).1
  obtain ⟨_,_,_,eff,r⟩ := h
  rw [m] at eff
  rw [r] at home ⊢
  cases eff
  exact ⟨rfl,rfl,home,rfl⟩

end Reference.Validity.PeriodCalls
