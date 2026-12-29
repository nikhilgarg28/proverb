import Reference.Validity.EntryTrace

/-! Join the source receiver derivation and the two Core calls at one live hold. The type environment interns normalized receiver types. Ordinary checking supplies the bindings in scope and the other live uses of the internal name immediately before entry. -/
namespace Reference.Validity.EntryPair
open EntryMethod PeriodHold

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
structure Site where
  env : Env
  types : AliasType.Ty → Nat
  ctx : Context
  path : PeriodRun.Path
  bound : List Nat
  prior : List SepPair.Use

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
structure Input where
  site : PeriodHold.Site
  start : EntryOpen.Input
  stop : EntryClose.Call

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
structure Output where
  run : PeriodRun.Output
  bindings : EntryOpen.Output
  left : Option EntryValue.Token

variable (s : Site)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def context : EntryOpen.Context := ⟨s.ctx.solver,s.prior,s.bound⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def receiver (h : Held) : Receiver :=
  ⟨h.start.name.key,s.types h.start.name.type,h.start.name.mode⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def Valid (i : Input) (o : Output) :=
  PeriodRun.Valid s.ctx s.path i.site o.run ∧ i.start.pin.decl.kind = o.run.held.kind ∧
  EntryOpen.Valid s.env (receiver s o.run.held) (context s) i.start o.bindings ∧
  EntryClose.Valid s.env o.bindings.pin i.stop o.left

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def run (i : Input) : Except Unit Output := do
  let h ← PeriodRun.run s.ctx s.path i.site
  if i.start.pin.decl.kind = h.held.kind then
    let b ← EntryOpen.check s.env (receiver s h.held) (context s) i.start
    let left ← EntryClose.check s.env b.pin i.stop
    return ⟨h,b,left⟩
  else .error ()

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem checked (i : Input) (o : Output) : run s i = .ok o ↔ Valid s i o := by
  simp only [run,bind_ok,guard_success,PeriodRun.checked,EntryOpen.checked,EntryClose.checked,
    pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨_,h,k,_,a,_,b,rfl⟩; exact ⟨h,k,a,b⟩
  · exact fun h => ⟨_,h.1,h.2.1,_,h.2.2.1,_,h.2.2.2,rfl⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def stage := Stage.ofDecision (run s) (Valid s) (checked s)

variable {s}

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem trace (h : Valid s i o) :
    EntryTrace.Path s.env (receiver s o.run.held) .fresh
      [.enter (context s) i.start,.leave i.stop,.release] .released :=
  .cons (.enter h.2.2.1) (.cons (.leave h.2.2.2) (.cons .release .nil))

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem pinned (h : Valid s i o) :
    let p := i.start.pin
    s.env.impl p.instanceId = some p.decl ∧ i.start.fn = entry p ∧
    i.stop.fn = EntryMethod.exit p ∧ i.stop.key = p.key ∧ i.stop.self = receiver s o.run.held ∧
    i.stop.extras = p.args ∧ p.args = s.env.extras i.stop.self p.instanceId := by
  obtain ⟨_,_,a,b⟩ := h
  have pins : o.bindings.pin = i.start.pin := by rw [a.2.2.2.2.2]; rfl
  rw [pins] at b
  obtain ⟨f,x,k,args⟩ := b.1
  obtain ⟨res,r,_,_,start,_,target⟩ := a.1
  exact ⟨res,start,f,k,x.trans r,args,by rw [x,r]; exact target⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned ops.using.needs
theorem extra (h : Valid s i o) (sel : AuxLookup.Selection)
    (resolved : s.env.extras i.stop.self i.start.pin.instanceId = AuxPins.args sel) :
    i.stop.extras = AuxPins.args sel ∧
    EntryStep.pins (.active i.start.pin) = AuxPins.pins sel ∧
    EntryStep.pins (.exited i.start.pin) = AuxPins.pins sel := by
  obtain ⟨_,_,_,_,_,a,b⟩ := pinned h
  have eq := b.trans resolved
  exact ⟨a.trans eq,by simp [EntryStep.pins,EntryMethod.reserved,eq,AuxPins.pins],
    by simp [EntryStep.pins,EntryMethod.reserved,eq,AuxPins.pins]⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.enter.exclusive
theorem modes (h : Valid s i o) :
    i.stop.self.mode = o.run.startCall.mode ∧ i.stop.self.mode = o.run.endCall.mode ∧
    i.stop.self.name = o.run.startCall.self ∧ i.stop.self.name = o.run.endCall.self ∧
    o.run.released = (i.site.arg.actual,o.run.endCall.finalValue) := by
  have name : o.run.held.start.name.key = s.ctx.name := by rw [h.1.1.2.2.2.2.2.2]; rfl
  have auth := (PeriodHold.receiver_mode h.1.1).1
  obtain ⟨_,_,a,b,c,d,_⟩ := PeriodCalls.exact_pair h.1
  rw [(pinned h).2.2.2.2.1]
  exact ⟨auth.trans c.symm,auth.trans d.symm,name.trans a.symm,name.trans b.symm,
    (PeriodRun.released h.1).1⟩

end Reference.Validity.EntryPair
