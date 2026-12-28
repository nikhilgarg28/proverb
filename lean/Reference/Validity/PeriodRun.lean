import Reference.Validity.PeriodOnly
import Reference.Validity.PeriodHold
import Reference.Validity.PeriodVersions

/-! Use a checked scope implementation on one typed path. This projection tracks the receiver from the acquired place through both calls and the release. Ordinary call obligations including the exit evidence are inputs to this receiver judgment. -/
namespace Reference.Validity.PeriodRun
open PeriodHold PeriodGuard PeriodChoice YieldBase

-- spec: ops.using.exclusive core.check.enter.exclusive
structure Path where
  next : Nat
  inside : Nat
  uses : List Attempt

-- spec: ops.using.exclusive core.check.enter.exclusive
structure Call where
  method : PeriodOnly.Member
  self : Nat
  mode : Loan
  initial : Nat
  finalValue : Nat

-- spec: ops.using.exclusive core.check.enter.exclusive
structure Output where
  held : Held
  startCall : Call
  endCall : Call
  remaining : List SepPair.Use
  released : SepPath.Place × Nat
  next : Nat

-- spec: ops.using.exclusive core.check.enter.exclusive
def finish (ctx : Context) (h : Held) (r : PeriodVersions.Result) : Output :=
  let b := h.start.name
  ⟨h,⟨.enter h.kind,b.key,b.mode,h.start.initial,r.entryFinal⟩,
      ⟨.leave h.kind,b.key,b.mode,r.entryFinal,r.exitFinal⟩,ctx.prior,(b.actual,r.exitFinal),r.next⟩

variable (ctx : Context) (p : Path)

-- spec: ops.using.exclusive core.check.enter.exclusive
def run (i : Site) : Except Unit Output := do
  let h ← hold ctx i
  let _ ← scan ctx.solver h.start.name ctx.prior p.uses
  let r ← PeriodVersions.update h.start.name.mode ⟨h.start.initial,p.next,p.inside⟩
  return finish ctx h r

-- spec: ops.using.exclusive core.check.enter.exclusive
def Valid (i : Site) (o : Output) :=
  Accepted ctx i o.held ∧
    (∀ q ∈ p.uses, Legal ctx.solver o.held.start.name ctx.prior q) ∧
    ∃ r, PeriodVersions.Effects (receiver o.held.kind)
      ⟨o.held.start.initial,p.next,p.inside⟩ r ∧ o = finish ctx o.held r

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem checked (i : Site) (o : Output) : run ctx p i = .ok o ↔ Valid ctx p i o := by
  rw [run,bind_ok]
  simp only [held,bind_ok,scanned,PeriodVersions.updated,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨h,a,_,⟨u,rfl⟩,r,e,rfl⟩
    rw [(AliasBind.identity a.2).2.1] at e
    exact ⟨a,u,r,e,rfl⟩
  · rintro ⟨a,u,r,e,eq⟩
    rw [← (AliasBind.identity a.2).2.1] at e
    exact ⟨o.held,a,p.uses,⟨u,rfl⟩,r,e,eq.symm⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
def stage := Stage.ofDecision (run ctx p) (Valid ctx p) (checked ctx p)

variable {ctx p}

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem released (h : Valid ctx p i o) :
    o.released = (i.arg.actual,o.endCall.finalValue) ∧ o.remaining = ctx.prior ∧
    o.startCall.mode = receiver o.held.kind ∧ o.endCall.mode = o.startCall.mode ∧
    o.startCall.finalValue = o.endCall.initial := by
  obtain ⟨a,_,_,_,eq⟩ := h
  have b := AliasBind.identity a.2
  rw [eq]
  exact ⟨congrArg (·,_) b.1,rfl,b.2.1,rfl,rfl⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem exclusive (h : Valid ctx p i o) (m : receiver o.held.kind = .exclusive) :
    o.startCall.mode = .exclusive ∧ o.endCall.mode = .exclusive ∧
    o.startCall.initial < o.startCall.finalValue ∧
    o.startCall.finalValue + p.inside < o.released.2 ∧ o.released.2 < o.next := by
  obtain ⟨a,_,_,e,eq⟩ := h
  rw [m] at e
  have fresh := PeriodVersions.fresh e
  have mode := (AliasBind.identity a.2).2.1.trans m
  rw [eq]
  exact ⟨mode,mode,fresh.1,fresh.2.2⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem shared (h : Valid ctx p i o) (m : receiver o.held.kind = .shared) :
    i.arg.current = some o.released.2 := by
  obtain ⟨a,_,_,e,eq⟩ := h
  rw [m] at e
  rw [eq]
  exact (receiver_mode a).2.2.trans (congrArg some (PeriodVersions.retains e).2.symm)

end Reference.Validity.PeriodRun
