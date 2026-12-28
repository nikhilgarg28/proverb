import Reference.Validity.PeriodRun

/-! On the receiver's store projection, put back the variable produced by the exit call. The complementary store belongs to the surrounding program. A generic exclusive scope supplies no equation relating the incoming and outgoing variables. -/
namespace Reference.Validity.PeriodStore
open PeriodRun PeriodHold AliasFocus PeriodChoice

variable {S : Type} (ctx : Context) (p : Path) (site : AliasStore.Site S Nat)
    (traits : Candidates) (mark : Mark)

-- spec: ops.using.exclusive core.check.enter.exclusive
def location := site.resolve site.path.root (BundleIndex.freeze ctx.operands site.path.path)

-- spec: ops.using.exclusive core.check.enter.exclusive
def arg (s : S) : Site :=
  ⟨traits,mark,⟨site.path,site.type,site.authority,(location ctx site).get s⟩⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
def execute (s : S) : Except Unit (Output × S) := do
  let o ← run ctx p (arg ctx site traits mark s)
  return (o,(location ctx site).put s (some o.endCall.finalValue))

-- spec: ops.using.exclusive core.check.enter.exclusive
def Returns (s : S) (out : Output × S) :=
  Valid ctx p (arg ctx site traits mark s) out.1 ∧
    out.2 = (location ctx site).put s (some out.1.released.2)

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem executed (s : S) (out : Output × S) :
    execute ctx p site traits mark s = .ok out ↔ Returns ctx p site traits mark s out := by
  rw [execute,bind_ok]
  simp only [checked,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨o,h,rfl⟩
    refine ⟨h,?_⟩
    simp only [(released h).1]
  · rintro ⟨h,eq⟩
    refine ⟨out.1,h,Prod.ext rfl ?_⟩
    rw [eq,(released h).1]

-- spec: ops.using.exclusive core.check.enter.exclusive
def stage := Stage.ofDecision (execute ctx p site traits mark)
  (Returns ctx p site traits mark) (executed ctx p site traits mark)

variable {ctx p site traits mark}

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem actual (h : Returns ctx p site traits mark s o) :
    let b := o.1.held.start.name
    (site.resolve b.actual.root b.saved).get o.2 = some o.1.endCall.finalValue ∧
    o.1.remaining = ctx.prior := by
  have eq := AliasBind.identity h.1.1.2
  refine ⟨?_,(released h.1).2.1⟩
  rw [eq.1,eq.2.2.2.2,h.2,(released h.1).1]
  exact Lens.written (location ctx site) ..

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem unchanged (h : Returns ctx p site traits mark s o)
    (m : receiver o.1.held.kind = .shared) : o.2 = s := by
  have eq : (location ctx site).get s = some o.1.released.2 := shared h.1 m
  rw [h.2,← eq,Lens.same]

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem exclusive_end (h : Returns ctx p site traits mark s o)
    (m : receiver o.1.held.kind = .exclusive) :
    (location ctx site).get s ≠ (location ctx site).get o.2 := by
  have eq : (location ctx site).get s = some o.1.held.start.initial := (receiver_mode h.1.1).2.2
  rw [eq,h.2,Lens.written]
  obtain ⟨_,_,_,eff,result⟩ := h.1
  rw [m] at eff
  have old := PeriodVersions.fresh eff
  rw [result]
  exact fun same => (PeriodVersions.no_reuse eff _ (old.2.1 ▸ old.1)).2.1 (Option.some.inj same)

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem blocked (h : Valid ctx p i o)
    (k : SepProof.Kernel) (recheck : SepHoles.Rechecks ctx.solver k)
    (sound : SepProof.Correct k v) (mem : PeriodGuard.Attempt.mk young (.current phase u) ∈ p.uses)
    (target : SepFootprint.Share v u.place i.arg.actual ∨
        SepFootprint.Share v u.place ⟨o.held.start.name.key,[]⟩)
    (conflict : receiver o.held.kind = .exclusive ∨ u.mode ≠ .read) : False := by
  have a := AliasBind.identity h.1.2
  rw [← a.1] at target
  rw [← a.2.1] at conflict
  have bad := PeriodGuard.blocked _ _ ctx.prior k recheck sound mem target conflict
  exact (PeriodGuard.stage ..).exclusive (o := p.uses) ⟨h.2.1,rfl⟩
    ((Stage.errors ..).mp bad)

end Reference.Validity.PeriodStore
