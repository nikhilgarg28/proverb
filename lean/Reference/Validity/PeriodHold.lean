import Reference.Validity.PeriodGuard

/-! Selection and acquisition at an evaluated, initialized operand. The request includes the written borrow mark independently from authority at the underlying place. The selected trait fixes the hold and both receiver modes. -/
namespace Reference.Validity.PeriodHold
open PeriodChoice AliasKeys AliasBind YieldBase SepPair

-- spec: ops.using.exclusive ops.using.head ops.using.period
structure Context where
  solver : SepHoles.Solver
  prior : List Use
  operands : BundleIndex.Env
  name : Nat
  block : Nat

-- spec: ops.using.exclusive ops.using.head ops.using.period
structure Site where
  implementations : Candidates
  mark : Mark
  arg : Arg Nat

-- spec: ops.using.exclusive ops.using.head ops.using.period
structure Held where
  kind : Component
  start : Start Nat

variable (ctx : Context)

-- spec: ops.using.exclusive ops.using.head ops.using.period
def hold (i : Site) : Except Unit Held := do
  let x ← choose i.implementations i.arg.authority i.mark
  let h ← enter ctx.solver ctx.prior ctx.operands ctx.name ctx.block (receiver x) i.arg
  return ⟨x,h⟩

-- spec: ops.using.exclusive ops.using.head ops.using.period
def Accepted (i : Site) (h : Held) :=
  Selected i.implementations i.arg.authority i.mark h.kind ∧
    Opens ctx.solver ctx.prior ctx.operands ctx.name ctx.block (receiver h.kind) i.arg h.start

-- spec: ops.using.exclusive ops.using.head ops.using.period
theorem held (i : Site) (h : Held) : hold ctx i = .ok h ↔ Accepted ctx i h := by
  rw [hold,bind_ok]
  simp only [chosen,bind_ok,entered,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨x,s,a,ok,rfl⟩; exact ⟨s,ok⟩
  · exact fun ok => ⟨h.kind,ok.1,h.start,ok.2,rfl⟩

-- spec: ops.using.exclusive ops.using.head ops.using.period
def stage := Stage.ofDecision (hold ctx) (Accepted ctx) (held ctx)

variable {ctx}

-- spec: ops.using.exclusive ops.using.head ops.using.period
theorem receiver_mode (h : Accepted ctx i o) :
    o.start.name.mode = (PeriodContract.members o.kind).receiverMode ∧
    o.start.name.actual = i.arg.actual ∧ i.arg.current = some o.start.initial := by
  obtain ⟨a,m,_,eq,_⟩ := AliasBind.identity h.2
  exact ⟨m.trans (PeriodContract.selected h.1).1.symm,a,eq⟩

-- spec: ops.using.exclusive ops.using.head ops.using.period
theorem reserved (h : Accepted ctx i o) :
    active o.start.name ctx.prior = ⟨i.arg.actual,mode (receiver o.kind)⟩ :: ctx.prior ∧
    (i.mark = .mutable → i.arg.authority = .exclusive) :=
  ⟨(records h.2).1,(rights _ _ _ h.1).2.1⟩

-- spec: ops.using.exclusive ops.using.head ops.using.period
theorem other (h : Accepted ctx i o) (k : SepProof.Kernel)
    (recheck : SepHoles.Rechecks ctx.solver k) (sound : SepProof.Correct k v)
    (old : p ∈ ctx.prior) (meet : SepFootprint.Share v i.arg.actual p.place) :
    receiver o.kind = .shared ∧ p.mode = .read := by
  have pair := AliasGuard.permits _ _ k recheck sound h.2.2.2.2.1 p old meet
  refine ⟨?_,pair.2⟩
  cases e : receiver o.kind with
  | shared => rfl
  | exclusive =>
    have bad : mode (receiver o.kind) = .read := pair.1
    rw [e] at bad; cases bad

end Reference.Validity.PeriodHold
