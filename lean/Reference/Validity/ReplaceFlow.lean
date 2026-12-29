import Reference.Validity.ReplaceGate

/-! Ordered composition of ordinary operand, place and conversion
judgments with the write judgment for a single mutable argument.
Operand formation may change the world. The place, its index operands,
the hold test and conversion all see the resulting world. -/
namespace Reference.Validity.ReplaceFlow
open Proverb.CoreSpec ReplaceGate

-- spec: core.check.replace
structure Readers (Tm LT : Type) where
  operand : State Tm LT → Stage (Operand Tm LT) (Source Tm LT) Unit
  place : State Tm LT → Stage (Place Tm LT) (ReplaceGate.Target Tm LT) Unit
  convert : Conversion Tm LT

-- spec: core.check.replace
structure Input (Tm LT : Type) where
  start : State Tm LT
  dest : Place Tm LT
  arg : Operand Tm LT

-- spec: core.check.replace core.ctx.own
structure Output (Tm LT : Type) where
  type : CTy Tm LT
  old : Tm
  after : State Tm LT

-- spec: core.check.replace core.check.call.part core.check.hold
structure Effects (Tm LT : Type) where
  access : AccessTest Tm LT
  applyWrite : Source Tm LT → ReplaceGate.Target Tm LT → Except Unit (State Tm LT)
  writes : Source Tm LT → ReplaceGate.Target Tm LT → State Tm LT → Prop

variable {Tm LT : Type} (ops : Effects Tm LT) (r : Readers Tm LT)

-- spec: core.check.replace core.check.call.part
def ExactWrite := ∀ a b t, ops.applyWrite a b = .ok t ↔ ops.writes a b t

-- spec: core.check.replace core.check.call.part core.check.hold
def run (i : Input Tm LT) : Except Unit (Output Tm LT) := do
  let a ← (r.operand i.start).check i.arg
  let b ← (r.place a.after).check i.dest
  let x ← requireOld ops.access r.convert a b
  let t ← ops.applyWrite a b
  .ok ⟨b.type,x,t⟩

-- spec: core.check.replace core.check.call.part core.check.hold
def Valid (i : Input Tm LT) (o : Output Tm LT) :=
  ∃ a b, (r.operand i.start).valid i.arg a ∧ (r.place a.after).valid i.dest b ∧
    Ready ops.access r.convert a b o.old ∧ ops.writes a b o.after ∧
    o.type = b.type

-- spec: core.check.replace core.check.call.part core.check.hold
theorem ran (ctx : ExactWrite ops) (i : Input Tm LT) (o : Output Tm LT) :
    run ops r i = .ok o ↔ Valid ops r i o := by
  simp only [run,bind_ok,Stage.accepts,ready,ctx _ _ _,Except.ok.injEq,Valid]
  constructor
  · rintro ⟨a,ha,b,hb,x,hx,t,ht,rfl⟩
    exact ⟨a,b,ha,hb,hx,ht,rfl⟩
  · rcases o with ⟨T,x,t⟩
    simp only
    rintro ⟨a,b,ha,hb,hx,ht,rfl⟩
    exact ⟨a,ha,b,hb,x,hx,t,ht,rfl⟩

-- spec: core.check.replace core.check.call.part core.check.hold
def stage (ctx : ExactWrite ops) : Stage (Input Tm LT) (Output Tm LT) Unit :=
  Stage.ofDecision (run ops r) (Valid ops r) (ran ops r ctx)

end Reference.Validity.ReplaceFlow
