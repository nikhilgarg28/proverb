import Reference.Validity.ReplaceFlow

/-! Isolate Core's name lookup, active holds, sibling dependence
and variant table. The generic replacement judgment only needs
their decisions and the corresponding relations. -/
namespace Reference.Validity.ReplaceCore
open Proverb.CoreSpec ReplaceGate ReplaceFlow

variable {Tm LT : Type} [DecidableEq Tm] (K : Logic Tm LT)
  (D : Decls Tm LT) (O : Oracle Tm LT)

-- spec: core.check.replace core.check.hold
def access : AccessTest Tm LT := ⟨canWrite K,State.canWrite K,Access.write K⟩

variable (conv : Conversion Tm LT) (a : Source Tm LT) (b : ReplaceGate.Target Tm LT)

-- spec: core.check.replace core.check.hold
theorem exclusive {x : Tm} (ok : requireOld (access K) conv a b = .ok x) :
    a.after.exclusive b.address ∧ ∀ e ∈ a.after.held, ¬ Overlaps K e.1 b.address :=
  let acc := ((ready ..).mp ok).2.2.2.1
  ⟨acc.2,acc.1⟩

-- spec: core.check.replace core.check.static
theorem static_root (name : String) (e : b.address.root = .stat name) :
    requireOld (access K) conv a b = .error () := by
  cases h : requireOld (access K) conv a b with
  | error u => cases u; rfl
  | ok x =>
    have no := (exclusive K conv a b h).1
    simp [State.exclusive,e] at no

-- spec: core.check.replace core.check.call.part
def applyWrite (a : Source Tm LT) (b : ReplaceGate.Target Tm LT) : Except Unit (State Tm LT) :=
  (writes K D O a.after b.address (.whole a.value)).mapError (fun _ => ())

-- spec: core.check.replace core.check.call.part
theorem same (ctx : Write.Context D O) (a : Source Tm LT) (b : ReplaceGate.Target Tm LT)
    (t : State Tm LT) :
    applyWrite K D O a b = .ok t ↔ Writes K D a.after b.address (.whole a.value) t := by
  rw [applyWrite,observed_ok,Write.one K ctx]

-- spec: core.check.replace core.check.call.part core.check.hold
def effects : Effects Tm LT :=
  ⟨access K,applyWrite K D O,fun src dst =>
    Writes K D src.after dst.address (.whole src.value)⟩

-- spec: core.check.replace core.check.call.part
theorem exactWrite (ctx : Write.Context D O) : ExactWrite (effects K D O) :=
  same K D O ctx

-- spec: core.check.replace core.check.case core.check.select
theorem rebuild {a : Source Tm LT} {b : ReplaceGate.Target Tm LT} {t : State Tm LT}
    {entry : RPlace Tm × String × Tm} (known : a.after.payloadUnder b.address = some entry)
    (ctx : Write.Context D O) :
    applyWrite K D O a b = .ok t ↔
      ∃ u, WritesHere K D a.after entry.1 (.whole entry.2.2) u ∧
        WritesHere K D u b.address (.whole a.value) t := by
  rw [same K D O ctx,Writes,known]

-- spec: core.check.replace core.check.case
theorem variants (ctx : Write.Context D O) {a : Source Tm LT} {b : ReplaceGate.Target Tm LT}
    {t : State Tm LT} (h : applyWrite K D O a b = .ok t)
    (q : RPlace Tm) (tag : String) (v : Tm) :
    ((q,tag) ∈ t.known ↔ (q,tag) ∈ a.after.known ∧ Retention.Retained a.after b.address q) ∧
    ((q,tag,v) ∈ t.payloads ↔ (q,tag,v) ∈ a.after.payloads ∧
      Retention.Retained a.after b.address q) :=
  Retention.write ((same K D O ctx ..).mp h) q tag v

end Reference.Validity.ReplaceCore
