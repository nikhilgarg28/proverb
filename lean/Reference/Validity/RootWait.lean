import Reference.Validity.RootPower

/-! Root obligations at lock and wait sites. A long-lived guard can survive a wait even when its acquisition is nonblocking. A lock_in call needs an independent order proof. Deadlock never manufactures that proof. Direct primitive calls differ from the trusted wrappers that mask the requirement in their own signatures. -/
namespace Reference.Validity.RootWait
open RootKind RootPower

-- spec: perm.root.deadlock
inductive Operation where
  | acquire (tryOnly : Bool)
  | wait (cancellable : Bool)
  | unordered
  | lockIn (proved : Bool)
  | trustedEvent
  | trustedOrdered
  | userWait

-- spec: perm.root.deadlock
structure Request where
  op : Operation
  roots : List Kind

-- spec: perm.root.deadlock
def lower : Operation → Except Unit Act
  | .acquire b => .ok (.guard b)
  | .wait b => .ok (.primitiveWait b)
  | .unordered => .ok .unordered
  | .lockIn false => .error ()
  | .lockIn true | .trustedEvent | .trustedOrdered => .ok .ordered
  | .userWait => .ok .unordered

-- spec: perm.root.deadlock
def Valid (r : Request) (o : Act) : Prop :=
  match r.op with
  | .acquire b => .deadlock ∈ r.roots ∧ .guard b = o
  | .wait b => .deadlock ∈ r.roots ∧ .primitiveWait b = o
  | .unordered | .userWait => .deadlock ∈ r.roots ∧ .unordered = o
  | .lockIn proved => proved = true ∧ .ordered = o
  | .trustedEvent | .trustedOrdered => .ordered = o

-- spec: perm.root.deadlock
def check (r : Request) : Except Unit Act := do
  let a ← lower r.op
  RootPower.check ⟨a,r.roots,[]⟩

-- spec: perm.root.deadlock
theorem checked (r : Request) (a : Act) : check r = .ok a ↔ Valid r a := by
  obtain ⟨op,b⟩ := r
  cases op with
  | lockIn p =>
    cases p <;> simp [check,bind_ok,lower,RootPower.checked,RootPower.Valid,Authorized,Valid]
  | _ => simp [check,bind_ok,lower,RootPower.checked,RootPower.Valid,Authorized,Valid]

-- spec: perm.root.deadlock
def stage := Stage.ofDecision check Valid checked

-- spec: perm.root.deadlock
theorem strict (b : List Kind) : stage.check ⟨.lockIn false,b⟩ = .error () := rfl

-- spec: perm.root.deadlock
theorem order (b : List Kind) : stage.check ⟨.lockIn true,b⟩ = .ok .ordered := rfl

-- spec: perm.root.deadlock
theorem exposed (b : List Kind) (c : Bool) :
    (stage.check ⟨.wait c,b⟩ = .ok (.primitiveWait c) ↔ .deadlock ∈ b) ∧
    (stage.check ⟨.userWait,b⟩ = .ok .unordered ↔ .deadlock ∈ b) ∧
    stage.check ⟨.trustedEvent,b⟩ = .ok .ordered ∧
    stage.check ⟨.trustedOrdered,b⟩ = .ok .ordered := by
  refine ⟨?_,?_,rfl,rfl⟩ <;> rw [Stage.accepts] <;> exact and_iff_left rfl

-- spec: perm.root.deadlock
theorem hands (b : List Kind) (t : Bool) :
    stage.check ⟨.acquire t,b⟩ = .ok (.guard t) ↔ .deadlock ∈ b := by
  rw [Stage.accepts]
  exact and_iff_left rfl

end Reference.Validity.RootWait
