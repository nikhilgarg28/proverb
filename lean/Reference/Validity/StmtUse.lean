import Reference.Validity.DropDischarge
import Reference.Validity.Traversal

/-! One resolved control-flow alternative after expression evaluation. A bare position is a non-tail block-form statement. A semicolon discards the value using the actual cleanup calls and retains what they give. A tail passes the value to the caller of this judgment. -/
namespace Reference.Validity.StmtUse
open ScopeEnd FieldCleanup CleanupRun

-- spec: ops.statement.result
inductive Position where
  | bare | semi | tail

-- spec: ops.statement.result
inductive Value (V : Type) where
  | unit
  | data (value : V) (duty : Duty)

-- spec: ops.statement.result
inductive Flow (V : Type) where
  | exits (destination : Nat)
  | normal (result : Value V)

-- spec: ops.statement.result
structure Path (V S : Type) where
  result : Flow V
  state : S

-- spec: ops.statement.result
structure Output (V S : Type) where
  path : Path V S
  cleanup : List (Site V)

variable {V S : Type} (c : Calls V S)

-- spec: ops.statement.result values.drop.call
inductive Valid : Position → Path V S → Output V S → Prop where
  | exits : Valid pos ⟨.exits n,s⟩ ⟨⟨.exits n,s⟩,[]⟩
  | tail : Valid .tail ⟨.normal v,s⟩ ⟨⟨.normal v,s⟩,[]⟩
  | bare : Valid .bare ⟨.normal .unit,s⟩ ⟨⟨.normal .unit,s⟩,[]⟩
  | unit : Valid .semi ⟨.normal .unit,s⟩ ⟨⟨.normal .unit,s⟩,[]⟩
  | release : Plan (.whole d v) xs → Run c xs s t →
      Valid .semi ⟨.normal (.data v d),s⟩ ⟨⟨.normal .unit,t⟩,xs⟩

-- spec: ops.statement.result values.drop.call
def check : Position → Path V S → Except Unit (Output V S)
  | _, ⟨.exits n,s⟩ => .ok ⟨⟨.exits n,s⟩,[]⟩
  | .tail, ⟨.normal v,s⟩ => .ok ⟨⟨.normal v,s⟩,[]⟩
  | .bare, ⟨.normal .unit,s⟩ | .semi, ⟨.normal .unit,s⟩ => .ok ⟨⟨.normal .unit,s⟩,[]⟩
  | .bare, ⟨.normal (.data ..),_⟩ => .error ()
  | .semi, ⟨.normal (.data v d),s⟩ => do
    let out ← ((CleanupRun.pipeline c s).check (.whole d v)).mapError fun _ => ()
    .ok ⟨⟨.normal .unit,out.2⟩,out.1⟩

-- spec: ops.statement.result values.drop.call
theorem checked (p : Position) (x : Path V S) (o : Output V S) :
    check c p x = .ok o ↔ Valid c p x o := by
  constructor
  · rcases x with ⟨n|v,s⟩
    · cases p <;> intro h <;> cases h <;> exact .exits
    · cases p with
      | tail => intro h; cases h; exact .tail
      | bare => cases v <;> intro h <;> cases h; exact .bare
      | semi =>
        cases v with
        | unit => intro h; cases h; exact .unit
        | data v d =>
          rw [check,bind_ok]
          rintro ⟨⟨xs,t⟩,h,eq⟩
          cases eq
          rw [observed_ok,CleanupRun.elaborated] at h
          exact .release h.1 h.2
  · intro h
    cases h with
    | exits => cases p <;> rfl
    | release plan run =>
      rw [check,bind_ok]
      exact ⟨(_, _),(observed_ok ..).mpr ((elaborated ..).mpr ⟨plan,run⟩),rfl⟩
    | _ => rfl

-- spec: ops.statement.result values.drop.call
def stage (p : Position) := Stage.ofDecision (check c p) (Valid c p) (checked c p)

-- spec: ops.statement.result
theorem normal (x : Value V) (s : S) (o : Output V S) :
    (stage c .bare).check ⟨.normal x,s⟩ = .ok o ↔
      x = .unit ∧ o = ⟨⟨.normal .unit,s⟩,[]⟩ := by
  rw [Stage.accepts]
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .bare

-- spec: ops.statement.result
theorem forwarded (v : Value V) (s : S) :
    (stage c .tail).check ⟨.normal v,s⟩ = .ok ⟨⟨.normal v,s⟩,[]⟩ :=
  ((stage c .tail).accepts ..).mpr .tail

-- spec: ops.statement.result
theorem diverges (p : Position) (n : Nat) (s : S) :
    (stage c p).check ⟨.exits n,s⟩ = .ok ⟨⟨.exits n,s⟩,[]⟩ :=
  ((stage c p).accepts ..).mpr .exits

-- spec: ops.statement.result values.drop.call
theorem discarded (d : Duty) (v : V) (s : S) (o : Output V S) :
    (stage c .semi).check ⟨.normal (.data v d),s⟩ = .ok o ↔
      ∃ t, Plan (.whole d v) o.cleanup ∧ Run c o.cleanup s t ∧
        o.path = ⟨.normal .unit,t⟩ := by
  rw [Stage.accepts]
  constructor
  · intro h; cases h with | release a b => exact ⟨_,a,b,rfl⟩
  · cases o
    rintro ⟨t,a,b,rfl⟩
    exact .release a b

-- spec: ops.statement.result values.drop.discharges
theorem linear (v : V) (s : S) :
    (stage c .semi).check ⟨.normal (.data v .linear),s⟩ = .error () := by
  rw [Stage.errors]
  rintro ⟨_,h⟩
  cases h with
  | release a _ => exact DropDischarge.cannot_plan .linear _ a

end Reference.Validity.StmtUse
