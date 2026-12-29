import Reference.Validity.StmtExamples

/-! The wildcard retains the input place. A named binding, including a name starting with an underscore, transfers its operand. A subsequent capture needs the source still present. The source and destination denote distinct whole locals. -/
namespace Reference.Validity.StmtBinding
open StmtExamples

-- spec: ops.statement.value ops.statement.result
inductive Pattern where
  | wildcard | named

-- spec: ops.statement.value ops.statement.result
structure State where
  source : Option Nat
  dest : Option Nat

-- spec: ops.statement.value ops.statement.result
def bind (copy : Bool) : Pattern → Nat → Except Unit State
  | .wildcard, x => .ok ⟨some x,none⟩
  | .named, x => .ok ⟨if copy then some x else none,some x⟩

-- spec: ops.statement.value ops.statement.result
inductive Valid : Bool → Pattern → Nat → State → Prop where
  | wildcard : Valid copyable .wildcard n ⟨some n,none⟩
  | copy : Valid true .named n ⟨some n,some n⟩
  | move : Valid false .named n ⟨none,some n⟩

-- spec: ops.statement.value ops.statement.result
theorem bound (c : Bool) (p : Pattern) (n : Nat) (o : State) :
    bind c p n = .ok o ↔ Valid c p n o := by
  constructor
  · cases p <;> cases c <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: ops.statement.value ops.statement.result
def stage (c : Bool) (p : Pattern) :=
  Stage.ofDecision (bind c p) (Valid c p) (bound c p)

-- spec: ops.statement.value ops.statement.result
def capture (s : State) : Except Unit Nat :=
  match s.source with
  | some n => .ok n
  | none => .error ()

-- spec: ops.statement.value ops.statement.result
def after (c : Bool) (p : Pattern) (n : Nat) := (stage c p).check n >>= capture

-- spec: ops.statement.value ops.statement.result types.class.copy.param
theorem named (canCopy : Bool) (n : Nat) :
    after canCopy .named n = .ok n ↔ canCopy = true := by
  cases canCopy
  · exact ⟨(fun h => by cases h),fun h => by cases h⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

-- spec: ops.statement.value ops.statement.result
theorem copied (n : Nat) : after true .named n = .ok n := rfl

-- spec: ops.statement.value ops.statement.result
theorem moved (n : Nat) :
    after false .named n = .error () ∧ after false .wildcard n = .ok n ∧
      (stage false .named).check n = .ok ⟨none,some n⟩ := ⟨rfl,rfl,rfl⟩

-- spec: ops.statement.value ops.statement.result
theorem unbounded :
    stmt .runningSemi (.param 0) [value 1 .linear] = .error () ∧
    stmt .ignore (.param 0) [value 1 .linear] = .error () := by
  exact ⟨rfl,StmtCheck.linear calls .ignore rfl _ (.head _)⟩

end Reference.Validity.StmtBinding
