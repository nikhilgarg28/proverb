import Reference.Validity.RootKind

/-! The root component of an operation after selecting its actual borrowed arguments. This judgment neither chooses implicit arguments nor discharges unrelated requirements such as mutable Suspend, allocation shares at other operations or Host on direct foreign calls. -/
namespace Reference.Validity.RootPower
open RootKind

-- spec: perm.root
inductive Stop where
  | abort | exit | lowExit | fatalSignal | other

-- spec: perm.root perm.root.spawn perm.root.deadlock
inductive Act where
  | finish
  | stop (why : Stop)
  | obtain
  | giveBack (holdsBlock : Bool)
  | acquireStatic
  | start
  | guard (tryOnly : Bool)
  | unordered
  | primitiveWait (cancellable : Bool)
  | ordered
  | other (right : Kind)

-- spec: perm.root perm.root.spawn perm.root.deadlock
def demand : Act → Option Kind
  | .finish | .giveBack _ | .ordered => none
  | .stop _ => some .abort
  | .obtain => some .heap
  | .acquireStatic => some .globals
  | .start => some .spawn
  | .guard _ | .unordered | .primitiveWait _ => some .deadlock
  | .other k => some k

-- spec: perm.root perm.root.spawn perm.root.deadlock
structure Call where
  act : Act
  borrowed : List Kind
  internal : List Act

-- spec: perm.root perm.root.spawn perm.root.deadlock
def Authorized (b : List Kind) : Act → Prop
  | .finish | .ordered => True
  | .giveBack held => held = true
  | .stop _ => .abort ∈ b
  | .obtain => .heap ∈ b
  | .acquireStatic => .globals ∈ b
  | .start => .spawn ∈ b
  | .guard _ | .unordered | .primitiveWait _ => .deadlock ∈ b
  | .other k => k ∈ b

-- spec: perm.root perm.root.spawn perm.root.deadlock
def Valid (c : Call) (a : Act) := Authorized c.borrowed c.act ∧ c.act = a

-- spec: perm.root perm.root.spawn perm.root.deadlock
def test (b : List Kind) (act : Act) :=
  match demand act with
  | some k => decide (k ∈ b)
  | none => match act with
    | .giveBack holds => holds
    | _ => true

-- spec: perm.root perm.root.spawn perm.root.deadlock
theorem enough (b : List Kind) (act : Act) : test b act = true ↔ Authorized b act := by
  cases act <;> simp [test,demand,Authorized]

-- spec: perm.root perm.root.spawn perm.root.deadlock
def check (c : Call) : Except Unit Act :=
  if test c.borrowed c.act then .ok c.act else .error ()

-- spec: perm.root perm.root.spawn perm.root.deadlock
theorem checked (c : Call) (a : Act) : check c = .ok a ↔ Valid c a := by
  rw [check,guard_success,enough,Except.ok.injEq,Valid]

-- spec: perm.root perm.root.spawn perm.root.deadlock
def stage := Stage.ofDecision check Valid checked

-- spec: perm.root perm.root.spawn perm.root.deadlock
theorem exactly (c : Call) : stage.check c = .ok c.act ↔ Authorized c.borrowed c.act := by
  rw [Stage.accepts]
  exact and_iff_left rfl

-- spec: perm.root perm.root.spawn perm.root.deadlock
theorem missing (c : Call) : stage.check c = .error () ↔ ¬ Authorized c.borrowed c.act := by
  rw [Stage.errors]
  exact ⟨fun h a => h ⟨_,a,rfl⟩,fun h ⟨_,a,_⟩ => h a⟩

-- spec: perm.root
theorem host (c : Call) (work : List Act) : check {c with internal := work} = check c := rfl

-- spec: perm.root
theorem give_back (b : List Kind) (work : List Act) :
    check ⟨.giveBack true,[],work⟩ = .ok (.giveBack true) ∧
    check ⟨.giveBack false,b,work⟩ = .error () := ⟨rfl,rfl⟩

-- spec: perm.root
theorem ending (b : List Kind) (s : Stop) (work : List Act) :
    (stage.check ⟨.stop s,b,work⟩ = .ok (.stop s) ↔ .abort ∈ b) ∧
    check ⟨.finish,[],work⟩ = .ok .finish :=
  ⟨exactly _,rfl⟩

-- spec: perm.root perm.root.spawn
theorem spawn (b : List Kind) (work : List Act) :
    stage.check ⟨.start,b,work⟩ = .ok .start ↔ .spawn ∈ b := exactly _

-- spec: perm.root perm.root.deadlock
theorem deadlock (b : List Kind) (work : List Act) (option : Bool) :
    (stage.check ⟨.guard option,b,work⟩ = .ok (.guard option) ↔ .deadlock ∈ b) ∧
    (stage.check ⟨.unordered,b,work⟩ = .ok .unordered ↔ .deadlock ∈ b) ∧
    (stage.check ⟨.primitiveWait option,b,work⟩ = .ok (.primitiveWait option) ↔ .deadlock ∈ b) :=
  ⟨exactly _,exactly _,exactly _⟩

end Reference.Validity.RootPower
