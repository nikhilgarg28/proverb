import Reference.Validity.ScopeTupleWitness

/-! Both tuple members are built-ins with no Core body. A specialization may instead emit the checked expansion when the component types are known. At this boundary ordinary binding and ownership checking have supplied the leaf contexts and the sources available after the body. -/
namespace Reference.Validity.ScopeTupleDispatch
open ScopeTupleTree ScopeTupleCall ScopeTupleProgram ScopeTupleDebit

-- spec: gen.scope.tuple core.check.enter.tuple
inductive Form where
  | builtin (start stop : EntryMethod.Member) (enterBody exitBody : Option Nat)
  | expanded

-- spec: gen.scope.tuple core.check.enter.tuple
inductive Legal (known : Bool) : Form → Prop where
  | primitive : Legal known (.builtin .tupleEnter .tupleExit none none)
  | explicit : known = true → Legal known .expanded

-- spec: gen.scope.tuple core.check.enter.tuple
def route (known : Bool) : Form → Bool
  | .builtin .tupleEnter .tupleExit none none => true
  | .expanded => known
  | _ => false

-- spec: gen.scope.tuple core.check.enter.tuple
theorem routed (known : Bool) (f : Form) : route known f = true ↔ Legal known f := by
  constructor
  · unfold route
    split
    · exact fun _ => .primitive
    · exact .explicit
    · intro h; cases h
  · intro h; cases h with
    | primitive => rfl
    | explicit ok => exact ok

variable (ctx : Context) (post : Store) (known : Bool)

-- spec: gen.scope.tuple core.check.enter.tuple
def Valid (i : Form × List (Tree Cell)) (o : Output × Store) :=
  Legal known i.1 ∧ ScopeTupleOwned.Valid ctx post i.2 o

-- spec: gen.scope.tuple core.check.enter.tuple
def check (i : Form × List (Tree Cell)) : Except Unit (Output × Store) :=
  if route known i.1 then ScopeTupleOwned.check ctx post i.2 else .error ()

-- spec: gen.scope.tuple core.check.enter.tuple
theorem checked (i : Form × List (Tree Cell)) (o : Output × Store) :
    check ctx post known i = .ok o ↔ Valid ctx post known i o := by
  rw [check,guard_success,routed,ScopeTupleOwned.checked]; rfl

-- spec: gen.scope.tuple core.check.enter.tuple
def stage := Stage.ofDecision (check ctx post known) (Valid ctx post known) (checked ctx post known)

-- spec: gen.scope.tuple core.check.enter.tuple
theorem equivalent (ts : List (Tree Cell)) :
    (stage ctx post known).check (.builtin .tupleEnter .tupleExit none none,ts) =
    (stage ctx post true).check (.expanded,ts) := rfl

-- spec: gen.scope.tuple core.check.enter.tuple
theorem unique (ok : Valid ctx post known (a,ts) o) (ok' : Valid ctx post b (f,ts) other) :
    o = other := (ScopeTupleOwned.stage ctx post).unique ok.2 ok'.2

-- spec: gen.scope.tuple core.check.enter.tuple
theorem bodyless (ts : List (Tree Cell)) (n : Nat) :
    (stage ctx post known).check (.builtin .tupleEnter .tupleExit (some n) none,ts) = .error () ∧
    (stage ctx post known).check (.builtin .tupleEnter .tupleExit none (some n),ts) = .error () ∧
    (stage ctx post false).check (.expanded,ts) = .error () := ⟨rfl,rfl,rfl⟩

end Reference.Validity.ScopeTupleDispatch
