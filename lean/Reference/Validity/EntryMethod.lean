import Reference.Validity.EntryValue

/-! Resolved Core calls. An instance number includes its type substitutions. Names and term classes are distinct, so two fresh result names can denote the same key. The call judgment supplies normalized type and proof classes under the proofs at the use site. -/
namespace Reference.Validity.EntryMethod
open AliasKeys PeriodChoice YieldBase

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
inductive Member where
  | enter (instanceId fn : Nat)
  | exit (instanceId fn : Nat)
  | tupleEnter | tupleExit
  | beginPeriod (period : Nat) | endPeriod (period : Nat)
  | other (fn : Nat)
  deriving DecidableEq

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
inductive Route where
  | ordinary | enter | exit | tupleEnter | tupleExit
  deriving DecidableEq

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def route : Member → Route
  | .enter .. => .enter
  | .exit .. => .exit
  | .tupleEnter => .tupleEnter
  | .tupleExit => .tupleExit
  | _ => .ordinary

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
inductive Legal : Member → Route → Prop where
  | enter : Legal (.enter i f) .enter
  | exit : Legal (.exit i f) .exit
  | tupleEnter : Legal .tupleEnter .tupleEnter
  | tupleExit : Legal .tupleExit .tupleExit
  | beginPeriod : Legal (.beginPeriod p) .ordinary
  | endPeriod : Legal (.endPeriod p) .ordinary
  | other : Legal (.other f) .ordinary

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem routed (m : Member) (r : Route) : (Except.ok (ε := Unit) (route m)) = .ok r ↔ Legal m r := by
  constructor
  · intro h; cases h; cases m <;> constructor
  · intro h; cases h <;> rfl

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def stage := Stage.ofDecision (fun m => .ok (route m)) Legal routed

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
structure Key where
  type : Nat
  term : Nat
  deriving DecidableEq

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
structure Receiver where
  name : Nat
  type : Nat
  mode : Loan
  deriving DecidableEq

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
structure Decl where
  type : Nat
  kind : Component
  enter : Nat
  exit : Nat
  ownKey : Nat
  deriving DecidableEq

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def keyType (d : Decl) : Nat := match d.kind with
  | .scope | .scopeMut => d.ownKey
  | .during p | .duringMut p => p

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
structure Pin where
  self : Receiver
  instanceId : Nat
  decl : Decl
  key : Key
  args : List AuxPins.Operand
  deriving DecidableEq

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def entry (p : Pin) : Member := .enter p.instanceId p.decl.enter
-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def exit (p : Pin) : Member := .exit p.instanceId p.decl.exit
-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def reserved (p : Pin) := p.args.filter fun x => decide (x.1.entry = 2)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem reserved_iff (p : Pin) (x : AuxPins.Operand) :
    x ∈ reserved p ↔ x ∈ p.args ∧ x.1.entry = 2 := by simp [reserved]

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def given (p : Pin) := (PeriodContract.members p.decl.kind).givenKey

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
structure Env where
  impl : Nat → Option Decl
  extras : Receiver → Nat → List AuxPins.Operand
  inside : Nat → Key → Nat
  held : Nat → Key → Nat
  body : Nat → Key → Nat
  periodHeld : Key → Nat
  copyable : Nat → Bool

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def due (e : Env) (p : Pin) :=
  if given p then e.body p.instanceId p.key else e.held p.instanceId p.key

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem forms (e : Env) (p : Pin) :
    route (entry p) = .enter ∧ route (exit p) = .exit ∧
    (given p = true → due e p = e.body p.instanceId p.key) ∧
    (given p = false → due e p = e.held p.instanceId p.key) := by
  exact ⟨rfl,rfl,fun h => by simp [due,h],fun h => by simp [due,h]⟩

-- spec: core.check.enter.key
theorem period (p : Nat) :
    stage.check (.beginPeriod p) = .ok .ordinary ∧
    stage.check (.endPeriod p) = .ok .ordinary := ⟨rfl,rfl⟩

end Reference.Validity.EntryMethod
