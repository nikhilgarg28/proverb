import Reference.Validity.Stage

/-! Executing a body and opening a definition are different operations.
Names here already denote resolved logic functions. Only std can
supply built-in steps. A version stands for exact body identity. -/
namespace Reference.Validity.StrategyBody

-- spec: logic.strategy.crate
inductive Origin where
  | here | std | external (crate : Nat)
  deriving DecidableEq

-- spec: logic.strategy.crate
structure Key where
  owner : Origin
  fn : Nat
  deriving DecidableEq

-- spec: logic.strategy.crate
inductive Body where
  | defined (version : Nat)
  | absent
  deriving DecidableEq

-- spec: logic.strategy.crate
structure Catalog where
  body : Key → Body
  builtin : Nat → Bool

-- spec: logic.strategy.crate
inductive Access where
  | body (version : Nat)
  | primitive

-- spec: logic.strategy.crate
inductive Error where
  | foreign (crate fn : Nat)
  | missing (key : Key)

-- spec: logic.strategy.crate
def fetch (c : Catalog) (k : Key) : Except Error Access :=
  match k.owner with
  | .external id => .error (.foreign id k.fn)
  | _ =>
    match c.body k with
    | .defined v => .ok (.body v)
    | .absent =>
      if k.owner = .std ∧ c.builtin k.fn then .ok .primitive else .error (.missing k)

-- spec: logic.strategy.crate
def Local (k : Key) := k.owner = .here ∨ k.owner = .std

-- spec: logic.strategy.crate
def Valid (c : Catalog) (k : Key) : Access → Prop
  | .body v => Local k ∧ c.body k = .defined v
  | .primitive => k.owner = .std ∧ c.body k = .absent ∧ c.builtin k.fn = true

-- spec: logic.strategy.crate
def Rejects (c : Catalog) (k : Key) : Error → Prop
  | .foreign id fn => k.owner = .external id ∧ k.fn = fn
  | .missing key => k = key ∧ Local k ∧ c.body k = .absent ∧
      (k.owner = .std → c.builtin k.fn = false)

-- spec: logic.strategy.crate
theorem fetched (c : Catalog) (k : Key) (out : Access) : fetch c k = .ok out ↔ Valid c k out := by
  cases o : k.owner <;> cases b : c.body k <;> cases h : c.builtin k.fn <;>
    cases out <;> simp [fetch,Valid,Local,o,b,h]

-- spec: logic.strategy.crate
theorem denied (c : Catalog) (k : Key) (err : Error) : fetch c k = .error err ↔ Rejects c k err := by
  cases o : k.owner <;> cases b : c.body k <;> cases h : c.builtin k.fn <;>
    cases err <;> simp [fetch,Rejects,Local,o,b,h]

-- spec: logic.strategy.crate
def stage (c : Catalog) : Stage Key Access Error :=
  ⟨Valid c,Rejects c,fetch c,fetched c,denied c⟩

-- spec: logic.strategy.crate
structure Permissions where
  unfoldable : Key → Bool
  mayCall : Key → Bool

-- spec: logic.strategy.crate
structure Context where
  permissions : Permissions
  reads : List (Key × Nat)

-- spec: logic.strategy.crate
def record (x : Context) (k : Key) : Access → Context
  | .body v => {x with reads := (k,v) :: x.reads}
  | .primitive => x

-- spec: logic.strategy.crate
theorem recorded (x : Context) (k : Key) (v : Nat) :
    (record x k (.body v)).reads = List.cons (k,v) x.reads ∧
    (record x k .primitive).reads = x.reads := ⟨rfl,rfl⟩

-- spec: logic.strategy.crate
theorem unchanged (x : Context) (k : Key) (a : Access) :
    (record x k a).permissions = x.permissions := by cases a <;> rfl

-- spec: logic.strategy.crate
theorem never_opens (x : Context) (k : Key) (a : Access) (name : Key)
    (closed : x.permissions.unfoldable name = false) :
    (record x k a).permissions.unfoldable name = false := by rw [unchanged,closed]

end Reference.Validity.StrategyBody
