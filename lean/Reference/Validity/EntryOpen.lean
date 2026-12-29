import Reference.Validity.EntryMethod

/-! Entry after ordinary argument typing. The candidate resolution includes its instantiated declaration and actual key. The evidence is the type of a checked shared argument. The prior reservations list excludes the authorizing hold itself. The runtime result is bound separately from the logical result list. -/
namespace Reference.Validity.EntryOpen
open EntryMethod AliasGuard YieldBase

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
structure Context where
  solver : SepHoles.Solver
  prior : List SepPair.Use
  bound : List Nat

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
structure Input where
  pin : Pin
  fn : Member
  keyArg : Option Key
  shared : Option Nat
  result : Nat
  names : List Nat

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
inductive Binding where
  | key (k : Key)
  | permission (type : Nat)
  | entered (instanceId : Nat) (k : Key) (self result : Nat)
  deriving DecidableEq

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
structure Output where
  pin : Pin
  value : Nat × Nat
  facts : List (Nat × Binding)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def useOf (r : Receiver) : SepPair.Use := ⟨⟨r.name,[]⟩,mode r.mode⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def returned (e : Env) (p : Pin) (v : Nat) : List Binding :=
  (if given p then [] else [.key p.key]) ++
  [.permission (due e p),.entered p.instanceId p.key p.self.name v]

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def bind (e : Env) (i : Input) : Output :=
  ⟨i.pin,(i.result,e.inside i.pin.instanceId i.pin.key),i.names.zip (returned e i.pin i.result)⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def fresh (c : Context) (r : Receiver) (i : Input) :=
  (i.result :: i.names).Nodup ∧ ∀ n ∈ i.result :: i.names, n ∉ r.name :: c.bound

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def occurs (ns : List Nat) (n : Nat) := ns.any fun m => decide (m = n)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem occurs_iff (ns : List Nat) (n : Nat) : occurs ns n = true ↔ n ∈ ns := by
  simp only [occurs,List.any_eq_true,decide_eq_true_eq,exists_eq_right]

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def unused (c : Context) (r : Receiver) (i : Input) : Bool :=
  decide (i.result :: i.names).Nodup &&
    (i.result :: i.names).all (fun n => !occurs (r.name :: c.bound) n)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem unused_iff (c : Context) (r : Receiver) (i : Input) :
    unused c r i = true ↔ fresh c r i := by
  simp only [unused,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,occurs_iff,fresh]

variable (e : Env) (r : Receiver) (c : Context)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def Authorized (i : Input) :=
  let p := i.pin
  e.impl p.instanceId = some p.decl ∧ p.self = r ∧ r.type = p.decl.type ∧
  r.mode = PeriodChoice.receiver p.decl.kind ∧ i.fn = entry p ∧
  p.key.type = keyType p.decl ∧ p.args = e.extras r p.instanceId

instance (i : Input) : Decidable (Authorized e r i) := by
  unfold Authorized; dsimp; infer_instance

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def Evidence (i : Input) :=
  (given i.pin = false ∧ i.keyArg = none ∧ i.shared = none) ∨
  (given i.pin = true ∧ i.keyArg = some i.pin.key ∧ i.shared = some (e.periodHeld i.pin.key))

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def Valid (i : Input) (o : Output) :=
  Authorized e r i ∧ Evidence e i ∧ Clear c.solver c.prior (useOf r) ∧
  fresh c r i ∧ i.names.length = (returned e i.pin i.result).length ∧ o = bind e i

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def check (i : Input) : Except Unit Output :=
  let p := i.pin
  if Authorized e r i then
    if i.keyArg = (if given p then some p.key else none) ∧
        i.shared = (if given p then some (e.periodHeld p.key) else none) then do
      let _ ← test c.solver c.prior (useOf r)
      if unused c r i ∧ i.names.length = (returned e p i.result).length then
        .ok (bind e i) else .error ()
    else .error ()
  else .error ()

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem checked (i : Input) (o : Output) :
    check e r c i = .ok o ↔ Valid e r c i o := by
  have clears : (∃ x, test c.solver c.prior (useOf r) = .ok x) ↔ Clear c.solver c.prior (useOf r) := by
    rw [← tested]; exact ⟨fun ⟨(),h⟩ => h,fun h => ⟨(),h⟩⟩
  cases h : given i.pin <;>
    simp [check,guard_success,bind_ok,Valid,Evidence,h,unused_iff,clears,and_assoc,eq_comm (a := o)]

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
def stage := Stage.ofDecision (check e r c) (Valid e r c) (checked e r c)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned
theorem all_bound (h : Valid e r c i o) :
    o.facts.map Prod.fst = i.names ∧ o.facts.map Prod.snd = returned e i.pin i.result ∧
    o.value = (i.result,e.inside i.pin.instanceId i.pin.key) := by
  obtain ⟨_,_,_,_,len,rfl⟩ := h
  simp [bind,List.map_fst_zip,List.map_snd_zip,len]

end Reference.Validity.EntryOpen
