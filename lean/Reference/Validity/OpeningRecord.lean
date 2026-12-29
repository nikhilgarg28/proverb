import Reference.Validity.NameEffect

/-! An explicit opening starts with a visible, selected, pure supply
checked in the abstract environment. The arguments are fully resolved,
including captured local versions. The application judgment covers
ordinary instantiation and its obligations. The receipt belongs to
checking, even when the enclosing proof is later erased. -/
namespace Reference.Validity.OpeningRecord
open OpeningAccess NameGrant EquationPattern StrategyEquation

-- spec: logic.unfold.dependencies logic.unfold.application
structure Request where
  id : Nat
  origin : Target
  supply : Body
  context : Context supply.arity
  args : Args supply.arity

-- spec: logic.unfold.dependencies
structure Receipt where
  id : Nat
  version : Nat
  equation : Equation

-- spec: logic.unfold.dependencies logic.unfold.application
def issue (c : Caller) (r : Request) : Except Unit Receipt :=
  if r.context.application r.args && permits c r.origin then
    .ok ⟨r.id,r.supply.version,
      ⟨fill r.args (head r.supply.arity r.id),fill r.args r.supply.rhs⟩⟩
  else .error ()

-- spec: logic.unfold.dependencies logic.unfold.application
def Valid (c : Caller) (r : Request) (o : Receipt) :=
  r.context.application r.args = true ∧ Allowed c r.origin ∧
    o.id = r.id ∧ o.version = r.supply.version ∧
    o.equation.left = fill r.args (head r.supply.arity r.id) ∧
    o.equation.right = fill r.args r.supply.rhs

-- spec: logic.unfold.dependencies logic.unfold.application
def Denied (c : Caller) (r : Request) :=
  r.context.application r.args = false ∨ ¬ Allowed c r.origin

-- spec: logic.unfold.dependencies logic.unfold.application
theorem recorded (c : Caller) (r : Request) (o : Receipt) :
    issue c r = .ok o ↔ Valid c r o := by
  rcases o with ⟨k,v,l,h⟩
  cases a : r.context.application r.args <;> cases p : permits c r.origin <;>
    simp [issue,Valid,← OpeningAccess.allowed,a,p,eq_comm]

-- spec: logic.unfold.dependencies logic.unfold.application
theorem rejected (c : Caller) (r : Request) :
    issue c r = .error () ↔ Denied c r := by
  cases a : r.context.application r.args <;> cases p : permits c r.origin <;>
    simp [issue,Denied,← OpeningAccess.allowed,a,p]

-- spec: logic.unfold.dependencies logic.unfold.application
def stage (c : Caller) : Stage Request Receipt Unit :=
  ⟨Valid c,fun r _ => Denied c r,issue c,recorded c,fun r _ => rejected c r⟩

-- spec: logic.unfold.dependencies logic.unfold.application
theorem external (c : Caller) (r : Request) (foreign : r.origin.home.unitId ≠ c.home.unitId) :
    issue c r = .error () := by simp [issue,cross_unit c r.origin foreign]

-- spec: logic.unfold.dependencies logic.unfold.application
theorem captured (c : Caller) (r : Request) (o : Receipt) (ok : Valid c r o)
    (a : Args r.supply.arity) (same : fill a (head r.supply.arity r.id) = o.equation.left) :
    a = r.args := by
  exact unique _ _ _ (full _) (same.trans ok.2.2.2.2.1)

-- spec: logic.unfold.dependencies logic.strategy.names logic.strategy.equation
theorem named (c : Caller) (origin : Target) (k : Nat) (b : Body)
    (yes : Allowed c origin) (env : NameEffect.Environment) (t : Expr)
    (i : NameEffect.Instance) (ok : NameEffect.use env (.definition k b) t = some i) :
    ∃ a, issue c ⟨k,origin,b,env (.definition k b),a⟩ = .ok ⟨k,b.version,i.equation⟩ ∧
      i.body = some (k,b.version) ∧ i.owner = k := by
  obtain ⟨⟨a,h,app,_,eq⟩,id,dep⟩ := (NameEffect.opened ..).mp ok
  exact ⟨a,(recorded ..).mpr ⟨app,yes,rfl,rfl,by rw [eq]; exact h.symm,
    by rw [eq]⟩,dep,id⟩

end Reference.Validity.OpeningRecord
