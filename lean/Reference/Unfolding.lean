import Reference.Resolve

/-! Body access after ordinary resolution and call checking. Receiver identity
is a resolved canonical constructor, never a model or an erased layout. This
policy grants no equality: the supplied definition must separately produce a
checked pointwise equation in the proof kernel. -/
namespace Reference.Unfolding

inductive Receiver where
  | declaration (id : Nat)
  | structuralModel (id : Nat)
  | primitive (id : Nat)
  | tuple (arity : Nat)
  deriving BEq, Inhabited, Lean.ToJson, Lean.FromJson

structure Module where
  unit : Nat
  parent : Option Nat
  deriving Inhabited, Lean.ToJson, Lean.FromJson

structure Context where
  module : Nat
  receiver : Option Receiver := none
  deriving Inhabited, Lean.ToJson, Lean.FromJson

structure Request where
  modules : Array Module
  caller : Context
  owner : Context
  explicitBody : Bool
  checkedPure : Bool
  namedCall : Bool
  deriving Inhabited, Lean.ToJson, Lean.FromJson

def descendant (modules : Array Module) (ancestor child : Nat) : Bool := Id.run do
  let some root := modules[ancestor]? | return false
  let mut current := child
  for _ in [:modules.size] do
    let some node := modules[current]? | return false
    if node.unit != root.unit then return false
    if current == ancestor then return true
    let some parent := node.parent | return false
    current := parent
  return false

def permits (r : Request) : Bool :=
  r.explicitBody && r.checkedPure && r.namedCall &&
  descendant r.modules r.owner.module r.caller.module &&
  match r.owner.receiver with
  | none => true
  | some receiver => r.caller.receiver == some receiver

end Reference.Unfolding
