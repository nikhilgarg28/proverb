import Std

/-!
Structural overlap of implementation heads (G7a). Inputs contain only
ordinary type structure; the frontend removes logical index positions.
This is independent of instance application: no bounds or logical-index
agreement is established by overlap checking. Not a preservation proof.
-/
namespace Proverb.GenericHead

inductive Pattern where
  | variable (id : Nat)
  | node (declaration : String) (arguments : List Pattern)
  deriving BEq, Repr, Inhabited

mutual
-- spec: core.check.trait
def substitute (variableAt : Nat → Pattern) : Pattern → Pattern
  | .variable n => variableAt n
  | .node name children => .node name (substituteArgs variableAt children)

-- spec: core.check.trait
def substituteArgs (variableAt : Nat → Pattern) : List Pattern → List Pattern
  | [] => []
  | p :: ps => substitute variableAt p :: substituteArgs variableAt ps
end

-- spec: core.check.trait
def rename (side : Nat) := substitute (fun x => .variable (2*x + side))

-- spec: core.check.trait
def renameArgs (side : Nat) := substituteArgs (fun x => .variable (2*x + side))

mutual
-- spec: core.check.trait
def occurs (v : Nat) : Pattern → Bool
  | .variable n => v == n
  | .node _ children => occursInArgs v children

-- spec: core.check.trait
def occursInArgs (v : Nat) : List Pattern → Bool
  | [] => false
  | p :: ps => occurs v p || occursInArgs v ps
end

-- spec: core.check.trait
def replace (v : Nat) (replacement : Pattern) :=
  substitute fun x => if v == x then replacement else .variable x

-- spec: core.check.trait
def propagate (v : Nat) (t : Pattern) (eqs : List (Pattern × Pattern)) :=
  eqs.map fun e => (replace v t e.1, replace v t e.2)

/-- First-order unification with an occurs check. Eliminate a variable by
substitution through the remaining equations, independently of Rust's
binding environment implementation. No arbitrary query-depth limit. -/
partial def solve : List (Pattern × Pattern) → Bool
  | [] => true
  | (a,b) :: rest =>
    if a == b then solve rest else
    match a,b with
    | .variable v, t | t, .variable v =>
      !occurs v t && solve (propagate v t rest)
    | .node x xs, .node y ys =>
      x == y && xs.length == ys.length && solve (xs.zip ys ++ rest)

def overlap (left right : List Pattern) : Bool :=
  left.length == right.length &&
    solve ((renameArgs 0 left).zip (renameArgs 1 right))

/-- Carry observed argument patterns through the same unification. Size-change
edges use this to retain relationships revealed by a target's receiver shape,
including a caller parameter matched against `Wrap<U>`. -/
partial def solveObserved : List (Pattern × Pattern) → List Pattern → Option (List Pattern)
  | [], observed => some observed
  | (a,b) :: rest, observed =>
    if a == b then solveObserved rest observed else
    match a,b with
    | .variable v,t | t,.variable v =>
      if occurs v t then none else
      solveObserved (propagate v t rest)
        (observed.map (replace v t))
    | .node x xs,.node y ys =>
      if x != y || xs.length != ys.length then none else
      solveObserved (xs.zip ys ++ rest) observed

private def u32 : Pattern := .node "u32" []
private def bool : Pattern := .node "bool" []
private def wrap (t : Pattern) : Pattern := .node "Wrap" [t]

#guard overlap [wrap (.variable 0)] [wrap u32]
#guard !overlap [wrap bool] [wrap u32]
#guard !overlap [.node "Pair" [.variable 0, .variable 0]] [.node "Pair" [bool, u32]]
#guard overlap [.node "Pair" [.variable 0, .variable 0]] [.node "Pair" [u32, u32]]
-- The variables of the two declarations occupy separate scopes.
#guard overlap [.variable 0, u32] [bool, .variable 0]
-- Infinite trees are not ordinary type instances.
#guard !overlap [.variable 0, wrap (.variable 0)] [wrap (.variable 0), .variable 0]
-- Trait arguments, not only receiver types, distinguish applications.
#guard !overlap [.node "S" [], u32] [.node "S" [], bool]
#guard !overlap [.node "A" []] [.node "B" []]

end Proverb.GenericHead
