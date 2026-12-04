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

partial def rename (side : Nat) : Pattern → Pattern
  | .variable n => .variable (2*n + side)
  | .node n xs => .node n (xs.map (rename side))

partial def occurs (v : Nat) : Pattern → Bool
  | .variable n => v == n
  | .node _ xs => xs.any (occurs v)

partial def replace (v : Nat) (replacement : Pattern) : Pattern → Pattern
  | .variable n => if v == n then replacement else .variable n
  | .node n xs => .node n (xs.map (replace v replacement))

/-- First-order unification with an occurs check. Eliminate a variable by
substitution through the remaining equations, independently of Rust's
binding environment implementation. No arbitrary query-depth limit. -/
partial def solve : List (Pattern × Pattern) → Bool
  | [] => true
  | (a,b) :: rest =>
    if a == b then solve rest else
    match a,b with
    | .variable v, t | t, .variable v =>
      !occurs v t && solve (rest.map fun (x,y) => (replace v t x, replace v t y))
    | .node x xs, .node y ys =>
      x == y && xs.length == ys.length && solve (xs.zip ys ++ rest)

def overlap (left right : List Pattern) : Bool :=
  left.length == right.length &&
    solve ((left.map (rename 0)).zip (right.map (rename 1)))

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
      solveObserved (rest.map fun (x,y) => (replace v t x,replace v t y))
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
