import Proverb.GenericHead

/-! RFC 0173. Small executable model of the two different head tests.
Inputs are already freshened, uniform heads. An index occupies a variable
position, including under a repeated ordinary type. No change to Core. -/
namespace Reference.GuardPatterns
open Proverb.GenericHead

inductive Intersection where
  | disjoint
  | unsupported
  | region (observed : List Pattern)
  deriving BEq, Inhabited

/-- Keep substitutions for every condition sharing a variable, and observe
each header's index slots separately. Slots may coincide across headers. -/
def intersect (subject candidate : Pattern) (conditions : List Pattern)
    (leftIndices rightIndices : List Nat) : Intersection := Id.run do
  let indices := fun (ns : List Nat) => ns.map Pattern.variable
  let some result := solveObserved [(subject,candidate)]
    (indices leftIndices ++ indices rightIndices ++ conditions) | return .disjoint
  let left := result.take leftIndices.length
  let rest := result.drop leftIndices.length
  let right := rest.take rightIndices.length
  if left.eraseDups != left || right.eraseDups != right then return .unsupported
  return .region (rest.drop rightIndices.length)

/-- Only the provider may be instantiated. Treat rigid variables as fresh
constants outside the constructor vocabulary. -/
partial def rigid : Pattern → Pattern
  | .variable n => .node s!"#{n}" []
  | .node k xs => .node k (xs.map rigid)

/-- The region's assumptions and the provider's requirements here are
already closed under ordinary entailment. -/
def covers (region assumptions provider requirements : List Pattern) : Bool := Id.run do
  if region.length != provider.length then return false
  let some obligations := solveObserved (provider.zip (region.map rigid)) requirements
    | return false
  return obligations.all fun p => (assumptions.map rigid).contains p

private def x := Pattern.variable 0
private def y := Pattern.variable 1
private def atIndex (i : Pattern) := Pattern.node "At" [i]
private def pair (a b : Pattern) := Pattern.node "Pair" [a,b]
private def mark (t : Pattern) := Pattern.node "Mark" [t]
private def z := Pattern.variable 2

#guard intersect (pair (atIndex x) (atIndex y)) (pair z z) [] [0,1] [] == .unsupported
#guard intersect (pair x y) (pair z z) [mark x,mark y] [] [] == .region [mark z,mark z]
#guard intersect (pair x (atIndex x)) (pair z z) [] [] [] == .disjoint
#guard covers [pair (atIndex x) (atIndex x)] [] [pair z z] []
#guard !covers [pair x y] [] [pair z z] []
#guard !covers [x] [] [z] [mark z]
#guard covers [x] [mark x] [z] [mark z]
#guard (List.range 8).all fun i => (List.range 8).all fun j =>
  covers [pair (.variable i) (.variable j)] [] [pair z z] [] == (i == j)

end Reference.GuardPatterns
