import Reference.GuardPatterns
import Reference.Conditional

open Proverb.GenericHead Reference.GuardPatterns

private def pair (a b : Pattern) := Pattern.node "Pair" [a,b]

-- An independent oracle for the diagonal guard: it covers exactly
-- the equal pairs, including when differences are hidden inside indices.
private def examples : List Pattern :=
  (.node "bool" []) :: (.node "u32" []) ::
  (List.range 8).flatMap fun i => [.variable i, .node "At" [.variable i]]

open Reference.Types in
private def checkIntersections : IO Unit := do
  let w := build #[]
  let x := Ty.param 0
  let y := Ty.param 1
  let z := Ty.param 2
  let atIndex := fun t => Ty.adt "At" [t]
  let region : Conditional.Region := {sub := #[x,y,z], independent := [[0,1]]}
  let run := fun r a b => Conditional.intersect w r a b 64 (fun _ => true)
  -- The same parameters in different headers can be identified. Within
  -- one header this is an unsupported intersection, never an empty one.
  unless (run region [atIndex x,atIndex y] [z,z]).isOk == false do
    throw (IO.userError "the intersection collapsed independent indices")
  let separate := {region with independent := [[0],[1]]}
  let .ok (some r) := run separate [atIndex x,atIndex y] [z,z]
    | throw (IO.userError "indices in separate headers may coincide")
  unless r.sub[0]! == r.sub[1]! && r.sub[2]! == atIndex r.sub[0]! do
    throw (IO.userError "the shared substitution did not propagate")
  let .ok none := run separate [x,y] [y,atIndex x]
    | throw (IO.userError "the occurs check missed a cycle")
  let .error () := Conditional.intersect w region [x] [y] 0 (fun _ => true)
    | throw (IO.userError "exhaustion silently discarded a region")

def main : IO Unit := do
  checkIntersections
  let x := Pattern.variable 0
  let y := Pattern.variable 1
  let mut missed := 0
  for a in examples do
    for b in examples do
      let region := [pair a b]
      let diagonal := covers region [] [pair x x] []
      unless diagonal == (a == b) do
        throw (IO.userError s!"diagonal guard for {repr region}")
      -- Dropping the equality check must change a verdict.
      if diagonal != covers region [] [pair x y] [] then missed := missed + 1
  unless missed == examples.length * (examples.length - 1) do
    throw (IO.userError "the off-diagonal controls did not distinguish the guards")
  IO.println s!"checked {examples.length ^ 2} pairs and {missed} off-diagonal controls"
