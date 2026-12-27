import Reference.Whenever

open Proverb.GenericHead Reference.Whenever

private def pair (a b : Pattern) := Pattern.node "Pair" [a,b]

-- An independent oracle for the diagonal provider: it covers exactly
-- the equal pairs, including when differences are hidden inside indices.
private def examples : List Pattern :=
  (.node "bool" []) :: (.node "u32" []) ::
  (List.range 8).flatMap fun i => [.variable i, .node "At" [.variable i]]

def main : IO Unit := do
  let x := Pattern.variable 0
  let y := Pattern.variable 1
  let mut missed := 0
  for a in examples do
    for b in examples do
      let region := [pair a b]
      let diagonal := covers region [] [pair x x] []
      unless diagonal == (a == b) do
        throw (IO.userError s!"diagonal provider for {repr region}")
      -- Dropping the equality check must change a verdict.
      if diagonal != covers region [] [pair x y] [] then missed := missed + 1
  unless missed == examples.length * (examples.length - 1) do
    throw (IO.userError "the off-diagonal controls did not distinguish the providers")
  IO.println s!"checked {examples.length ^ 2} pairs and {missed} off-diagonal controls"
