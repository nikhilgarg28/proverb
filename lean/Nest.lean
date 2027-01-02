import Reference.NestedSearch

-- After building Reference.NestedSearch, run with lake env lean --run Nest.lean 1000 11.
def main (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 1000
  let seed := (args[1]?.bind String.toNat?).getD 11
  let (count,joins,multi,loops,combined,bounded) ← Reference.NestedSearch.search (← Lean.mkEmptyEnvironment) n seed
  IO.println s!"{n} tries, {count} distinct accepted, {joins} with join and branch, {multi} with two or more of each"
  IO.println s!"{loops} with loops, {combined} with another loop or join, {bounded} runs reached the bound"
