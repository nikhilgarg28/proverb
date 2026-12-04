import Lean

/- Independent source-identity flow reference. A declaration receives a vector
   of type identities. Only an unchanged parameter can carry the distinguished
   abstract Self; another nominal type, including a type containing Self, cannot.
   Calls compose these substitutions. Stored function references are separate
   from definite calls. No runtime layout or mathematical model identifies types.
   Finite saturation is bounded by the number of identity slots, not by a source
   recursion limit or specialization depth. -/
private inductive Actual where
  | parameter (index : Nat)
  | nominal
  | constructed (argument : Actual)
  deriving Inhabited

private structure Call where
  target : Nat
  arguments : Array Actual
  invoked : Bool := true
  deriving Inhabited

private structure Declaration where
  slots : Nat
  calls : Array Call
  deriving Inhabited

private def actualIsSelf (values : Array Bool) : Actual → Bool
  | .parameter i => values[i]!
  | .nominal | .constructed _ => false

private def returnsToDefault (declarations : Array Declaration) (root : Nat)
    (includeStored : Bool) : Bool := Id.run do
  let empty := declarations.map fun d => Array.replicate d.slots false
  let seed := empty.set! root ((empty[root]!).set! 0 true)
  let mut reached := empty
  let height := declarations.foldl (fun n d => n+d.slots) 0
  for _ in [:height+1] do
    let mut next := reached
    for i in [:declarations.size] do
      let values := (reached[i]!).zipWith (· || ·) seed[i]!
      for call in declarations[i]!.calls do
        if call.invoked || includeStored then
          for j in [:call.arguments.size] do
            if actualIsSelf values call.arguments[j]! then
              next := next.set! call.target ((next[call.target]!).set! j true)
    if next[root]![0]! then return true
    if next == reached then return false
    reached := next
  return false

def main : IO Unit := do
  let direct : Array Declaration := #[
    ⟨1, #[⟨1, #[.parameter 0], true⟩]⟩,
    ⟨1, #[⟨0, #[.parameter 0], true⟩]⟩]
  unless returnsToDefault direct 0 false do
    throw (IO.userError "default/helper cycle lost the original Self")
  let reordered : Array Declaration := #[
    ⟨1, #[⟨1, #[.nominal, .parameter 0], true⟩]⟩,
    ⟨2, #[⟨2, #[.parameter 1, .parameter 0], true⟩]⟩,
    ⟨2, #[⟨0, #[.parameter 0], true⟩]⟩]
  unless returnsToDefault reordered 0 false do
    throw (IO.userError "type-argument permutation lost Self")
  let other := reordered.set! 2 ⟨2, #[⟨0, #[.parameter 1], true⟩]⟩
  if returnsToDefault other 0 true then
    throw (IO.userError "another type was identified with Self")
  let constructed := direct.set! 0 ⟨1, #[⟨1, #[.constructed (.parameter 0)], true⟩]⟩
  if returnsToDefault constructed 0 true then
    throw (IO.userError "containing Self was confused with being Self")
  let stored := direct.set! 0 ⟨1, #[⟨1, #[.parameter 0], false⟩]⟩
  if returnsToDefault stored 0 false then
    throw (IO.userError "a stored function was treated as a definite call")
  unless returnsToDefault stored 0 true do
    throw (IO.userError "potential higher-order cycle disappeared")
  let mut rejected := 0
  for first in [:4] do
    for second in [:4] do
      -- Two helpers each select/permutate two parameters. Exactly two of four
      -- source masks deliver Self to the selected return parameter.
      let argument (mask i : Nat) : Actual :=
        if mask.testBit i then .parameter 0 else .nominal
      let program : Array Declaration := #[
        ⟨1, #[⟨1, #[argument first 0, argument first 1], true⟩]⟩,
        ⟨2, #[⟨2, #[.parameter (second%2), .parameter (second/2)], true⟩]⟩,
        ⟨2, #[⟨0, #[.parameter 1], true⟩]⟩]
      let expected := first.testBit (second/2)
      unless returnsToDefault program 0 false == expected do
        throw (IO.userError "composed source identity disagrees with substitution")
      if expected then rejected := rejected+1
  unless rejected == 8 do throw (IO.userError "generated identity cases changed")
  IO.println "Helper substitutions preserve Self: fixed controls and 16 generated cases"
