import Lean

-- Independent finite transitive closure. Self edges are classified separately
-- by the direct-call/descent checker; this reference identifies mutual cycles.
def hasMutual (edges : Array (Array Bool)) : Bool := Id.run do
  let n := edges.size
  let mut reachable := edges
  for k in [:n] do
    for i in [:n] do
      for j in [:n] do
        if reachable[i]![k]! && reachable[k]![j]! then
          reachable := reachable.set! i ((reachable[i]!).set! j true)
  for i in [:n] do
    for j in [:n] do
      if i != j && reachable[i]![j]! && reachable[j]![i]! then return true
  return false

inductive CycleVerdict where
  | acyclic | mutualCalls | unknownValues
  deriving BEq

def classify (references calls : Array (Array Bool)) : CycleVerdict :=
  if hasMutual calls then .mutualCalls
  else if hasMutual references then .unknownValues
  else .acyclic

def graph (mask : Nat) : Array (Array Bool) := Id.run do
  let mut result := Array.replicate 3 (Array.replicate 3 false)
  let mut edge := 0
  for i in [:3] do
    for j in [:3] do
      if i != j then
        result := result.set! i ((result[i]!).set! j (mask.testBit edge))
        edge := edge+1
  return result

def main : IO Unit := do
  let empty := Array.replicate 2 (Array.replicate 2 false)
  let cycle := #[#[false,true],#[true,false]]
  unless classify cycle empty == .unknownValues do
    throw (IO.userError "storing a function was confused with calling it")
  unless classify cycle cycle == .mutualCalls do
    throw (IO.userError "direct calls lost the mutual cycle")
  unless classify empty empty == .acyclic do
    throw (IO.userError "an acyclic default acquired a cycle")
  let mut fingerprint : UInt64 := 0
  let mut acyclic := 0
  for mask in [:64] do
    if hasMutual (graph mask) then
      fingerprint := fingerprint ||| ((1 : UInt64) <<< mask.toUInt64)
    else acyclic := acyclic+1
  unless acyclic == 25 do throw (IO.userError "unexpected three-member cycle count")
  IO.println s!"{fingerprint}: all 64 three-member dependency graphs, {acyclic} acyclic"
