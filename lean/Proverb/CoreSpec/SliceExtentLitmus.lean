import Proverb.CoreSpec.Rules

/-! RFC 0176. Plant a mismatched release after two consecutive calls.
The newer loan is deliberately listed first. No kernel assumptions
are required to test the structural check. -/
namespace Proverb.CoreSpec.SliceExtentLitmus

def check (seed : Nat) : Bool :=
  let a := seed * 6
  let T : CTy Nat Unit := .slice .bool
  let l : Local Nat Unit := { ty := .tuple [T,T], content := .opened [("0", T, .whole (a+4)), ("1", T, .whole (a+5))] false }
  let S : State Nat Unit := { extents := [(a+5,a+3), (a+4,a+2), (a+3,a+1), (a+2,a)] }
  heldExtents S l [a,a+1] [a+4,a+5] &&
    !heldExtents S l [a,a+1] [a+5,a+4] &&
    !heldExtents S l [a,a+1] [a+4,a+4] &&
    !heldExtents { S with extents := S.extents.drop 1 } l [a,a+1] [a+4,a+5]

example : check 0 = true := by decide
example : check 47 = true := by decide

def runTrials : IO Unit := do
  for _ in [:200] do
    let n ← IO.rand 0 100000
    unless check n do throw (IO.userError s!"slice release failed at {n}")

end Proverb.CoreSpec.SliceExtentLitmus

def main : IO Unit := Proverb.CoreSpec.SliceExtentLitmus.runTrials
