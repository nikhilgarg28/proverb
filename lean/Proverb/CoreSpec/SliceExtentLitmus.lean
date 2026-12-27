import Proverb.CoreSpec.Rules

/-! RFC 0176. Two interleaved chains of reborrows, newest first.
Each step preserves one component. Delete one edge at an arbitrary
depth and check that the otherwise valid release is rejected. -/
namespace Proverb.CoreSpec.SliceExtentLitmus

def check (seed : Nat) : Bool :=
  let n := 2 * (1 + seed % 16)
  let T : CTy Nat Unit := .slice .bool
  let l : Local Nat Unit :=
    { ty := .tuple [T, T]
      content := .opened [("0", T, .whole n), ("1", T, .whole (n + 1))] false }
  let edges := (List.range n).reverse.map fun i => (i + 2, i)
  let S : State Nat Unit := { extents := edges }
  let broken := { S with extents := edges.eraseIdx (seed / 16 % n) }
  heldExtents S l [0, 1] [n, n + 1] &&
    !heldExtents S l [0, 1] [n + 1, n] &&
    !heldExtents S l [0, 1] [n, n] &&
    !heldExtents broken l [0, 1] [n, n + 1]

example : check 0 = true := by decide
example : check 33 = true := by decide

def runTrials : IO Unit := do
  for _ in [:200] do
    let n ← IO.rand 0 100000
    unless check n do throw (IO.userError s!"slice release failed at {n}")

end Proverb.CoreSpec.SliceExtentLitmus
