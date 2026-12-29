import Reference.Validity.SepCases

/-! Distinguish the two traversals in issues/apart-proof-order.md.
There are six true requirements. Swapping the middle two leaves
all the same propositions but changes what a fixed Core list proves. -/
namespace Reference.Validity.SepOrder
open SepPair SepPairs SepCases

-- spec: core.check.apart
def args := [item 0,item 1,item 2,item 3]

-- spec: core.check.apart
def across := pairs args

-- spec: core.check.apart
def incremental : List Pair :=
  [(item 0,item 1),(item 0,item 2),(item 1,item 2),
   (item 0,item 3),(item 1,item 3),(item 2,item 3)]

-- spec: core.check.apart
theorem reordered : List.Perm across incremental :=
  .cons _ (.cons _ (.swap ..))

-- spec: core.check.apart
theorem first :
    (SepHoles.stage solve).check across = .ok [1,2,3,6,7,11] := by rfl

-- spec: core.check.apart
theorem second :
    (SepHoles.stage solve).check incremental = .ok [1,2,6,3,7,11] := by rfl

-- spec: core.check.apart
theorem supplied :
    (SepProof.stage check [1,2,3,6,7,11]).check across = .ok () := by rfl

-- spec: core.check.apart
theorem different :
    (SepProof.stage check [1,2,3,6,7,11]).check incremental = .error (.inr ()) := by rfl

-- spec: core.check.apart
theorem missing :
    (SepProof.stage check [1,2,3,7,11]).check across = .error (.inr ()) := by rfl

-- spec: core.check.apart
theorem extra :
    (SepProof.stage check [1,2,3,6,6,7,11]).check across = .error (.inr ()) := by rfl

-- spec: core.check.apart core.check.hold
theorem held :
    (SepHoles.stage solve).check (against (item 0) [item 1,item 2,item 3]) = .ok [1,2,3] := by rfl

-- spec: core.check.apart core.check.hold
theorem repeated :
    (SepHoles.stage solve).check (against (item 2) [item 1,item 2,item 3]) =
      .error (.inl ()) := by rfl

-- spec: core.check.apart core.check.call
theorem skipped :
    (SepHoles.stage solve).check
      (pairs [{item 0 with mode := .read},{item 0 with mode := .read},item 1]) =
      .ok [1,1] := by rfl

end Reference.Validity.SepOrder
