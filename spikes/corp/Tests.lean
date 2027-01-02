import Negative
import Total
open Native Examples Controls

/-- Executable scheduler. Each list entry counts one scheduling decision,
    even when both choices end in the same state. -/
def successors (m : Memory) : Code → List MachineState
  | .done _ | .fault => []
  | .call o k => [resume m o k]
  | .fork l r k =>
    (successors m l).map (fun s => ⟨s.mem,.fork s.threads r k⟩) ++
    (successors m r).map (fun s => ⟨s.mem,.fork l s.threads k⟩) ++
    match l,r with
    | .done x, .done y => [⟨m,k x y⟩]
    | _,_ => []

/-- Record None when a run gets stuck, runs out of fuel or leaks a cell. -/
def outcomes : Nat → MachineState → List (Option Word)
  | 0,_ => [none]
  | fuel+1,s =>
    match s.threads with
    | .done v =>
      if (List.range s.mem.next).all (fun n => (s.mem.get ⟨n⟩).isNone)
      then [some v] else [none]
    | c =>
      let next := successors s.mem c
      if next.isEmpty then [none] else next.flatMap (outcomes fuel)

def run (c : Code) := outcomes 20 ⟨initial,c⟩

def casesCAS (expected : Word) : Code :=
  .call .alloc fun p => .call (.init p .atomic 5) fun _ =>
    .call (.cas p expected 8) fun old =>
      if old = 5 then cleanup p .atomic else .fault

def test (label : String) (b : Bool) : IO Unit :=
  unless b do throw (IO.userError label)

def main : IO Unit := do
  let normal := run (readers 21)
  let atomic := run (increments 1 1)
  let bad := run lostUpdate
  IO.println s!"readers(21) {repr normal}"
  IO.println s!"increments(1,1) {repr atomic}"
  IO.println s!"non-atomic control {repr bad}"
  test "both readers" (normal == [some 42,some 42])
  test "atomic increments" (atomic == [some 2,some 2])
  test "lost update counts" (bad.length == 6 && bad.count (some 1) == 4 &&
    bad.count (some 2) == 2)
  test "wrap" (run (increments 0xffffffff 1) == [some 0,some 0])
  test "CAS match" (run (casesCAS 5) == [some 8])
  test "CAS mismatch" (run (casesCAS 6) == [some 5])
  let p : Ptr := ⟨0⟩
  let raw := initial.put p (some .vacant)
  let normalCell := raw.put p (some (.value .plain 9))
  let dead := normalCell.put p none
  test "uninitialized" (exec raw (.load p .plain)).isNone
  test "free while initialized" (exec normalCell (.free p)).isNone
  test "atomic on ordinary" (exec normalCell (.fetchAdd p 1)).isNone
  test "ordinary on atomic" (exec (raw.put p (some (.value .atomic 9))) (.load p .plain)).isNone
  test "use after free" (exec dead (.load p .plain)).isNone
  test "double free" (exec dead (.free p)).isNone
  let some (fresh,_) := exec dead .alloc | throw (IO.userError "alloc")
  test "new identity" (fresh != p)
  let neighbor := normalCell.put ⟨1⟩ (some (.value .plain 7))
  let some (_,modified) := exec neighbor (.store p .plain 12) | throw (IO.userError "write")
  test "neighbor" (modified.get ⟨1⟩ == some (.value .plain 7))
  -- Deterministic pseudo-random input pairs exercise wrapping arithmetic.
  let mut x : Word := 0x12345678
  for _ in [:200] do
    let y := 1664525 * x + 1013904223
    let sum := UInt32.ofNat (x.toNat + y.toNat)
    test "random increments" (run (increments x y) == [some sum, some sum])
    let double := UInt32.ofNat (2 * y.toNat)
    test "random readers" (run (readers y) == [some double, some double])
    x := y
  IO.println "CAS, wrap, fault controls, freshness, neighbor and 200 input pairs passed."
