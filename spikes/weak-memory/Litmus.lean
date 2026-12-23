import Model
open Weak Op

def msg (rel acq : Bool) (v : UInt32 := 42) : Program :=
  [[store 0 v false, store 1 1 rel], [load 1 acq, load 0 false]]

def sb (r a : Bool) : Program :=
  [[store 0 1 r, load 1 a], [store 1 1 r, load 0 a]]

def lb (r a : Bool) : Program :=
  [[load 0 a, store 1 1 r], [load 1 a, store 0 1 r]]

def chain (middle : Op) : Program :=
  [[store 0 42 false, store 1 1 true], [middle], [load 1 true, load 0 false]]

def relay (a r : Bool) : Program :=
  [[store 0 42 false, store 1 1 true], [load 1 a, store 2 1 r], [load 2 true, load 0 false]]

def named : List (String × Program) := [
  ("mp_R_A", msg true true), ("mp_R_rlx", msg true false),
  ("mp_rlx_A", msg false true), ("mp_rlx_rlx", msg false false),
  ("sb", sb false false), ("sb_R_A", sb true true),
  ("lb", lb false false), ("lb_R_A", lb true true),
  ("read_twice", [[store 0 1 false], [load 0 false, load 0 false]]),
  ("own_write", [[store 0 1 false, load 0 false], [store 0 2 false]]),
  ("two_writers", [[store 0 1 false], [store 0 2 false],
      [load 0 false, load 0 false], [load 0 false, load 0 false]]),
  ("same_value", chain (store 1 1 false)),
  ("break_sequence", chain (store 1 2 false)),
  ("rmw_sequence", chain (xchg 1 2 false false)),
  ("relay", relay true true), ("relay_gap", relay false true),
  ("both_xchg", [[xchg 0 1 true true], [xchg 0 2 true true]]),
  ("get_lock", [[store 0 42 false, store 1 1 true],[xchg 1 2 true false, load 0 false]]),
  ("put_lock", [[store 0 42 false, xchg 1 1 false true],[load 1 true, load 0 false]]),
  ("iriw", [[store 0 1 true], [store 1 1 true], [load 0 true, load 1 true],
      [load 1 true, load 0 true]])]

-- Bounded kernel checks, including witnesses that defeat over-strong claims.
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
example : [1,0] ∉ outcomes (msg true true) false := by decide
example : [1,0] ∈ outcomes (msg true false) true := by decide
example : [1,0] ∈ outcomes (msg false true) true := by decide
example : [1,0] ∈ outcomes (msg false false) true := by decide
example : [0,0] ∈ outcomes (sb true true) true := by decide
example : [1,1] ∉ outcomes (lb false false) true := by decide
example : [1,1] ∈ outcomes (lb false false) false := by decide
example : [1,0] ∈ outcomes (chain (store 1 1 false)) true := by decide
example : [1,2,0] ∉ outcomes (chain (xchg 1 2 false false)) false := by decide
example : [2,0] ∈ outcomes (chain (store 1 2 false)) true := by decide

-- Emit one line per program. Keep the Op fields separate from generated IR
-- so another compiler can translate the same input independently.
def opDesc (op : Op) (id : Nat) : String :=
  let tag := match op with | .load .. => "L" | .store .. => "S" | .xchg .. => "X"
  s!"{tag} {op.locate} {op.value} {op.acquire.toNat} {op.release.toNat}:{op.llvm id}"

def describe (p : Program) : String :=
  String.intercalate "|" (p.map fun ts =>
    String.intercalate ";" (ts.zipIdx.map fun (op,i) => opDesc op i))

-- Seeded two-thread tests, each with two instructions. Ensure at least one read.
def varied (seed : Nat) : Program := Id.run do
  let mut s := seed
  let mut ops := #[]
  for i in [:4] do
    s := (48271 * s) % 2147483647
    let x := (s / 8) % 2
    let a := s % 2 == 1
    let r := (s / 2) % 2 == 1
    let v := i.toUInt32 + 1
    ops := ops.push (if i == 3 || s % 7 < 3 then load x a
      else if s % 7 < 6 then store x v r else xchg x v a r)
  return [ops.toList.take 2, ops.toList.drop 2]

def main : IO Unit := do
  for (name,p) in named ++ (List.range 32).map (fun i => (s!"seed{i+1}", varied (i+1))) do
    IO.println s!"{name}\t{describe p}\t{outcomes p false}\t{outcomes p true}"
