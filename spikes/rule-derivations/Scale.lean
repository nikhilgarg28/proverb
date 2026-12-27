import BranchSemantics
open Ground.Branch

-- Each diamond initializes one distinct managed slot on both arms. Vary
-- the number of other locals and diamonds independently. The shared suffix
-- occurs once in the syntax tree, even though there are 2^d possible paths.
def input (n d : Nat) : Block (n + 1) :=
  let ids := (List.finRange (n+1)).take (d+1)
  let piece (i : Fin (n+1)) : Block (n+1) :=
    .branch i.val (.act (.init i i.val)) (.act (.init i (i.val + 1)))
  ids.foldr (fun i p => .seq (piece i) p) (.act (.read 0))

def timeDiamond (n d : Nat) : IO Unit := do
  let p := input n d
  let k : Kinds (n+1) := fun _ => .managed
  let start ← IO.monoNanosNow
  let .ok code := (compile k).check p | throw (IO.userError "rejected")
  let mid ← IO.monoNanosNow
  let some finalState := verify k (live (empty (n+1))) code | throw (IO.userError "invalid")
  if (List.finRange (n+1)).any finalState then throw (IO.userError "live at exit")
  let done ← IO.monoNanosNow
  let ir := erase k code
  for flag in [true, false] do
    let observed := (run (fun _ => flag) (fun _ => 0) ir).2
    let expected := ((List.finRange (n+1)).take (d+1)).reverse.map fun i =>
      Event.dropped i (if flag then i.val else i.val + 1)
    unless observed == expected do throw (IO.userError "cleanup mismatch")
  IO.println s!"{n+1},{d+1},{(mid-start)/1000},{(done-mid)/1000}"
  (← IO.getStdout).flush

def main : IO Unit := do
  IO.println "slots,diamonds,checker_us,instruction_check_us"
  for (n,d) in [(1,1),(8,8),(32,8),(128,8),(128,32),(128,128)] do
    timeDiamond (n-1) (d-1)
