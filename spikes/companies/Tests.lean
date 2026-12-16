import Integration
import Context

open Proverb Companies

/-- Run Proverb's reference interpreter directly. The proof next to this
    test checks entitlement for the replacement and its surrounding loan. -/
def trace : Run (Int × Int × Int) := do
  let (.ptr a,s) ← callTrusted "alloc" [] {} | stuck "first allocation"
  let (_,s) ← callTrusted "init" [.ptr a,.int 42] s
  let (.ptr b,s) ← callTrusted "alloc" [] s | stuck "second allocation"
  let (_,s) ← callTrusted "init" [.ptr b,.int 7] s
  let (.int old,s) ← callTrusted "take" [.ptr a] s | stuck "take"
  let (_,s) ← callTrusted "init" [.ptr a,.int 73] s
  let (.int new,s) ← callTrusted "read" [.ptr a] s | stuck "reclaim"
  let (.int other,s) ← callTrusted "read" [.ptr b] s | stuck "other cell"
  let (_,s) ← callTrusted "take" [.ptr a] s
  let (_,s) ← callTrusted "free" [.ptr a] s
  match callTrusted "read" [.ptr a] s with
  | .error (.stuck _) => return (old,new,other)
  | _ => stuck "freed block readable"

def main : IO Unit := do
  let .ok (42,73,7) := trace | throw (IO.userError "bad interpreter trace")
  let i : Cell := ⟨1,0⟩
  let p : Payload := ⟨73,single i 1⟩
  let some (none,some v) := move (some p) none | throw (IO.userError "move failed")
  unless (move none none).isNone && (move (some p) (some v)).isNone &&
      (Partial.finish (none,some v)).isNone &&
      (Partial.finish (some v,some ⟨7,single ⟨1,1⟩ 1⟩)).isSome do
    throw (IO.userError "bad field ownership")
  let h : Arena.Handle := ⟨i,3⟩
  unless Arena.access i 3 .stored h && !Arena.access i 3 .onLoan h &&
      !Arena.access i 4 .stored h && !Arena.access ⟨2,0⟩ 3 .stored h do
    throw (IO.userError "bad arena access")
  IO.println "Interpreter 42 -> 73, neighbor 7, freed read stuck. Move, Partial and Arena checks passed."
