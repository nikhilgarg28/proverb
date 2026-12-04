import Reference.ProofLoop
import Export

namespace ProofLoopAdapterTests
open Lean Proverb

private def checked {α : Type} (value : Except String α) : IO α := match value with
  | .ok value => pure value
  | .error why => throw (IO.userError why)
private def require (name : String) (value : Bool) : IO Unit :=
  unless value do throw (IO.userError name)

def run : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let n : ProofKernel.Term := .constant "Nat" []
  let eq (a b : ProofKernel.Term) := [n,a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
  let identity := TypedPostconditionLitmus.identity
  let f := {identity with body := some (blk [.loop "L" (blk [
    .var "temporary" (.int 32),
    .assign (.loc "temporary") (.use (.move (.loc "n"))),
    .assign (.loc "n") (.use (.move (.loc "temporary"))),.end_ "temporary",.brk "L"]),.ret (.move (.loc "n")) []])}
  let post := f.typedPostcondition.get!
  let (conditionType,goal) ← checked (Proverb.ProofLoop.obligation f post)
  let .pi domain cutpoint := goal | throw (IO.userError "missing modeled loop cutpoint")
  let predicate := ProofKernel.Term.lam n (eq (.bound 0) (.bound 1))
  let entry := [n,ProofKernel.Term.bound 0].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
  let step := ProofKernel.Term.lam n (.lam (eq (.bound 0) (.bound 1)) (.bound 0))
  let certificate ← checked (Proverb.ProofLoop.dischargeInvariant env [] [domain] cutpoint predicate entry step)
  let f := {f with typedPostcondition := some {post with proof := .lam n certificate}}
  require "the valid wire certificate also passes whole-program ownership and kernel admission"
    (checkProgram {fns := [f]} (some env)).isOk
  let raw ← checked (Json.parse (Export.fnDecl f))
  let p ← checked (Json.parse (Export.program {fns := [f]}))
  let request := Json.mkObj [("program",p),("function",raw),
    ("parameters",toJson ([] : List Json)),("bounds",toJson ([] : List Json)),("check_certificate",.bool true)]
  let result ← checked (Reference.ProofLoop.compare env request)
  require "loop wire goal retains the exact ordinary certificate proposition"
    ((result.getObjVal? "goal").toOption == some (toJson goal) &&
      (result.getObjVal? "condition_type").toOption == some (toJson conditionType))
  let traced ← checked (Reference.ProofLoop.compare env (request.setObjVal! "include_trace" (.bool true)))
  let metadata ← checked (traced.getObjVal? "trace")
  let loops ← checked (metadata.getObjValAs? (Array Json) "loops")
  let jumps ← checked (metadata.getObjValAs? (Array Json) "jumps")
  let points ← checked (metadata.getObjValAs? (Array Json) "points")
  require "loop wire metadata preserves the complete cutpoint and actual break"
    (loops.size == 1 && jumps.size == 1 && points.size > 0 &&
      (jumps[0]!.getObjValAs? String "kind").toOption == some "break" &&
      (jumps[0]!.getObjVal? "target_path").toOption == (loops[0]!.getObjVal? "path").toOption)
  require "including trace metadata cannot change the ordinary checked goal"
    ((traced.getObjVal? "goal").toOption == (result.getObjVal? "goal").toOption)
  let broken := {f with body := some (blk [.loop "L" (blk [.drop (.loc "n"),.assign (.loc "n") (.use (.nat 7)),.brk "L"]),
    .ret (.move (.loc "n")) []])}
  let brokenRaw ← checked (Json.parse (Export.fnDecl broken))
  let rejection := Reference.ProofLoop.response env (request.setObjVal! "function" brokenRaw)
  require "wire certificate checking rejects a changed actual exit value"
    ((rejection.getObjValAs? Bool "ok").toOption == some false)
  let invented := Reference.ProofLoop.response env (request.setObjVal! "assume_invariant" (.bool true))
  require "unknown metadata cannot grant a loop invariant"
    ((invented.getObjValAs? String "kind").toOption == some "unsupported")
  IO.FS.writeFile "/tmp/proverb-proof-loop-sample.jsonl" (request.compress ++ "\n")
  IO.FS.writeFile "/tmp/proverb-proof-loop-trace-sample.jsonl" ((request.setObjVal! "include_trace" (.bool true)).compress ++ "\n")
  IO.println "proof-loop JSON: exact core goal, checked certificate and forged exit rejection passed"

#eval run
end ProofLoopAdapterTests
