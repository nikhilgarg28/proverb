import Proverb.ProofKernel
open Proverb
private def c (s : String) : ProofKernel.Term := .constant s []
private def cases : List (String × List ProofKernel.Term × ProofKernel.Term × ProofKernel.Term × Bool) := [
  ("ordinary binder",[c "Nat"],.bound 0,c "Nat",true),
  ("dependent model",[.sort 1,.bound 0],.bound 0,.bound 1,true),
  ("dependent proposition",[.sort 0,.bound 0],.bound 0,.bound 1,true),
  ("unused domain is still a type",[.nat "7"],.nat "0",c "Nat",false),
  ("forward context dependency",[.bound 0],.nat "0",c "Nat",false),
  ("different innermost type",[c "Nat",c "Bool"],.bound 0,c "Nat",false),
  ("escaped binder",[c "Nat"],.bound 1,c "Nat",false),
  ("expected type must be a type",[c "Nat"],.nat "0",.nat "1",false)]
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  for (name,domains,term,type,expected) in cases do
    let result := ProofKernel.check env {
      definitions := [],term := domains.foldr ProofKernel.Term.lam term
      type := domains.foldr ProofKernel.Term.pi type}
    unless result.isOk == expected do throw (IO.userError s!"{name}: {result}")
  IO.println "proof-context: dependent telescope and malformed unused-domain controls passed"
