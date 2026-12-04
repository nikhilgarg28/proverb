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
  let definitions : List ProofKernel.Definition := [{
    name := "model.with.dots",type := .sort 1,value := c "Nat",opaqueBody := true}]
  for (defs,term) in [
    ([],.lam (c "Nat") (.app (.app (c "Nat.add") (.bound 0)) (.nat "1"))),
    ([],.lam (.sort 1) (.lam (.bound 0) (.bound 0))),
    (definitions,.lam (c "model.with.dots") (.bound 0)),
    ([],.letE (c "Nat") (.nat "7") (.bound 0))] do
    let .ok type := ProofKernel.infer env defs term | throw (IO.userError "closed type inference failed")
    unless (ProofKernel.check env {definitions := defs,term,type}).isOk do
      throw (IO.userError "inferred type representation failed its kernel round trip")
  unless !(ProofKernel.infer env [{name := "bad",type := c "Nat",value := c "True.intro"}] (.nat "0")).isOk do
    throw (IO.userError "inference ignored an invalid unused definition")
  IO.println "proof-context: dependent telescope and malformed unused-domain controls passed"
