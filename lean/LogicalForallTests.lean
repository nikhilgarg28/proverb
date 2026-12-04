import Proverb.ProofKernel
open Proverb.ProofKernel
private def c (name : String) : Term := .constant name []
private def apps (f : Term) (xs : List Term) := xs.foldl .app f
private def eq (ty a b : Term) := apps (.constant "Eq" [1]) [ty,a,b]
private def refl (ty a : Term) := apps (.constant "Eq.refl" [1]) [ty,a]

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  -- A model is abstract even when it is the quantified carrier.
  let goal := Term.pi (.sort 1) (.pi (.bound 0) (eq (.bound 1) (.bound 0) (.bound 0)))
  let witness := Term.lam (.sort 1) (.lam (.bound 0) (refl (.bound 1) (.bound 0)))
  unless (check env {term:=witness,type:=goal}).isOk do throw (IO.userError "universal reflexivity failed")
  let typeOfGoal := Term.pi (.sort 1) (.sort 0)
  let logicalGoal := Term.lam (.sort 1) (.pi (.bound 0) (eq (.bound 1) (.bound 0) (.bound 0)))
  unless (check env {term:=logicalGoal,type:=typeOfGoal}).isOk do throw (IO.userError "universal proposition lost sort Prop")
  let invalid := Term.pi (.sort 1) (.pi (.bound 0) (.pi (.bound 1) (eq (.bound 2) (.bound 1) (.bound 0))))
  let falseWitness := Term.lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1) (refl (.bound 2) (.bound 1))))
  unless !(check env {term:=falseWitness,type:=invalid}).isOk do throw (IO.userError "different bound values became equal")
  -- Proposition-valued quantification is dependent function space; an arbitrary
  -- inhabitant of its domain is not evidence of an unrelated proposition.
  let impl := Term.pi (.sort 0) (.pi (.bound 0) (.bound 1))
  let implProof := Term.lam (.sort 0) (.lam (.bound 0) (.bound 0))
  unless (check env {term:=implProof,type:=impl}).isOk do throw (IO.userError "dependent proof-domain binder failed")
  -- Generated nested quantifiers retain every binder and reject changing
  -- a promised equality to a different quantified variable.
  for count in List.range 16 do
    let arity := count+1
    let domains := List.replicate arity (c "Nat")
    let quantified := domains.foldr Term.pi (eq (c "Nat") (.bound 0) (.bound 0))
    let proof := domains.foldr Term.lam (refl (c "Nat") (.bound 0))
    unless (check env {term:=proof,type:=quantified}).isOk do throw (IO.userError "nested universal scope failed")
    if arity>1 then
      let wrong := domains.foldr Term.pi (eq (c "Nat") (.bound 0) (.bound 1))
      unless !(check env {term:=proof,type:=wrong}).isOk do throw (IO.userError "nested quantified variables became interchangeable")
  IO.println "Universal logical binders retain carrier, scope and proposition sort"
