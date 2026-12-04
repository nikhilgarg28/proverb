import Proverb.ProofKernel
open Proverb.ProofKernel

/- A default's abstract evidence is not authorization for source recursion.
   This reference classifies direct calls after source identity resolution.
   Unknown descent remains unsupported until an actual decreasing witness is
   elaborated; this is not a new rejection rule for decreasing source programs. -/
private inductive Verdict where
  | ordinary | nondecreasing | needsDecrease
  deriving BEq
private def classify (owner target : Nat) (formals : List Nat)
    (arguments : Option (List Nat)) (measured : Bool := false) : Verdict :=
  if owner != target then .ordinary
  else if !measured && arguments == some formals then .nondecreasing
  else .needsDecrease
private def c (name : String) : Term := .constant name []
private def app := Term.app
private def eq (a b : Term) := app (app (app (.constant "Eq" [1]) (c "Nat")) a) b

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let impossible := Term.pi (c "Nat") (eq (.bound 0) (app (c "Nat.succ") (.bound 0)))
  -- The old template can pass the mathematical kernel as an identity on an
  -- assumed law. This cannot discharge the *source* declaration's totality.
  let template := Term.lam impossible (.bound 0)
  unless (check env {term := template, type := .pi impossible impossible}).isOk do
    throw (IO.userError "abstract law template should be a valid conditional term")
  unless classify 0 0 [11] (some [11]) == .nondecreasing do
    throw (IO.userError "unchanged self-call escaped declaration totality")
  unless classify 0 1 [11] (some [11]) == .ordinary do
    throw (IO.userError "different member became recursive")
  unless classify 0 0 [11] (some [12]) == .needsDecrease do
    throw (IO.userError "different input invented decreasing evidence")
  unless classify 0 0 [] (some []) == .nondecreasing do
    throw (IO.userError "zero-argument recursive law escaped")
  unless classify 0 0 [11] (some [11]) true == .needsDecrease do
    throw (IO.userError "measure obligation was decided without its path premises")
  for count in List.range 32 do
    let inputs := List.range count
    unless classify 4 4 inputs (some inputs) == .nondecreasing do
      throw (IO.userError "argument arity lost self-call identity")
    unless classify 4 4 inputs none == .needsDecrease do
      throw (IO.userError "higher-order self reference invented decreasing evidence")
  IO.println "Default totality distinguishes assumed law evidence from source descent"
