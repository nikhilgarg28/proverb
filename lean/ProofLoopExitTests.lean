import Proverb.ProofLoopExit

open Proverb
private def c (name : String) : ProofKernel.Term := .constant name []
private def eq (a b : ProofKernel.Term) := [c "Nat",a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def refl (a : ProofKernel.Term) := [c "Nat",a].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
private def checked {α : Type} (value : Except String α) : IO α := match value with
  | .ok value => pure value
  | .error why => throw (IO.userError why)
private def require (name : String) (value : Bool) : IO Unit :=
  unless value do throw (IO.userError name)

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let type := ProofKernel.Term.pi (c "Nat") (.sort 0)
  let kept ← checked (ProofLoop.keptInvariant env [] [] type [
    {id := 10,family := .lam (c "Nat") (eq (.bound 0) (.nat "7"))}])
  let exit ← checked (ProofLoopExit.context env [] [] kept)
  require "source exit exposes only fresh values and explicit kept proofs"
    (exit.domains.length == 2 && exit.values == [.bound 1] && exit.facts.map (·.1) == [10])
  let first : ProofLoopExit.Edge := {
    domains := [c "Nat",eq (.bound 0) (.nat "7")]
    outerArguments := [],values := [.bound 1],proofs := [.bound 0]
    goal := eq (.bound 1) (.nat "7")}
  let second : ProofLoopExit.Edge := {
    domains := [c "Bool",c "Nat",eq (.bound 0) (.nat "7"),c "True"]
    outerArguments := [],values := [.bound 2],proofs := [.bound 1]
    goal := eq (.bound 2) (.nat "7")}
  require "one source exit proof transports into different private break contexts"
    (ProofLoopExit.discharge env [] exit (eq (.bound 1) (.nat "7")) exit.facts[0]!.2.2 [first,second]).isOk
  let stale := {second with values := [.nat "8"],goal := eq (.nat "8") (.nat "7")}
  require "an exit cannot carry an older kept proof as a fact about current contents"
    (!(ProofLoopExit.discharge env [] exit (eq (.bound 1) (.nat "7")) exit.facts[0]!.2.2 [first,stale]).isOk)
  require "missing current kept evidence cannot become an exit parameter"
    (!(ProofLoopExit.discharge env [] exit (eq (.bound 1) (.nat "7")) exit.facts[0]!.2.2
      [first,{second with proofs := []}]).isOk)
  let empty ← checked (ProofLoop.keptInvariant env [] [] type [])
  let noFacts ← checked (ProofLoopExit.context env [] [] empty)
  require "a private break guarantee is not an implicit fact in the source exit context"
    (!(ProofLoopExit.discharge env [] noFacts (eq (.bound 1) (.nat "7")) (.bound 0)
      [{first with proofs := []},{second with proofs := []}]).isOk)
  require "the source continuation cannot be checked only after specializing each predecessor"
    (!(ProofLoopExit.discharge env [] noFacts (eq (.bound 1) (.nat "7")) (refl (.bound 1))
      [{domains := [],outerArguments := [],values := [.nat "7"],proofs := [],goal := eq (.nat "7") (.nat "7")}]).isOk)
  require "an exit transport cannot claim success by omitting every break obligation"
    (!(ProofLoopExit.discharge env [] noFacts (eq (.bound 1) (.bound 1)) (refl (.bound 1)) []).isOk)
  require "a reflexive source exit proof needs no private predecessor facts"
    (ProofLoopExit.discharge env [] noFacts (eq (.bound 1) (.bound 1)) (refl (.bound 1))
      [{first with proofs := [],goal := eq (.bound 1) (.bound 1)},
        {second with proofs := [],goal := eq (.bound 2) (.bound 2)}]).isOk
  IO.println "proof-loop exit: shared source telescope, explicit kept evidence and hidden/stale fact controls passed"
