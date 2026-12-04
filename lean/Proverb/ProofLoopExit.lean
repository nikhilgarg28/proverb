import Proverb.ProofLoop
import Proverb.ProofJoin

/-! A separate source exit cutpoint over the ordinary loop VC. Its source
continuation is checked once under fresh exit values and explicitly carried
kept proofs. Actual breaks supply model values and checked proof arguments.
This composes into the raw VC; it never replays source proof search under
private loop-head, branch, or call premises. This module is transport only:
the pending source control traversal must enumerate every actual break edge,
and the reconstructed complete loop-body certificate must still check against
ProofLoop's actual ordinary VC. -/
namespace Proverb.ProofLoopExit
abbrev Term := ProofKernel.Term

private def apply (fn : Term) (arguments : List Term) := arguments.foldl ProofKernel.Term.app fn

structure ExitContext where
  outerDomains : List Term
  domains : List Term
  kept : ProofLoop.KeptInvariant
  values : List Term
  facts : List (Nat × Term × Term)
  deriving Inhabited

/-- Construct one source exit telescope. It contains no iteration-private
head variables or callee facts: only the original outer context, fresh current
values and the explicit exit proof signature. Source scopes and names still
must be mapped by the ordinary source control plan. -/
def context (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (outerDomains : List Term) (kept : ProofLoop.KeptInvariant) : Except String ExitContext := do
  let heads ← kept.headDomains
  unless heads.length == kept.arity do throw "proof loop exit: inconsistent state arity"
  let count := heads.length
  let values := (List.range count).map fun index => ProofKernel.Term.bound (count - 1 - index)
  let assumption := apply (kept.shift count).predicate values
  let domains := outerDomains ++ heads ++ [assumption]
  let values := (List.range count).map fun index => ProofKernel.Term.bound (count - index)
  let facts ← (kept.shift (count+1)).project env definitions domains values (.bound 0)
  return {outerDomains,domains,kept,values,facts}

structure Edge where
  domains : List Term
  /-- Images of only the original outer source telescope. -/
  outerArguments : List Term
  /-- Actual current contents at this break, in declared exit order. -/
  values : List Term
  /-- One checked current-version proof for each explicit kept template. -/
  proofs : List Term
  /-- The actual ordinary suffix VC at this break. -/
  goal : Term
  deriving Inhabited

/-- Check the source continuation once, then instantiate it at every real
break. A private guarantee can help establish an explicitly requested kept
argument; it never becomes an unrequested source fact at the exit. -/
def discharge (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (exit : ExitContext) (goal proof : Term) (edges : List Edge) : Except String (List ProofJoin.Instance) := do
  let mut incoming : List ProofJoin.Predecessor := []
  for edge in edges do
    unless edge.outerArguments.length == exit.outerDomains.length do
      throw "proof loop exit: outer substitution has the wrong arity"
    let template ← exit.kept.templates.mapM fun t => do
      return {t with family := ← ProofJoin.substitute edge.outerArguments t.family}
    let kept : ProofLoop.KeptInvariant := {
      type := ← ProofJoin.substitute edge.outerArguments exit.kept.type
      predicate := ← ProofJoin.substitute edge.outerArguments exit.kept.predicate
      templates := template,arity := exit.kept.arity}
    let evidence ← kept.establish env definitions edge.domains edge.values edge.proofs
    incoming := incoming ++ [{
      domains := edge.domains
      arguments := edge.outerArguments ++ edge.values ++ [evidence]
      goal := edge.goal}]
  ProofJoin.instantiate env definitions {domains := exit.domains,goal,proof} incoming

end Proverb.ProofLoopExit
