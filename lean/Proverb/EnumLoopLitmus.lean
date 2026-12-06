import Proverb.EnumMatchLitmus
import Proverb.EnumModelLitmus
import Proverb.ProofLoopTrace

/-! The same selected-variant boundary under a real loop cutpoint. Every arm
returns here; source integration separately covers genuine backedges and breaks.
The proposed certificate uses True as the loop invariant and must prove every
actual arm. No loop goal or constructor equation is assumed by the builder. -/
namespace Proverb.EnumLoopLitmus
open Litmus
private abbrev PTerm := ProofKernel.Term
private def c (name : String) : PTerm := .constant name []
private def apps (f : PTerm) (xs : List PTerm) := xs.foldl ProofKernel.Term.app f

private def nestedPayloadEffects : Stmt :=
  .casePlace .mut (.loc "outer") (.cons "Wrapped" ["inner"] (blk [
    .casePlace .mut (.loc "inner") (.cons "Pair" ["left","right"] (blk [
      .drop (.loc "left"), .assign (.loc "left") (.use (.nat 42)),
      .release "left", .release "right"]) .nil),
    .release "inner", .cont "loop"]) .nil)

#guard (ProofLoop.carriedPlaces
  {types := [("outer", .named "Outer"), ("untouched", u32)], locals := [], resultType := u32}
  nestedPayloadEffects).toOption == some [("outer", .named "Outer")]

def sample (seed fault : Nat) : Program := Id.run do
  let p := EnumMatchLitmus.sample seed fault
  let original := p.fns.head!
  let some code := original.body | return p
  let some post := original.typedPostcondition | return p
  let loopFn := {original with body := some (.loop "restore-loop" code)}
  let result := {p with fns := loopFn :: p.fns.tail}
  let .lam input armProof := post.proof | return result
  -- Retain the candidate's claimed arm types, including forged ones. Reading
  -- the real obligation here would make the planted false premise internally
  -- inconsistent even if admission's selected-variant rule were broken.
  let .app (.app (.app (.app (.constant "And.intro" []) first) rest) _) _ := armProof | return result
  let bodyGoal := apps (c "And") [first,rest]
  let proposition := ProofKernel.Term.sort 0
  let property := apps (c "And") [.bound 0,.pi (.bound 0) (ProofLoop.shift 3 bodyGoal)]
  let handler := ProofKernel.Term.pi proposition (.pi property (.bound 2))
  let stepType := ProofKernel.Term.pi (c "True") (ProofLoop.shift 3 bodyGoal)
  let stepProof := ProofKernel.Term.lam (c "True") (ProofLoop.shift 3 armProof)
  let package := apps (c "And.intro") [c "True",stepType,c "True.intro",stepProof]
  let proof := ProofKernel.Term.lam input (.lam proposition (.lam handler (apps (.bound 0) [c "True",package])))
  return {result with fns := {loopFn with typedPostcondition := some {post with proof}} :: p.fns.tail}

def tests : List Test := [
  {name := "a loop return restores all mutable enum payloads", rule := "core.check.release",
   accept := true, prog := EnumModelLitmus.multiPayloadEdit true 42 true, run := some (.returned "42")},
  {name := "a loop return rejects a stale mutable sibling model", rule := "core.check.release",
   accept := false, prog := EnumModelLitmus.multiPayloadEdit false 7 true}
] ++ (List.range 6).flatMap fun seed => (List.range 9).map fun fault => {
  name := s!"enum loop {seed} certificate fault {fault}"
  rule := if fault == 0 then "types.logical.model.structural" else if fault == 5 || fault == 6 || fault == 7 then "core.check.case" else "logic.theory"
  accept := fault == 0,prog := sample seed fault
  run := if fault == 0 then some (.returned (toString (if seed%3 == 0 then 0 else if seed%3 == 1 then seed*11%65536 else 99))) else none}

def generated (seed : Nat) : Program × Bool :=
  if seed % 7 == 0 then
    let valid := seed % 3 != 0
    (EnumModelLitmus.multiPayloadEdit (seed % 2 == 0) (if valid then 42 else 7) true, valid)
  else (sample (seed/9+13) (seed%9),seed%9 == 0)
def generatedChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (p,expected) := generated seed
    (checkProgram p (some env)).isOk == expected
end Proverb.EnumLoopLitmus
