import Proverb.Litmus
import Proverb.RuntimeModel

namespace Proverb.EnumMatchLitmus
open Litmus
abbrev PTerm := ProofKernel.Term
private def c (name : String) : PTerm := .constant name []
private def apps (f : PTerm) (xs : List PTerm) : PTerm := xs.foldl ProofKernel.Term.app f
private def eq (model a b : PTerm) : PTerm := apps (.constant "Eq" [1]) [model,a,b]

def sample (seed fault : Nat) : Program := Id.run do
  let name := s!"Choice{seed%17}"
  let ty := Ty.named name
  let p : Program := {enums := [{
    name,copy := true,plain := true
    variants := [("Empty",[]),("One",[.int 32]),("Other",[.int 32])]}]}
  let .ok model := RuntimeModel.type p [] ty | return p
  let mut certificates : List (PTerm × PTerm) := []
  for (tag,payload) in [("Empty",false),("One",true),("Other",true)] do
    let domains := if payload then [c "Nat"] else []
    let .ok constructed := RuntimeModel.variantValue p [] ty (if fault == 8 && tag == "One" then "Other" else tag)
      (if payload then [.bound 0] else []) | return p
    let premise := eq model (.bound domains.length) constructed
    certificates := certificates ++ [(
      domains.foldr ProofKernel.Term.pi (.pi premise (RuntimeModel.shift 1 premise)),
      domains.foldr ProofKernel.Term.lam (.lam premise (.bound 0)))]
  let (_,witness) := certificates.foldr (fun (goal,proof) rest => match rest with
    | none => some (goal,proof)
    | some (rest,proofRest) => some (apps (c "And") [goal,rest],
        apps (c "And.intro") [goal,rest,proof,proofRest])) none |>.getD (c "True",c "True.intro")
  let .ok empty := RuntimeModel.variantValue p [] ty "Empty" [] | return p
  let post : Proverb.TypedPostcondition := {
    condition := .lam model (.lam model (eq model (.bound 1) (if fault == 4 then empty else .bound 0)))
    proof := if fault == 3 then c "True.intro" else .lam model witness}
  let continuing := seed%2 == 1
  let arm (tag : String) (payload : Bool) : Stmt :=
    let value := RVal.enum name (if (fault == 1 || fault == 8) && tag == "One" then "Other" else tag)
      (if payload then [if fault == 2 && tag == "One" then .nat (seed+7) else .move (.loc "n")] else [])
    if continuing then .seq (.assign (.loc "result") value) (if payload then .end_ "n" else .skip)
    else blk [.var "result" ty,.assign (.loc "result") value,.ret (mv "result") []]
  let binds := if fault == 6 then ["n","extra"] else ["n"]
  let arms := Arms.cons (if fault == 7 then "One" else "Other") ["n"] (arm "Other" true)
    (if fault == 5 then .cons "One" binds (arm "One" true) .nil else
      .cons "Empty" [] (arm "Empty" false) (.cons "One" binds (arm "One" true) .nil))
  let branch := Stmt.caseE (mv "x") arms
  let code := if continuing then blk [.var "result" ty,branch,.ret (mv "result") []] else branch
  let restore : FnDecl := {
    name := "restore",params := [{name := "x",ty,mode := .val}],ret := ty,body := some code
    typedPostcondition := some post}
  let tag := if seed%3 == 0 then "Empty" else if seed%3 == 1 then "One" else "Other"
  let main : FnDecl := {
    name := "main",ret := .int 32
    body := some (blk [letv "x" ty (.enum name tag (if tag == "Empty" then [] else [.nat (seed*11%65536)])),
      letv "y" ty (.call "restore" [.val (mv "x")] [] []),
      .caseE (mv "y") (.cons "Empty" [] (.ret (.nat 0) [])
        (.cons "One" ["n"] (.ret (mv "n") []) (.cons "Other" ["n"] (.ret (.nat 99) []) .nil)))])}
  return {p with fns := [restore,main]}

def tests : List Test := (List.range 6).flatMap fun seed => (List.range 9).map fun fault => {
  name := s!"enum match {seed} certificate fault {fault}"
  rule := if fault == 0 then "types.logical.model.structural" else if fault == 5 || fault == 6 || fault == 7 then "core.check.case" else "logic.theory"
  accept := fault == 0,prog := sample seed fault
  run := if fault == 0 then some (.returned (toString (if seed%3 == 0 then 0 else if seed%3 == 1 then seed*11%65536 else 99))) else none}

def generated (seed : Nat) : Program × Bool := (sample (seed/9+13) (seed%9),seed%9 == 0)
def generatedChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (p,expected) := generated seed
    (checkProgram p (some env)).isOk == expected
end Proverb.EnumMatchLitmus
