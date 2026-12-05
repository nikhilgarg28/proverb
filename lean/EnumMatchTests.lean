import Proverb.TypedPostcondition
import Proverb.ProofControl

open Proverb
private abbrev PTerm := ProofKernel.Term
private def c (name : String) : PTerm := .constant name []
private def apps (f : PTerm) (xs : List PTerm) : PTerm := xs.foldl ProofKernel.Term.app f
private def eq (model a b : PTerm) : PTerm := apps (.constant "Eq" [1]) [model,a,b]
private def require (message : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError message)
private def get {α} : Except String α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError e)

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let p : Program := {enums := [{
    name := "Choice",copy := true,plain := true
    variants := [("Empty",[]),("One",[.int 32]),("Other",[.int 32])]}]}
  let ty := Ty.named "Choice"
  let model ← get (RuntimeModel.type p [] ty)
  let mut certificates : List (PTerm × PTerm) := []
  for (tag,payload) in [("Empty",false),("One",true),("Other",true)] do
    let domains := if payload then [c "Nat"] else []
    let constructed ← get (RuntimeModel.variantValue p [] ty tag (if payload then [.bound 0] else []))
    let premise := eq model (.bound domains.length) constructed
    certificates := certificates ++ [(
      domains.foldr ProofKernel.Term.pi (.pi premise (RuntimeModel.shift 1 premise)),
      domains.foldr ProofKernel.Term.lam (.lam premise (.bound 0)))]
  let (goal,witness) := certificates.foldr (fun (goal,proof) rest => match rest with
    | none => some (goal,proof)
    | some (rest,proofRest) => some (apps (c "And") [goal,rest],
        apps (c "And.intro") [goal,rest,proof,proofRest])) none |>.getD (c "True",c "True.intro")
  require "explicit arm witnesses check independently" (ProofKernel.check env {
    term := .lam model witness,type := .pi model goal}).isOk
  let post : Proverb.TypedPostcondition := {
    condition := .lam model (.lam model (eq model (.bound 1) (.bound 0)))
    proof := .lam model witness}
  for continuing in [false,true] do
    for fault in [0,1,2,3] do
      let arm (tag : String) (payload : Bool) : Stmt :=
        let value := RVal.enum "Choice" (if fault == 1 && tag == "One" then "Other" else tag)
          (if payload then [if fault == 2 && tag == "One" then .nat 7 else .move (.loc "n")] else [])
        if continuing then .seq (.assign (.loc "result") value) (if payload then .end_ "n" else .skip)
        else .seq (.var "result" ty) (.seq (.assign (.loc "result") value) (.ret (.move (.loc "result")) []))
      let arms := Arms.cons "Other" ["n"] (arm "Other" true)
        (.cons "Empty" [] (arm "Empty" false) (.cons "One" ["n"] (arm "One" true) .nil))
      let branch := Stmt.caseE (.move (.loc "x")) arms
      let code := if continuing then .seq (.var "result" ty) (.seq branch (.ret (.move (.loc "result")) [])) else branch
      let f : FnDecl := {
        name := "restore",params := [{name := "x",ty,mode := .val}],ret := ty,body := some code
        typedPostcondition := some {post with proof := if fault == 3 then c "True.intro" else post.proof}}
      let checked := TypedPostcondition.check env [] [f] f [] [] p
      require s!"match certificate continuing={continuing} fault={fault}: {repr checked}" (checked.isOk == (fault == 0))
      if fault == 0 then
        let plan ← get (TypedPostcondition.obligationPlan [f] f post [] [] p [] true)
        let (_,ordinary) ← get (TypedPostcondition.obligation [f] f post [] [] p)
        require "plan erases to the actual obligation" (plan.plan.erase == ordinary)
        let dispatch := if continuing then [.seqRight, .seqLeft] else []
        let entries := plan.plan.points.filter fun (b,_) => b.path == dispatch && b.phase == .before
        require "the dispatch has one boundary before any constructor facts" (entries.length == 1 &&
          entries.all fun (_,state) => !state.telescope.any fun b => match b.origin with
            | .enumGuard .. | .enumPayload .. => true | _ => false)
        if continuing then
          let returns := plan.plan.points.filter fun (boundary,_) => boundary.path == [.seqRight,.seqRight]
          require "each predecessor reaches the continuation" (returns.length > 0)
          for (_,state) in returns do
            require "payload names end at the arm" (!(state.locals.any (·.name == "n")) && !state.readable.contains "n")
  IO.println "enum match certificates: terminal/continuing arms, payload scope, wrong tags and values passed"
