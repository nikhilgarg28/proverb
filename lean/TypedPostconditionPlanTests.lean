import Proverb.TypedPostconditionLitmus
import Proverb.GenericLitmus
import Proverb.Check

/-! Independent proof-site API checks. These are exact model-context and actual
kernel tests, not claims of a complete source elaboration reference. -/
open Proverb Proverb.TypedPostcondition

private def c (name : String) : LTerm := .constant name []
private def equal (ty a b : LTerm) : LTerm :=
  [ty,a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def assertThat (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)
private def checked {α : Type} (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error why => throw (IO.userError why)
private def path (i count : Nat) : StatementPath :=
  List.replicate i .seqRight ++ if i+1 < count then [.seqLeft] else []
private def pointAt (p : ObligationPlan) (path : StatementPath) (phase : PointPhase) : IO PointState := do
  let entries := p.plan.points.filter (fun (b,_) => b.path == path && b.phase == phase)
  assertThat "a boundary occurs exactly once in a straight-line plan" (entries.length == 1)
  return entries.head!.2
private def kernelAt (env : Lean.Environment) (state : PointState) (term type : LTerm) : Bool :=
  (ProofKernel.check env {
    term := state.telescope.foldr (fun b t => .lam b.domain t) term,
    type := state.telescope.foldr (fun b t => .pi b.domain t) type}).isOk

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let identity := TypedPostconditionLitmus.identity
  let post := identity.typedPostcondition.get!
  let shares := [Stmt.hold "first" .shr (.loc "n"), .hold "second" .shr (.loc "n"),
    .release "first", .release "second", .ret (.copy (.loc "n")) []]
  let reader := {identity with body := some (blk shares)}
  let sharedPlan ← checked (obligationPlan [reader] reader post)
  let sharedGoal ← checked (obligation [reader] reader post)
  assertThat "shared holds preserve the ordinary identity certificate"
    (sharedPlan.plan.erase == sharedGoal.2 && (ProofKernel.check env {term := post.proof, type := sharedGoal.2}).isOk)
  let afterFirst ← pointAt sharedPlan (path 2 shares.length) .after
  assertThat "only the released shared alias stops being readable"
    ((afterFirst.capture "n").toOption == some (.bound 0) &&
     (afterFirst.capture "second").toOption == some (.bound 0) && !(afterFirst.capture "first").isOk)
  let writes := [Stmt.hold "outer" .mut (.loc "n"), .hold "inner" .mut (.loc "outer"),
    .drop (.loc "inner"), .assign (.loc "inner") (.use (.nat 42)),
    .release "inner", .release "outer", .ret (.copy (.loc "n")) []]
  let loan := {identity with body := some (blk writes)}
  let loanPlan ← checked (obligationPlan [loan] loan post)
  let loanGoal ← checked (obligation [loan] loan post)
  assertThat "exclusive writeback agrees with the source-site plan" (loanPlan.plan.erase == loanGoal.2)
  let inside ← pointAt loanPlan (path 1 writes.length) .after
  assertThat "only the innermost holder can read the current value"
    ((inside.capture "inner").toOption == some (.bound 0) && !(inside.capture "outer").isOk && !(inside.capture "n").isOk)
  let restored ← pointAt loanPlan (path 5 writes.length) .after
  assertThat "releasing both holds restores the last written value and retires the aliases"
    ((restored.capture "n").toOption == some (.nat "42") && !(restored.capture "outer").isOk && !(restored.capture "inner").isOk)
  assertThat "the old identity guarantee fails after writing 42"
    (!(ProofKernel.check env {term := post.proof, type := loanGoal.2}).isOk)
  let code := [
    Stmt.var "saved" (.int 32),.assign (.loc "saved") (.use (.copy (.loc "n"))),
    .var "answer" (.int 32),.assign (.loc "answer") (.call "identity" [.val (.move (.loc "n"))] [] []),
    .assign (.loc "n") (.use (.nat 7)),.drop (.loc "saved"),.end_ "saved",.ret (.move (.loc "answer")) []]
  let f := {identity with name := "caller",body := some (blk code)}
  let plan ← checked (obligationPlan [identity,f] f post)
  let ordinary ← checked (obligation [identity,f] f post)
  assertThat "plan erasure retains the exact authoritative obligation" (plan.plan.erase == ordinary.2)
  assertThat "predicate type is unchanged" (plan.conditionType == ordinary.1)
  let before ← pointAt plan (path 0 code.length) .before
  assertThat "entry model is the input binder" ((before.capture "n").toOption == some (.bound 0))
  let uninitialized ← pointAt plan (path 0 code.length) .after
  assertThat "declaration does not make its value readable" (!(uninitialized.capture "saved").isOk)
  let saved ← pointAt plan (path 1 code.length) .after
  assertThat "ordinary locals capture the current model" ((saved.capture "saved").toOption == some (.bound 0))
  let call ← pointAt plan (path 3 code.length) .after
  assertThat "contracted call adds result and exact guarantee" (call.telescope.length == 3)
  assertThat "new call result is below its guarantee" ((call.capture "answer").toOption == some (.bound 1))
  assertThat "old local and entry snapshot shift through both binders"
    ((call.capture "saved").toOption == some (.bound 2) && call.entryInputs.lookup "n" == some (.bound 2))
  assertThat "fresh reads after move are unavailable" (!(call.capture "n").isOk)
  assertThat "the immutable old symbol survives the move"
    ((call.locals.find? (·.name == "n")).bind (·.value) == some (.bound 2))
  assertThat "actual guarantee inhabits its exact point telescope"
    (kernelAt env call (.bound 0) (equal (c "Nat") (.bound 1) (.bound 2)))
  assertThat "result and guarantee binders cannot be exchanged"
    (!kernelAt env call (.bound 1) (equal (c "Nat") (.bound 1) (.bound 2)))
  let replaced ← pointAt plan (path 4 code.length) .after
  assertThat "assignment restores readability with the new value"
    ((replaced.capture "n").toOption == some (.nat "7"))
  assertThat "assignment does not retarget old guarantees"
    (!kernelAt env replaced (.bound 0) (equal (c "Nat") (.bound 1) (.nat "7")))
  assertThat "earlier captures remain useful after replacement"
    (kernelAt env replaced (.bound 0) (equal (c "Nat") (.bound 1) (.bound 2)))
  let dropped ← pointAt plan (path 5 code.length) .after
  assertThat "disposed local is not capturable" (!(dropped.capture "saved").isOk)
  let ended ← pointAt plan (path 6 code.length) .after
  assertThat "ended local leaves the model-local map" (!(ended.locals.any (·.name == "saved")))
  assertThat "return has no after-boundary"
    (!(plan.plan.points.any fun (b,_) => b.path == path 7 code.length && b.phase == .after))

  let noContract := {identity with typedPostcondition := none}
  let noFacts ← checked (obligationPlan [noContract,f] f post)
  let afterPlain ← pointAt noFacts (path 3 code.length) .after
  assertThat "uncontracted call adds only one arbitrary result binder" (afterPlain.telescope.length == 2)
  assertThat "uncontracted result has its real type and position"
    ((afterPlain.capture "answer").toOption == some (.bound 0) &&
      afterPlain.telescope[1]!.domain == c "Nat")
  assertThat "uncontracted calls have no guarantee fact"
    (!(afterPlain.telescope.any fun b => match b.origin with | .callGuarantee _ => true | _ => false))
  let sharedCode := [.var "answer" (.int 32),.assign (.loc "answer") (.call "identity" [.shr (.loc "n")] [] []),
    Stmt.ret (.copy (.loc "answer")) []]
  let shared := {identity with params := [{name := "n",mode := .shr,ty := .int 32}]}
  let sharedCaller := {f with body := some (blk sharedCode)}
  let sharedPlan ← checked (obligationPlan [shared,sharedCaller] sharedCaller post)
  let afterShared ← pointAt sharedPlan (path 1 sharedCode.length) .after
  assertThat "shared call leaves the source place readable" ((afterShared.capture "n").toOption == some (.bound 2))

  let comparisonCode := [.var "less" .bool,.assign (.loc "less") (.prim "lt" (.copy (.loc "n")) (.nat 42)),
    Stmt.ret (.copy (.loc "n")) []]
  let comparison := {f with body := some (blk comparisonCode)}
  let comparisonPlan ← checked (obligationPlan [comparison] comparison post)
  let compared ← pointAt comparisonPlan (path 1 comparisonCode.length) .after
  assertThat "comparison contributes its result and operand-derived facts" (compared.telescope.length == 3)
  assertThat "comparison result has Bool model" (compared.telescope[1]!.domain == c "Bool")
  assertThat "comparison capture shifts the input through both binders"
    ((compared.capture "n").toOption == some (.bound 2) && (compared.capture "less").toOption == some (.bound 1))

  let typeModel := ProofKernel.Term.sort 1
  let genericPost : Proverb.TypedPostcondition := {
    models := [.param "T"]
    condition := .lam typeModel (.lam (.bound 0) (.lam (.bound 1)
      (equal (.bound 2) (.bound 0) (.bound 1))))
    proof := .lam typeModel (.lam (.bound 0)
      ([.bound 1,.bound 0].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])))}
  let generic : GenericFnDecl := {parameters := [{name := "T"}],definition := {
    name := "generic",params := [{name := "x",mode := .val,ty := .param "T"}],ret := .param "T",
    typedPostcondition := some genericPost,body := some (.ret (.move (.loc "x")) [])}}
  let genericCode := [Stmt.var "answer" (.param "T"),.assign (.loc "answer")
    (.instance (.function "generic" [.param "T"] []) [.val (.move (.loc "x"))] [] []),
    .ret (.move (.loc "answer")) []]
  let genericCaller := {generic.definition with name := "genericCaller",body := some (blk genericCode)}
  let requirement : TraitApplication := {name := "Marker",receiver := .param "T"}
  let declarations : Program := {traits := [{name := "Marker",logicalInterface := some (c "Nat")}]}
  let genericPlan ← checked (obligationPlan [] genericCaller genericPost generic.parameters [generic] declarations [requirement])
  let genericPoint ← pointAt genericPlan (path 1 genericCode.length) .after
  assertThat "generic model and evidence shift independently of value binders"
    (genericPoint.models.lookup "T" == some (.bound 4) && genericPoint.evidence.lookup requirement == some (.bound 3))
  assertThat "generic result's model uses the preceding telescope" (genericPoint.telescope[3]!.domain == .bound 2)
  assertThat "generic guarantee is kernel-checked in the entire exact context"
    (kernelAt env genericPoint (.bound 0) (equal (.bound 4) (.bound 1) (.bound 2)))

  let unitType : LTerm := .constant "PUnit" [1]
  let unitPost : Proverb.TypedPostcondition := {condition := .lam unitType (c "True"),proof := c "True.intro"}
  let unit : FnDecl := {name := "unit",ret := .unit,typedPostcondition := some unitPost,body := some (.ret .unit [])}
  let unitPlan ← checked (obligationPlan [unit] unit unitPost)
  assertThat "unit empty contracts use the genuine unit value"
    (unitPlan.plan.erase == .app unitPost.condition (.constant "PUnit.unit" [1]))
  assertThat "unit empty obligation is an actual kernel proposition"
    ((ProofKernel.check env {term := c "True.intro",type := unitPlan.plan.erase}).isOk)
  let scalarPost : Proverb.TypedPostcondition := {condition := .lam (c "Nat") (c "True"),proof := c "True.intro"}
  let scalar : FnDecl := {name := "scalar",ret := .int 32,body := some (.ret (.nat 42) [])}
  discard <| checked (obligationPlan [scalar] scalar scalarPost)
  let branching : FnDecl := {
    name := "branch",params := [{name := "b",mode := .val,ty := .bool}],ret := .unit
    body := some (.caseE (.copy (.loc "b")) (.cons "true" [] (.ret .unit []) (.cons "false" [] (.ret .unit []) .nil)))}
  let branchPost := {unitPost with condition := .lam (c "Bool") unitPost.condition}
  assertThat "ordinary branch obligations remain supported" ((obligation [branching] branching branchPost).isOk)
  assertThat "P1 does not expose source branch/join facts" (!(obligationPlan [branching] branching branchPost).isOk)
  let afterMove := {f with body := some (blk [Stmt.var "answer" (.int 32),
    .assign (.loc "answer") (.call "identity" [.val (.move (.loc "n"))] [] []),.ret (.copy (.loc "n")) []])}
  assertThat "plan never re-enables a fresh runtime read after move" (!(obligationPlan [identity,afterMove] afterMove post).isOk)
  let attach (program : Program) (contract : Proverb.TypedPostcondition) : Program :=
    { program with fns := program.fns.map fun f => { f with typedPostcondition := some contract } }
  let resource := GenericLitmus.tokenStepProgram .accept
  let mixed := attach resource scalarPost
  discard <| checked (checkProgram mixed (some env))
  assertThat "runtime certificates preserve token rejection"
    (!(checkProgram (attach (GenericLitmus.tokenStepProgram .missing) scalarPost) (some env)).isOk)
  let falsePost := { scalarPost with condition := .lam (c "Nat") (equal (c "Nat") (.bound 0) (.nat "43")) }
  assertThat "valid token actions do not justify an incorrect runtime result"
    (!(checkProgram (attach resource falsePost) (some env)).isOk)
  let worker := resource.fns.head!
  let some (.seq acquire (.seq validate _)) := worker.body
    | throw (IO.userError "missing resource operations in fixture")
  let loopWith (setup action : Stmt) := { worker with
    body := some (blk [setup, .loop "L" (blk [action, .brk "L"]), .ret (.nat 42) []]) }
  let mixedLoop := loopWith acquire validate
  let plainLoop := loopWith .skip .skip
  let mixedGoal ← checked (ProofLoop.obligation mixedLoop scalarPost [mixedLoop] [] [] resource)
  let plainGoal ← checked (ProofLoop.obligation plainLoop scalarPost [plainLoop] [] [] resource)
  assertThat "token actions leave the typed loop obligation unchanged" (mixedGoal == plainGoal)
  discard <| checked (checkProgram {resource with fns := [mixedLoop]} (some env))
  IO.println "Straight-line proof-site plan contexts, erasure, capture availability and kernel checks passed"
