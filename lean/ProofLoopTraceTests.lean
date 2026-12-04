import Proverb.ProofLoopTrace

open Proverb
private def c (name : String) : ProofKernel.Term := .constant name []
private def eq (model a b : ProofKernel.Term) := [model,a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def require (name : String) (value : Bool) : IO Unit :=
  unless value do throw (IO.userError name)
private def checked {α : Type} (value : Except String α) : IO α := match value with
  | .ok value => pure value
  | .error why => throw (IO.userError why)

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let post : Proverb.TypedPostcondition := {
    condition := .lam (c "Bool") (.lam (c "Bool") (eq (c "Bool") (.bound 0) (c "Bool.false")))
    proof := c "True.intro"}
  let code := Stmt.caseE (.copy (.loc "flag"))
    (.cons "true" [] (blk [.assign (.loc "flag") (.use (.bool false)),.cont "L"])
      (.cons "false" [] (.brk "L") .nil))
  let f : FnDecl := {
    name := "toggle",params := [{name := "flag",mode := .val,ty := .bool}],ret := .bool
    typedPostcondition := some post,body := some (blk [.loop "L" code,.ret (.copy (.loc "flag")) []])}
  let trace ← checked (ProofLoopTrace.derive f post)
  let (_,plain) ← checked (ProofLoop.obligation f post)
  require "loop trace metadata erases to the exact independently derived goal" (trace.report.goal == plain)
  require "one loop yields actual entry/head metadata and both jump obligations"
    (trace.report.loops.length == 1 && trace.report.jumps.length == 2)
  let some backedge := trace.report.jumps.find? (·.kind == .continue_)
    | throw (IO.userError "missing traced continue")
  let some exit := trace.report.jumps.find? (·.kind == .break_)
    | throw (IO.userError "missing traced break")
  require "continue metadata carries actual mutated contents, not the head version"
    (backedge.actualValues == [c "Bool.false"])
  require "break metadata retains the current captured head value under its guard"
    (exit.actualValues == [.bound 2])
  let bodyPath : TypedPostcondition.StatementPath := [.seqLeft,.loopBody]
  let some head := trace.report.points.find? (·.boundary == {path := bodyPath,phase := .before})
    | throw (IO.userError "loop body entry point disappeared")
  require "loop head has fresh values and its actual invariant premise"
    (head.telescope.length == 4 && head.state.locals.lookup "flag" == some (some (.bound 1)) &&
      head.state.entryInputs.lookup "flag" == some (.bound 3) &&
      head.telescope[2]!.origin == .headValue [.seqLeft] "flag" .bool &&
      head.telescope[3]!.origin == .headPremise [.seqLeft] "L")
  let afterLoop := trace.report.points.filter (·.boundary == {path := [.seqLeft],phase := .after})
  require "only actual breaks reach the after-loop boundary" (afterLoop.length == 1)
  let continuing := {f with body := some (blk [.loop "L" (blk [
    .caseE (.copy (.loc "flag")) (.cons "true" [] (.assign (.loc "flag") (.use (.bool false)))
      (.cons "false" [] .skip .nil)),.cont "L"]),.ret (.copy (.loc "flag")) []])}
  let continuingTrace ← checked (ProofLoopTrace.derive continuing post)
  require "a continuing branch has one actual after boundary per predecessor"
    ((continuingTrace.report.points.filter (·.boundary == {
      path := [.seqLeft,.loopBody,.seqLeft],phase := .after})).length == 2)
  require "a loop with no break has no invented shared exit or continuation proof site"
    (!(continuingTrace.report.points.any (·.boundary == {path := [.seqLeft],phase := .after})))
  for point in trace.report.points do
    let domains := point.telescope.map (·.domain)
    require "every traced source-point goal is well scoped over its complete telescope"
      (ProofKernel.check env {
        term := domains.foldr ProofKernel.Term.lam point.goal
        type := domains.foldr ProofKernel.Term.pi (.sort 0)}).isOk
    for (name,value) in point.state.locals do
      if let some value := value then
        let some ty := point.state.types.lookup name | throw (IO.userError "trace local lost its declared type")
        let model ← checked (LogicalWitness.modelUsing point.state.models ty)
        require "every traced local has its actual runtime model type"
          (ProofKernel.check env {
            term := domains.foldr ProofKernel.Term.lam value
            type := domains.foldr ProofKernel.Term.pi model}).isOk

  let nested := {f with body := some (blk [.loop "outer" (.loop "inner" (.brk "outer")),
    .ret (.copy (.loc "flag")) []])}
  let nestedTrace ← checked (ProofLoopTrace.derive nested post)
  require "a labeled nested break retains its real outer target and does not invent an inner exit"
    (nestedTrace.report.loops.length == 2 && nestedTrace.report.jumps.length == 1 &&
      nestedTrace.report.jumps[0]!.targetPath == [.seqLeft] &&
      !(nestedTrace.report.points.any (·.boundary == {path := [.seqLeft,.loopBody],phase := .after})))
  let requested : TypedPostcondition.Boundary := {path := bodyPath,phase := .before}
  let sparse ← checked (ProofLoopTrace.derive f post [] [] [] {} [] (some [requested]))
  require "requested-boundary filtering retains complete loop/jump coverage and the exact VC"
    (sparse.report.points.length == 1 && sparse.report.points[0]!.boundary == requested &&
      sparse.report.goal == trace.report.goal && sparse.report.loops.length == 1 && sparse.report.jumps.length == 2)
  require "a requested inner-loop exit skipped by an outer break is an error, not an empty success"
    (!(ProofLoopTrace.derive nested post [] [] [] {} [] (some [
      {path := [.seqLeft,.loopBody],phase := .after}])).isOk)
  require "a requested after-return boundary cannot be invented"
    (!(ProofLoopTrace.derive f post [] [] [] {} [] (some [
      {path := [.seqRight],phase := .after}])).isOk)
  require "duplicate source point requests do not silently collapse"
    (!(ProofLoopTrace.derive f post [] [] [] {} [] (some [requested,requested])).isOk)

  let genericPost : Proverb.TypedPostcondition := {
    models := [.param "T"]
    condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1) (eq (.bound 2) (.bound 0) (.bound 1))))
    proof := c "True.intro"}
  let identity : GenericFnDecl := {parameters := [{name := "T"}],definition := {
    name := "identity",params := [{name := "x",mode := .val,ty := .param "T"}],ret := .param "T"
    typedPostcondition := some genericPost}}
  let caller : FnDecl := {
    name := "caller",params := identity.definition.params,ret := .param "T",typedPostcondition := some genericPost
    body := some (blk [.loop "L" (blk [
      .assign (.loc "x") (.instance (.function "identity" [.param "T"] []) [.val (.move (.loc "x"))] [] []),
      .brk "L"]),.ret (.move (.loc "x")) []])}
  let genericTrace ← checked (ProofLoopTrace.derive caller genericPost [] identity.parameters [identity])
  let callPath : TypedPostcondition.StatementPath := [.seqLeft,.loopBody,.seqLeft]
  let some afterCall := genericTrace.report.points.find? (·.boundary == {path := callPath,phase := .after})
    | throw (IO.userError "generic call after point disappeared")
  require "generic call result and guarantee shift the loop model without retargeting its current value"
    (afterCall.telescope.length == 7 && afterCall.state.models.lookup "T" == some (.bound 6) &&
      afterCall.state.entryInputs.lookup "x" == some (.bound 5) &&
      afterCall.state.locals.lookup "x" == some (some (.bound 1)))
  require "trace call identity preserves both the result and guarantee origin"
    (afterCall.telescope[5]!.origin == .ordinary (.callResult callPath "x" (.param "T")) &&
      afterCall.telescope[6]!.origin == .ordinary (.callGuarantee callPath))
  let noContract := {identity with definition := {identity.definition with typedPostcondition := none}}
  let uncontracted ← checked (ProofLoopTrace.derive caller genericPost [] identity.parameters [noContract])
  require "an uncontracted call keeps its exact before boundary and supplies no guarantee binder"
    (uncontracted.report.points.any (·.boundary == {path := callPath,phase := .before}) &&
      !(uncontracted.report.points.any fun point => point.telescope.any
        (·.origin == .ordinary (.callGuarantee callPath))))
  let invalid := {f with body := some (blk [.loop "L" (.cont "other"),.ret (.copy (.loc "flag")) []])}
  require "unknown jump targets cannot produce plausible-looking source metadata"
    (!(ProofLoopTrace.derive invalid post).isOk)
  IO.println "proof-loop trace: exact erasure, current snapshots, full telescopes and jump targets passed"
