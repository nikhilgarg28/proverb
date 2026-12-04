import Proverb.ProofLoopSource
import Proverb.Check

open Proverb
private def c (name : String) : ProofKernel.Term := .constant name []
private def apply (fn : ProofKernel.Term) (arguments : List ProofKernel.Term) := arguments.foldl ProofKernel.Term.app fn
private def eq (model a b : ProofKernel.Term) := apply (.constant "Eq" [1]) [model,a,b]
private def refl (model value : ProofKernel.Term) := apply (.constant "Eq.refl" [1]) [model,value]
private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)
private def checked {α : Type} (value : Except String α) : IO α := match value with
  | .ok value => pure value
  | .error why => throw (IO.userError why)
private def pointAt (report : ProofLoopTrace.Report) (path : TypedPostcondition.StatementPath)
    (phase : TypedPostcondition.PointPhase) : IO ProofLoopTrace.Point := do
  let some point := report.points.find? (·.boundary == {path,phase})
    | throw (IO.userError "missing source test point")
  pure point
private def named (context : ProofLoopSource.Context) (id : Nat) : IO ProofControl.VisibleFact := do
  let some fact := context.source.facts.find? (·.origin == .named id)
    | throw (IO.userError "missing kept source proof")
  pure fact

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let parameters : List TypeParameter := [{name := "T"}]
  let post : Proverb.TypedPostcondition := {
    models := [.param "T"]
    condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1) (eq (.bound 2) (.bound 0) (.bound 1))))
    proof := .lam (.sort 1) (.lam (.bound 0) (refl (.bound 1) (.bound 0)))}
  let identity : GenericFnDecl := {parameters,definition := {
    name := "identity",params := [{name := "x",mode := .val,ty := .param "T"}],ret := .param "T"
    typedPostcondition := some post,body := some (.ret (.move (.loc "x")) [])}}
  require "the callee contract used by the source test is admitted independently"
    (ProofLoop.check env [] identity.definition post [] parameters).isOk
  let f := {identity.definition with name := "through_loop",body := some (blk [
    .loop "L" (blk [
      .var "result" (.param "T"),
      .assign (.loc "result") (.instance (.function "identity" [.param "T"] []) [.val (.move (.loc "x"))] [] []),
      .assign (.loc "x") (.use (.move (.loc "result"))),.end_ "result",
      .brk "L"]),.ret (.move (.loc "x")) []])}
  let trace ← checked (ProofLoopTrace.derive f post [] parameters [identity])
  let root ← pointAt trace.report [] .before
  let initial ← checked (ProofLoopSource.Context.initial env [] root)
  let family : ProofKernel.Term := .lam (.bound 1) (eq (.bound 2) (.bound 0) (.bound 1))
  let declared ← checked (initial.declareKept env [] 11 ["x"] family (refl (.bound 1) (.bound 0)))
  require "a kept family is checked against the actual selected model"
    (!(initial.declareKept env [] 11 ["x"] (.lam (c "Nat") (c "True")) (c "True.intro")).isOk)
  let loopEntry ← pointAt trace.report [.seqLeft] .before
  let entry ← checked (declared.advance env [] loopEntry)
  let head ← pointAt trace.report [.seqLeft,.loopBody] .before
  require "raw loop head assumptions are not ordinary straight-line source facts"
    (!(entry.advance env [] head).isOk)
  let entered ← checked (ProofLoopSource.enterHead env [] entry trace.report.loops[0]! head [11])
  let headFact ← named entered.context 11
  require "the head replaces the invariant binder without changing arbitrary model or frozen input identity"
    (entered.context.point.telescope.length == 4 &&
      entered.context.point.state.models.lookup "T" == some (.bound 3) &&
      entered.context.point.state.entryInputs.lookup "x" == some (.bound 2) &&
      entered.context.point.state.locals.lookup "x" == some (some (.bound 1)))
  require "only explicitly kept names become source head facts"
    (entered.context.source.facts.length == 1 && headFact.owner == 0)
  require "a source request cannot create an undeclared kept proof"
    (!(ProofLoopSource.enterHead env [] entry trace.report.loops[0]! head [12]).isOk)
  require "the exact invariant identity is required for specialization"
    (!(ProofLoopSource.specialize env [] head [.seqLeft] "other" entered.kept.predicate).isOk)
  require "specialization cannot replace a model-valued invariant with an ill-typed predicate"
    (!(ProofLoopSource.specialize env [] head [.seqLeft] "L" (c "True.intro")).isOk)

  let inner ← checked (entered.context.event env [] (.enter 0 1))
  let rawCall ← pointAt trace.report [.seqLeft,.loopBody,.seqRight,.seqRight,.seqRight,.seqLeft] .after
  let afterCall ← checked (ProofLoopSource.specialize env [] rawCall [.seqLeft] "L" entered.kept.predicate)
  let called ← checked (inner.advance env [] afterCall.point)
  let afterLoop ← checked (ProofLoopSource.specialize env []
    (← pointAt trace.report [.seqLeft] .after) [.seqLeft] "L" entered.kept.predicate)
  require "an actual break cannot turn private iteration facts into an ordinary shared exit context"
    (!(called.advance env [] afterLoop.point).isOk)
  require "ordinary advancement cannot jump backward from a body call to the invariant head"
    (!(called.advance env [] entered.context.point).isOk)
  let old ← named called 11
  require "a kept proof still describes the old capture after a call overwrites its place"
    (!(called.assignKept env [] 11 old.proof).isOk)
  let motive : ProofKernel.Term := .lam (.bound 5)
    (.lam (eq (.bound 6) (.bound 4) (.bound 0)) (eq (.bound 7) (.bound 3) (.bound 1)))
  let restored := apply (.constant "Eq.rec" [0,1]) [.bound 5,.bound 3,motive,.bound 0,.bound 4,old.proof]
  let repaired ← checked (called.assignKept env [] 11 restored)
  let repairedFact ← named repaired 11
  let privateFact ← checked (repaired.event env [] (.proved 20 repairedFact.type repairedFact.proof))
  let activeRewrite ← checked (privateFact.event env [] (.rewrite 21 (.bound 5) (.bound 1) (.bound 4) restored))
  let exited ← checked (activeRewrite.event env [] (.leave 1))
  let exported ← named exited 11
  require "an explicitly assigned outer kept proof survives while inner guarantees, anonymous facts and rewrites expire"
    (exited.source.facts.length == 1 && exited.source.rewrites.isEmpty && exported.owner == 0 &&
      !(exited.source.facts.any (·.origin == .runtime (.callGuarantee [.seqLeft,.loopBody,.seqRight,.seqLeft]))))
  require "exported kept evidence remains an ordinary checked proof after its private premises leave source scope"
    (ProofKernel.check env {
      term := exited.point.telescope.foldr (fun b body => .lam b.domain body) exported.proof
      type := exited.point.telescope.foldr (fun b body => .pi b.domain body)
        (eq (.bound 5) (.bound 1) (.bound 4))}).isOk
  let bodyProof := (exited.point.telescope.drop entry.point.telescope.length).foldr
    (fun b body => ProofKernel.Term.lam b.domain body) exported.proof
  let certificate ← checked (ProofLoop.dischargeInvariant env [] (entry.point.telescope.map (·.domain))
    entry.point.goal entered.kept.predicate entered.entryProof bodyProof)
  let proof := entry.point.telescope.foldr (fun b body => ProofKernel.Term.lam b.domain body) certificate
  require "source-kept specialization reconstructs an independently checked ordinary loop certificate"
    (ProofLoop.check env [] f {post with proof} [] parameters [identity]).isOk
  require "the generic source-kept certificate also passes whole-program ownership and callee admission"
    (checkProgram {genericFns := [identity,{parameters,definition := {f with typedPostcondition := some {post with proof}}}]} (some env)).isOk

  let recurring := {f with body := some (blk [.loop "L" (blk [
    .var "result" (.param "T"),
      .assign (.loc "result") (.instance (.function "identity" [.param "T"] []) [.val (.move (.loc "x"))] [] []),
      .assign (.loc "x") (.use (.move (.loc "result"))),.end_ "result",
    .cont "L"]),.ret (.move (.loc "x")) []])}
  let recurrence ← checked (ProofLoopTrace.derive recurring post [] parameters [identity])
  let root ← pointAt recurrence.report [] .before
  let initial ← checked (ProofLoopSource.Context.initial env [] root)
  let initial ← checked (initial.declareKept env [] 11 ["x"] family (refl (.bound 1) (.bound 0)))
  let entry ← checked (initial.advance env [] (← pointAt recurrence.report [.seqLeft] .before))
  let recurrenceHead ← checked (ProofLoopSource.enterHead env [] entry recurrence.report.loops[0]!
    (← pointAt recurrence.report [.seqLeft,.loopBody] .before) [11])
  let atContinue ← checked (ProofLoopSource.specialize env []
    (← pointAt recurrence.report [.seqLeft,.loopBody,.seqRight,.seqRight,.seqRight,.seqRight] .before) [.seqLeft] "L" recurrenceHead.kept.predicate)
  let continuing ← checked (recurrenceHead.context.advance env [] atContinue.point)
  let jump := recurrence.report.jumps[0]!
  require "continue must pass the stored kept value, not silently search for a replacement"
    (!(recurrenceHead.backedge env [] continuing jump).isOk)
  let old ← named continuing 11
  let restored := apply (.constant "Eq.rec" [0,1]) [.bound 5,.bound 3,motive,.bound 0,.bound 4,old.proof]
  let continuing ← checked (continuing.assignKept env [] 11 restored)
  let backedge ← checked (recurrenceHead.backedge env [] continuing jump)
  let body := (continuing.point.telescope.drop entry.point.telescope.length).foldr
    (fun binder proof => ProofKernel.Term.lam binder.domain proof) backedge
  let certificate ← checked (ProofLoop.dischargeInvariant env [] (entry.point.telescope.map (·.domain))
    entry.point.goal recurrenceHead.kept.predicate recurrenceHead.entryProof body)
  let proof := entry.point.telescope.foldr (fun binder proof => ProofKernel.Term.lam binder.domain proof) certificate
  require "an explicitly restored kept binding discharges the actual recurrence VC"
    (ProofLoop.check env [] recurring {post with proof} [] parameters [identity]).isOk
  require "the restored generic recurrence passes ordinary whole-program admission"
    (checkProgram {genericFns := [identity,{parameters,definition := {recurring with typedPostcondition := some {post with proof}}}]} (some env)).isOk
  require "a break cannot be passed off as a checked recurrence edge"
    (!(recurrenceHead.backedge env [] continuing {jump with kind := .break_}).isOk)

  let nestedScope ← checked (initial.event env [] (.enter 0 9))
  let nestedScope ← checked (nestedScope.declareKept env [] 90 ["x"] family (refl (.bound 1) (.bound 0)))
  let gone ← checked (nestedScope.event env [] (.leave 9))
  require "a nested kept declaration cannot survive by retaining only its template registry"
    (!(gone.kept.any (·.id == 90)) && gone.kept.any (·.id == 11) &&
      !(gone.assignKept env [] 90 (refl (.bound 1) (.bound 0))).isOk)

  let changed := {entry with point := {entry.point with state := {entry.point.state with entryInputs := [("x",.bound 1)]}}}
  require "loop entry metadata cannot retarget a frozen input to a neighboring model binder"
    (!(ProofLoopSource.enterHead env [] changed trace.report.loops[0]! head [11]).isOk)
  let rawGuard := {head with telescope := head.telescope ++ [{origin := .ordinary (.branchGuard [] true),domain := c "True"}]}
  require "head recovery requires exact actual binder order, without extra private assumptions"
    (!(ProofLoopSource.enterHead env [] entry trace.report.loops[0]! rawGuard [11]).isOk)
  let branchPost : Proverb.TypedPostcondition := {
    condition := .lam (c "Bool") (.lam (c "Bool") (c "True")),proof := c "True.intro"}
  let branching : FnDecl := {
    name := "joining",params := [{name := "b",mode := .val,ty := .bool}],ret := .bool
    typedPostcondition := some branchPost
    body := some (blk [.caseE (.copy (.loc "b")) (.cons "true" [] .skip (.cons "false" [] .skip .nil)),
      .ret (.copy (.loc "b")) []])}
  let branchTrace ← checked (ProofLoopTrace.derive branching branchPost)
  let branchSource ← checked (ProofLoopSource.Context.initial env [] (← pointAt branchTrace.report [] .before))
  let branchStart := branchSource
  let arm ← pointAt branchTrace.report [.seqLeft,.arm "true"] .before
  let branchSource ← checked (branchSource.advance env [] arm)
  let some afterBranch := branchTrace.report.points.find? (fun point =>
    point.boundary == {path := [.seqLeft],phase := .after} && point.telescope == arm.telescope)
    | throw (IO.userError "actual continuing branch point disappeared")
  require "an ordinary branch prefix cannot be reused as the shared post-join source context"
    (!(branchSource.advance env [] afterBranch).isOk)
  require "skipping over a complete conditional cannot hide its predecessor-specific guard"
    (!(branchStart.advance env [] afterBranch).isOk)
  IO.println "proof-loop source: checked invariant specialization, kept updates and lexical source scopes passed"
