import Proverb.ProofControl
import Proverb.TypedPostconditionLitmus

open Proverb Proverb.TypedPostcondition Proverb.ProofControl

private def c (n : String) : LTerm := .constant n []
private def eq (a b : LTerm) : LTerm :=
  [c "Nat",a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def refl (n : LTerm) : LTerm :=
  [c "Nat",n].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
private def before (path : StatementPath) : Boundary := {path,phase := .before}
private def after (path : StatementPath) : Boundary := {path,phase := .after}
private def event (boundary : Boundary) (kind : EventKind) : Event := {boundary,kind}
private def assertThat (name : String) (value : Bool) : IO Unit :=
  unless value do throw (IO.userError name)
private def checked {α : Type} (result : Except String α) : IO α :=
  match result with | .ok value => pure value | .error why => throw (IO.userError why)
private def point (plan : ControlPlan) (id : SiteId) : IO SourcePoint := do
  let some point := plan.points.find? (·.id == id) | throw (IO.userError "missing source point")
  return point
private def factChecks (env : Lean.Environment) (point : SourcePoint) (fact : VisibleFact) : Bool :=
  (ProofKernel.check env {
    term := point.kernel.telescope.foldr (fun b t => .lam b.domain t) fact.proof
    type := point.kernel.telescope.foldr (fun b t => .pi b.domain t) fact.type}).isOk

private def conditional : FnDecl := {
  name := "conditional"
  params := [{name := "c",mode := .val,ty := .bool},{name := "n",mode := .val,ty := .int 32}]
  ret := .int 32
  typedPostcondition := some {
    condition := .lam (c "Bool") (.lam (c "Nat") (.lam (c "Nat") (eq (.bound 0) (.bound 1))))
    proof := c "True.intro"}
  body := some (.caseE (.copy (.loc "c"))
    (.cons "true" [] (blk [
      .var "answer" (.int 32),
      .assign (.loc "answer") (.call "identity" [.val (.copy (.loc "n"))] [] []),
      .ret (.move (.loc "answer")) []])
    (.cons "false" [] (.ret (.copy (.loc "n")) []) .nil))) }

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let identity := TypedPostconditionLitmus.identity
  let post := conditional.typedPostcondition.get!
  let trueReturn := [.arm "true",.seqRight,.seqRight]
  let falseReturn := [.arm "false"]
  let branchEvents := [
    event (before []) (.enter 0 1),
    event (before [.arm "true"]) (.enter 1 2),
    event (before trueReturn) (.proofSite 10),
    event (before trueReturn) (.leave 2),
    event (before trueReturn) (.leave 1),
    event (before falseReturn) (.enter 1 3),
    event (before falseReturn) (.proofSite 20),
    event (before falseReturn) (.leave 3),
    event (before falseReturn) (.leave 1)]
  let plan ← checked (derive env [identity,conditional] conditional post branchEvents)
  let authoritative ← checked (obligation [identity,conditional] conditional post)
  assertThat "control metadata retains the ordinary obligation exactly" (plan.kernel.erase == authoritative.2)
  let yes ← point plan 10
  let no ← point plan 20
  let n ← checked (yes.kernel.capture "n")
  let premise := eq n (.nat "12")
  for (written, expected) in [(some premise,none), (none,some premise), (some premise,some premise)] do
    let conditional ← checked (yes.conditionalProof env [] written expected premise (.bound 0))
    assertThat "a local conditional returns a function requiring the premise"
      (conditional == .lam premise (.bound 0))
  let pair : LTerm := .app (.app (c "And") premise) (c "True")
  let .bound i := n | throw (IO.userError "expected the captured input binder")
  let project (helper : String) := [eq (.bound (i + 1)) (.nat "12"), c "True", .bound 0].foldl ProofKernel.Term.app (c helper)
  let projected ← checked (yes.conditionalProof env [] none (some pair) premise (project "And.left"))
  assertThat "a conditional proof may pass its local hypothesis to an ordinary eliminator"
    (projected == .lam pair (project "And.left"))
  assertThat "selecting the other conjunct cannot establish the requested proposition"
    (!(yes.conditionalProof env [] none (some pair) premise (project "And.right")).isOk)
  assertThat "the hole needs an expected proposition"
    (!(yes.conditionalProof env [] none none (c "True") (c "True.intro")).isOk)
  assertThat "a logical value type cannot be assumed"
    (!(yes.conditionalProof env [] (some (c "Nat")) none (c "True") (c "True.intro")).isOk)
  assertThat "different well-formed propositions cannot be interchanged"
    (!(yes.conditionalProof env [] (some premise) (some (eq n (.nat "13"))) premise (.bound 0)).isOk)
  let samePremise := ProofKernel.Term.app (.lam (.sort 0) (.bound 0)) premise
  assertThat "the annotation can present a definitionally equal proposition"
    (yes.conditionalProof env [] (some premise) (some samePremise) premise (.bound 0)).isOk
  assertThat "a proof continuation cannot return a runtime value type"
    (!(yes.conditionalProof env [] (some premise) none (c "Nat") (.nat "42")).isOk)
  let conditionalFalse ← checked (yes.conditionalProof env [] (some (c "False")) none (c "False") (.bound 0))
  assertThat "the conditional on False does not prove False"
    (!(ProofKernel.check env {term := conditionalFalse, type := c "False"}).isOk)
  assertThat "a local hypothesis cannot prove an unrelated goal"
    (!(yes.conditionalProof env [] (some premise) none (c "False") (.bound 0)).isOk)
  assertThat "a term scoped to the larger branch telescope cannot be moved unchanged"
    (!(no.conditionalProof env [] (some premise) none premise (.bound 0)).isOk)
  assertThat "source site occurs once per terminal arm" (plan.points.length == 2)
  assertThat "call result and guarantee belong only to the actual branch telescope"
    (yes.kernel.telescope.length == 5 && no.kernel.telescope.length == 3)
  assertThat "true branch sees its guard and actual call guarantee" (yes.source.facts.length == 2)
  assertThat "false branch sees no sibling call guarantee" (no.source.facts.length == 1)
  assertThat "visible runtime facts inhabit their exact branch telescope"
    (yes.source.facts.all (factChecks env yes) && no.source.facts.all (factChecks env no))
  assertThat "true branch capture accounts for its call binders"
    ((yes.kernel.capture "n").toOption == some (.bound 3) &&
     (yes.kernel.capture "answer").toOption == some (.bound 1))
  assertThat "source scopes follow explicit ancestry" (yes.source.scopes == [0,1,2] && no.source.scopes == [0,1,3])
  assertThat "control guards and lexical callee guarantees retain separate provenance"
    (yes.source.facts[0]!.owner == 1 && yes.source.facts[1]!.owner == 2 && no.source.facts[0]!.owner == 1)
  assertThat "terminal return has no after point"
    (!(derive env [identity,conditional] conditional post [event (after trueReturn) (.proofSite 1)]).isOk)
  let captured ← checked (derive env [identity,conditional] conditional post (branchEvents ++ [
    event (before [.arm "true"]) (.boundProof 100 (eq (.bound 1) (.bound 1)) (refl (.bound 1)))]))
  let shifted ← point captured 10
  let some frozen := shifted.source.facts.find? (·.origin == .named 100)
    | throw (IO.userError "missing frozen proof binding")
  assertThat "a captured named proof shifts through later result and guarantee binders"
    (frozen.type == eq (.bound 3) (.bound 3) && factChecks env shifted frozen)

  let simple := {identity with name := "scoped",body := some (.seq (.seq .skip .skip) (.ret (.copy (.loc "n")) []))}
  let simplePost := simple.typedPostcondition.get!
  let sum := .app (.app (c "Nat.add") (.bound 0)) (.nat "0")
  let lexicalEvents := [
    event (before []) (.enter 0 1),
    event (before [.seqLeft]) (.enter 1 2),
    event (before [.seqLeft,.seqLeft]) (.boundProof 50 (eq (.bound 0) (.bound 0)) (refl (.bound 0))),
    event (before [.seqLeft,.seqLeft]) (.rewrite 60 (c "Nat") sum (.bound 0) (refl (.bound 0))),
    event (before [.seqLeft,.seqRight]) (.proofSite 30),
    event (after [.seqLeft]) (.leave 2),
    event (before [.seqRight]) (.proofSite 40),
    event (before [.seqRight]) (.leave 1)]
  let lexical ← checked (derive env [simple] simple simplePost lexicalEvents)
  let inside ← point lexical 30
  let outside ← point lexical 40
  assertThat "named proof and rewrite are available inside their lexical block"
    (inside.source.facts.length == 1 && inside.source.rewrites.length == 1)
  assertThat "named proof and rewrite expire at their lexical block end"
    (outside.source.facts.isEmpty && outside.source.rewrites.isEmpty)
  assertThat "scope bookkeeping never invents a kernel assumption"
    (inside.kernel.telescope.length == 1 && outside.kernel.telescope.length == 1)
  let outerEvents := lexicalEvents.flatMap fun e =>
    if e.kind == .enter 0 1 then [e,event e.boundary (.boundProof 90 (eq (.bound 0) (.bound 0)) (refl (.bound 0)))]
    else [e]
  let outerPlan ← checked (derive env [simple] simple simplePost outerEvents)
  let outerPoint ← point outerPlan 40
  assertThat "leaving an inner block preserves pre-existing outer facts"
    (outerPoint.source.facts.length == 1 && outerPoint.source.facts[0]!.origin == .named 90)
  assertThat "false source facts are rejected by the actual kernel"
    (!(derive env [simple] simple simplePost [event (before []) (.proved 1 (c "False") (c "True.intro"))]).isOk)
  assertThat "a well-typed model value is not a proof fact"
    (!(derive env [simple] simple simplePost [event (before []) (.proved 1 (c "Nat") (.nat "7"))]).isOk)
  assertThat "rewrites require the exact checked equation"
    (!(derive env [simple] simple simplePost [event (before [])
      (.rewrite 1 (c "Nat") (.nat "7") (.nat "8") (refl (.nat "7")))]).isOk)
  assertThat "cyclic rewrites do not enter the source comparison context"
    (!(derive env [simple] simple simplePost [event (before [])
      (.rewrite 1 (c "Nat") (.bound 0) (.bound 0) (refl (.bound 0)))]).isOk)
  assertThat "scope parent must be the current lexical frame"
    (!(derive env [simple] simple simplePost [event (before []) (.enter 42 1)]).isOk)
  assertThat "scope exits cannot skip an inner frame"
    (!(derive env [simple] simple simplePost [event (before []) (.enter 0 1),
      event (before []) (.enter 1 2),event (before []) (.leave 1)]).isOk)
  assertThat "event order at one boundary is preserved"
    (!(derive env [simple] simple simplePost [event (before []) (.leave 1),event (before []) (.enter 0 1)]).isOk)
  assertThat "one source proof node cannot be mapped twice"
    (!(derive env [simple] simple simplePost [event (before []) (.proofSite 1),event (before [.seqLeft]) (.proofSite 1)]).isOk)

  let early := {conditional with body := some (.seq
    (.caseE (.copy (.loc "c")) (.cons "true" [] (.ret (.copy (.loc "n")) [])
      (.cons "false" [] .skip .nil)))
    (.ret (.copy (.loc "n")) []))}
  let earlyPlan ← checked (derive env [early] early post [
    event (before []) (.enter 0 1),
    event (before [.seqLeft,.arm "false"]) (.enter 1 2),
    event (after [.seqLeft,.arm "false"]) (.leave 2),
    event (before [.seqRight]) (.proofSite 70)])
  let survivor ← point earlyPlan 70
  assertThat "only the continuing predecessor reaches an early-return continuation"
    (earlyPlan.points.length == 1 && survivor.source.facts.length == 1 && survivor.source.facts[0]!.owner == 1)
  let nestedGuard := {conditional with body := some (.seq (.seq
    (.caseE (.copy (.loc "c")) (.cons "true" [] (.ret (.copy (.loc "n")) [])
      (.cons "false" [] .skip .nil))) .skip)
    (.ret (.copy (.loc "n")) []))}
  let nestedEvents := [event (before []) (.enter 0 1),event (before [.seqLeft]) (.enter 1 2),
    event (after [.seqLeft]) (.leave 2),event (before [.seqRight]) (.proofSite 71)]
  let nestedGuardPlan ← checked (derive env [nestedGuard] nestedGuard post nestedEvents)
  let nestedSurvivor ← point nestedGuardPlan 71
  assertThat "a dominating guard survives the enclosing source block"
    (nestedSurvivor.source.facts.length == 1 && nestedSurvivor.source.facts[0]!.owner == 1)
  let changedGuard := {nestedGuard with body := some (blk [
    .seq (.caseE (.copy (.loc "c")) (.cons "true" [] (.ret (.copy (.loc "n")) [])
      (.cons "false" [] .skip .nil))) .skip,
    .assign (.loc "c") (.use (.bool true)),.ret (.copy (.loc "n")) []])}
  let changedEvents := nestedEvents.map fun e =>
    if e.kind == .proofSite 71 then {e with boundary := before [.seqRight,.seqRight]} else e
  let changedPlan ← checked (derive env [changedGuard] changedGuard post changedEvents)
  let changedPoint ← point changedPlan 71
  let currentBool := (changedPoint.kernel.capture "c").toOption.get!
  let incorrectType := [c "Bool",currentBool,c "Bool.false"].foldl ProofKernel.Term.app (.constant "Eq" [1])
  assertThat "a preserved guard never retargets to a later assigned condition"
    (!factChecks env changedPoint {changedPoint.source.facts[0]! with type := incorrectType})
  let joining := {early with body := some (.seq
    (.caseE (.copy (.loc "c")) (.cons "true" [] .skip (.cons "false" [] .skip .nil)))
    (.ret (.copy (.loc "n")) []))}
  assertThat "multiple predecessor source checking is not replaced by per-branch replay"
    (!(derive env [joining] joining post [event (before [.seqRight]) (.proofSite 70)]).isOk)
  let looping := {simple with body := some (.loop "again" (.cont "again"))}
  assertThat "unimplemented loop certificates fail explicitly"
    (!(derive env [looping] looping simplePost []).isOk)

  -- Accepted owner decision: anonymous facts end at the source block; a
  -- deliberately exported proof value remains in its destination scope.
  let anonymous := lexicalEvents.map fun e => match e.kind with
    | .boundProof id type proof => {e with kind := .proved id type proof}
    | _ => e
  let anonymousPlan ← checked (derive env [simple] simple simplePost anonymous)
  let anonymousOutside ← point anonymousPlan 40
  assertThat "anonymous facts do not leak from their source block" anonymousOutside.source.facts.isEmpty
  let exported := anonymous.map fun e => e
  let exported := exported.flatMap fun e =>
    if e.kind == .leave 2 then
      [event e.boundary (.exportProof 1 80 (eq (.bound 0) (.bound 0)) (refl (.bound 0))),e]
    else [e]
  let exportedPlan ← checked (derive env [simple] simple simplePost exported)
  let exportedOutside ← point exportedPlan 40
  assertThat "an explicitly exported proof survives in its outer destination"
    (exportedOutside.source.facts.length == 1 &&
      exportedOutside.source.facts[0]!.origin == .named 80 &&
      factChecks env exportedOutside exportedOutside.source.facts[0]!)
  assertThat "proof exports do not bypass the kernel"
    (!(derive env [simple] simple simplePost [event (before []) (.enter 0 1),
      event (before []) (.exportProof 0 2 (.constant "False" []) (.constant "True.intro" []))]).isOk)
  assertThat "proof exports require a real active outer destination"
    (!(derive env [simple] simple simplePost [event (before [])
      (.exportProof 99 2 (eq (.bound 0) (.bound 0)) (refl (.bound 0)))]).isOk)

  let sevenPost : Proverb.TypedPostcondition := {
    condition := .lam (c "Nat") (eq (.bound 0) (.nat "7")),proof := c "True.intro"}
  let seven : FnDecl := {
    name := "seven",ret := .int 32
    typedPostcondition := some sevenPost,body := some (.ret (.nat 7) [])}
  let returning : FnDecl := {
    name := "returning",ret := .int 32
    typedPostcondition := some sevenPost,body := some (blk [
      .var "answer" (.int 32),
      .seq (.assign (.loc "answer") (.call "seven" [] [] [])) .skip,
      .ret (.move (.loc "answer")) []])}
  let inner := [.seqRight,.seqLeft]
  let returnEvents := [event (before []) (.enter 0 1),event (before inner) (.enter 1 2),
    event (after inner) (.leave 2),event (before [.seqRight,.seqRight]) (.proofSite 500)]
  let returnPlan ← checked (derive env [seven,returning] returning sevenPost returnEvents)
  let atReturn ← point returnPlan 500
  let hidden : VisibleFact := {
    origin := .anonymous 99,owner := 2
    type := eq (.bound 1) (.nat "7"),proof := .bound 0}
  assertThat "the raw return certificate still has the actual inner-call guarantee"
    (atReturn.kernel.telescope.length == 2 && factChecks env atReturn hidden)
  assertThat "the final source hole cannot see a guarantee from an exited block" atReturn.source.facts.isEmpty
  let explicitReturnEvents := returnEvents.flatMap fun e =>
    if e.kind == .leave 2 then
      [event e.boundary (.exportProof 1 501 hidden.type hidden.proof),e]
    else [e]
  let explicitReturn ← checked (derive env [seven,returning] returning sevenPost explicitReturnEvents)
  let visibleReturn ← point explicitReturn 500
  assertThat "an explicit exported proof is available to the final source hole"
    (visibleReturn.source.facts.length == 1 && factChecks env visibleReturn visibleReturn.source.facts[0]!)

  let changedReturn := {returning with body := some (blk [
    .var "answer" (.int 32),
    .seq (.assign (.loc "answer") (.call "seven" [] [] [])) .skip,
    .assign (.loc "answer") (.use (.nat 9)),.ret (.copy (.loc "answer")) []])}
  let changedReturnEvents := explicitReturnEvents.map fun e =>
    if e.kind == .proofSite 500 then {e with boundary := before [.seqRight,.seqRight,.seqRight]} else e
  let changedExportPlan ← checked (derive env [seven,changedReturn] changedReturn sevenPost changedReturnEvents)
  let changedExport ← point changedExportPlan 500
  assertThat "an exported call proof remains valid after the place is overwritten"
    (changedExport.source.facts.length == 1 && factChecks env changedExport changedExport.source.facts[0]!)
  let changedValue := (changedExport.kernel.capture "answer").toOption.get!
  assertThat "an exported call proof cannot be retargeted to the overwritten value"
    (!factChecks env changedExport {changedExport.source.facts[0]! with type := eq changedValue (.nat "7")})

  for transitive in [false,true] do
    let innerCode := blk ([
      Stmt.var "unrelated" .bool,.assign (.loc "unrelated") (.prim "eq" (.copy (.loc "n")) (.copy (.loc "n"))),
      .var "ignored" (.int 32),.assign (.loc "ignored") (.call "identity" [.val (.copy (.loc "n"))] [] []),
      .var "less" .bool,.assign (.loc "less") (.prim "lt" (.copy (.loc "n")) (.copy (.loc "m")))] ++
      (if transitive then [.var "flipped" .bool,.assign (.loc "flipped") (.prim "eq" (.copy (.loc "less")) (.bool false))] else []) ++
      [.caseE (.copy (.loc (if transitive then "flipped" else "less")))
        (.cons "true" [] (.ret (.copy (.loc "n")) []) (.cons "false" [] .skip .nil))])
    let orderPost : Proverb.TypedPostcondition := {
      condition := .lam (c "Nat") (.lam (c "Nat") (.lam (c "Nat") (eq (.bound 0) (.bound 2))))
      proof := c "True.intro"}
    let order : FnDecl := {
      name := "order"
      params := [{name := "n",mode := .val,ty := .int 32},{name := "m",mode := .val,ty := .int 32}]
      ret := .int 32
      typedPostcondition := some orderPost
      body := some (.seq innerCode (.ret (.copy (.loc "n")) []))}
    let orderPlan ← checked (derive env [identity,order] order orderPost nestedEvents)
    let orderPoint ← point orderPlan 71
    assertThat "only the guard's primitive comparison dependency chain survives a block"
      (orderPoint.source.facts.length == (if transitive then 3 else 2) &&
        orderPoint.source.facts.all (fun f => f.owner == 1 && factChecks env orderPoint f))
  IO.println "proof-control: terminal branches, early returns, lexical proof/rewrite scopes and rejection boundaries passed"
