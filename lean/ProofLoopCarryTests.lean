import Proverb.ProofLoopSource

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

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let parameters : List TypeParameter := [{name := "T"}]
  let identityPost : Proverb.TypedPostcondition := {
    models := [.param "T"]
    condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1) (eq (.bound 2) (.bound 0) (.bound 1))))
    proof := c "True.intro"}
  let readOnly : FnDecl := {
    name := "read_only",params := [{name := "x",mode := .val,ty := .param "T"}],ret := .param "T"
    typedPostcondition := some identityPost
    body := some (blk [.loop "L" (.brk "L"),.ret (.move (.loc "x")) []])}
  let (_,goal) ← checked (ProofLoop.obligation readOnly identityPost [] parameters)
  let .pi model (.pi input loopGoal) := goal | throw (IO.userError "read-only loop entry telescope changed")
  let step := ProofKernel.Term.lam (c "True") (refl (.bound 2) (.bound 1))
  let loopProof ← checked (ProofLoop.dischargeInvariant env [] [model,input] loopGoal (c "True") (c "True.intro") step)
  let proof := ProofKernel.Term.lam model (.lam input loopProof)
  require "a read-only generic capture needs no invented inhabitant or kept equation to retain its identity"
    (ProofLoop.check env [] readOnly {identityPost with proof} [] parameters).isOk

  let post : Proverb.TypedPostcondition := {
    models := [.param "T"]
    condition := .lam (.sort 1) (.lam (.bound 0) (.lam (c "Bool") (.lam (.bound 2)
      (eq (.bound 3) (.bound 0) (.bound 2)))))
    proof := c "True.intro"}
  let body := Stmt.caseE (.copy (.loc "flag"))
    (.cons "true" [] (blk [.assign (.loc "flag") (.use (.bool false)),.cont "L"])
      (.cons "false" [] (.brk "L") .nil))
  let f := {readOnly with
    params := readOnly.params ++ [{name := "flag",mode := .val,ty := .bool}]
    typedPostcondition := some post
    body := some (blk [.var "pending" .bool,.loop "L" body,.ret (.move (.loc "x")) []])}
  let trace ← checked (ProofLoopTrace.derive f post [] parameters)
  let cutpoint := trace.report.loops[0]!
  require "only written or consumed entry places enter the fresh invariant telescope"
    (cutpoint.carried == [("flag",.bool)] && cutpoint.invariantType == .pi (c "Bool") (.sort 0))
  let some head := trace.report.points.find? (·.boundary == {path := [.seqRight,.seqLeft,.loopBody],phase := .before})
    | throw (IO.userError "mixed carried/read-only loop head disappeared")
  require "read-only values retain their original source captures and unrelated uninitialized places stay unavailable"
    (head.state.locals.lookup "x" == (head.state.entryInputs.lookup "x").map some &&
      head.state.locals.lookup "pending" == some none &&
      head.state.locals.lookup "flag" != (head.state.entryInputs.lookup "flag").map some)
  let some root := trace.report.points.find? (·.boundary == {path := [],phase := .before})
    | throw (IO.userError "source carry root disappeared")
  let source ← checked (ProofLoopSource.Context.initial env [] root)
  let family : ProofKernel.Term := .lam (.bound 2) (.lam (c "Bool") (eq (.bound 4) (.bound 1) (.bound 3)))
  let source ← checked (source.declareKept env [] 41 ["x","flag"] family (refl (.bound 2) (.bound 1)))
  let some entry := trace.report.points.find? (·.boundary == {path := cutpoint.path,phase := .before})
    | throw (IO.userError "source carry cutpoint disappeared")
  let source ← checked (source.advance env [] entry)
  let recovered ← checked (ProofLoopSource.enterHead env [] source cutpoint head [41])
  let some fact := recovered.context.source.facts.find? (·.origin == .named 41)
    | throw (IO.userError "mixed kept template disappeared")
  require "a kept family can mention both changed and fixed captures without freshening its read-only argument"
    (recovered.kept.arity == 1 && (ProofKernel.check env {
      term := recovered.context.point.telescope.foldr (fun b term => .lam b.domain term) fact.proof
      type := recovered.context.point.telescope.foldr (fun b type => .pi b.domain type)
        (eq (.bound 4) (.bound 3) (.bound 3))}).isOk)
  let .pi model (.pi input (.pi flag loopGoal)) := trace.report.goal
    | throw (IO.userError "mixed generic entry telescope changed")
  let predicate := ProofKernel.Term.lam (c "Bool") (c "True")
  let obligations ← checked (ProofLoop.specializeInvariant env [] [model,input,flag] loopGoal predicate)
  let .pi headDomain (.pi premise (.app (.app (.constant "And" []) yes) no)) := obligations.body
    | throw (IO.userError "mixed loop body lost its two actual branches")
  let .pi yesGuard _ := yes | throw (IO.userError "missing yes guard")
  let .pi noGuard _ := no | throw (IO.userError "missing no guard")
  let bodyProof := ProofKernel.Term.lam headDomain (.lam premise (apply (c "And.intro")
    [yes,no,.lam yesGuard (c "True.intro"),.lam noGuard (refl (.bound 5) (.bound 4))]))
  let certificate ← checked (ProofLoop.dischargeInvariant env [] [model,input,flag] loopGoal predicate (c "True.intro") bodyProof)
  let proof := ProofKernel.Term.lam model (.lam input (.lam flag certificate))
  require "a mutating flag loop preserves the read-only generic return contract without extra kept facts"
    (ProofLoop.check env [] f {post with proof} [] parameters).isOk

  let types := [("x",Ty.param "T"),("flag",Ty.bool),("other",Ty.bool),("pending",Ty.bool)]
  let state : ProofLoop.State := {
    types,locals := [("x",some (.bound 1)),("flag",some (c "Bool.true")),
      ("other",some (c "Bool.false")),("pending",none)]
    resultType := .param "T",models := [("T",.bound 2)]}
  let names (code : Stmt) := ((ProofLoop.carriedPlaces state code).map (List.map Prod.fst)).toOption
  require "nested continue to the outer loop makes its following suffix unreachable"
    (names (blk [.loop "inner" (.cont "outer"),.assign (.loc "pending") (.use (.bool true))]) == some [])
  require "breaking an inner loop reaches the actual outer suffix"
    (names (blk [.loop "inner" (.brk "inner"),.assign (.loc "flag") (.use (.bool false)),.cont "outer"]) == some ["flag"])
  require "a labeled outer break retains preceding effects and excludes its skipped suffix"
    (names (blk [.loop "inner" (blk [.assign (.loc "flag") (.use (.bool false)),.brk "outer"]),
      .assign (.loc "other") (.use (.bool true))]) == some ["flag"])
  require "moving a parameter into a fresh inner local changes the parameter's availability"
    (names (blk [.var "temporary" (.param "T"),.assign (.loc "temporary") (.use (.move (.loc "x"))),.cont "outer"]) == some ["x"])
  require "call argument consumption is included independently of its assignment destination"
    (names (.assign (.loc "temporary") (.call "take" [.val (.move (.loc "x"))] [] [])) == some ["x"])
  require "disposal and ending an outer place cannot masquerade as a read-only loop"
    (names (.drop (.loc "x")) == some ["x"] && names (.end_ "x") == some ["x"])
  require "terminal return movement does not invent a subsequent state of its parameter"
    (names (blk [.ret (.move (.loc "x")) [],.assign (.loc "pending") (.use (.bool true))]) == some [])
  let touchedUnavailable := {f with body := some (blk [.var "pending" .bool,
    .loop "L" (blk [.assign (.loc "pending") (.use (.bool true)),body]),.ret (.move (.loc "x")) []])}
  require "an unavailable carried entry is explicit unsupported, not assigned a default logical value"
    (!(ProofLoopTrace.derive touchedUnavailable post [] parameters).isOk)
  let consumedWithoutRestore := {readOnly with body := some (blk [.loop "L" (blk [
    .var "temporary" (.param "T"),.assign (.loc "temporary") (.use (.move (.loc "x"))),.cont "L"]),
    .ret (.move (.loc "x")) []])}
  require "a consumed carried input must be restored before the backedge"
    (!(ProofLoop.obligation consumedWithoutRestore identityPost [] parameters).isOk)
  IO.println "proof-loop carry: precise mutation/consumption, nested targets and fixed read-only captures passed"
