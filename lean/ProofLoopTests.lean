import Proverb.ProofLoop
import Proverb.Check

open Proverb
private def constant (name : String) : ProofKernel.Term := .constant name []
private def apply (f : ProofKernel.Term) (xs : List ProofKernel.Term) := xs.foldl ProofKernel.Term.app f
private def boolEq (x y : ProofKernel.Term) := apply (.constant "Eq" [1]) [constant "Bool",x,y]
private def andType (p q : ProofKernel.Term) := apply (constant "And") [p,q]
private def andProof (p q a b : ProofKernel.Term) := apply (constant "And.intro") [p,q,a,b]
private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)
private def checked {α : Type} (result : Except String α) : IO α := match result with
  | .ok value => pure value
  | .error why => throw (IO.userError why)

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let state : ProofLoop.State := {types := [("x",.int 32),("flag",.bool)],locals := [],resultType := .unit}
  let returns := Stmt.caseE (.copy (.loc "flag"))
    (.cons "true" [] (blk [.drop (.loc "x"),.ret (.unit) []])
      (.cons "false" [] (.cont "L") .nil))
  require "return-only cleanup cannot change a later loop head"
    ((ProofLoop.carriedPlaces state returns).toOption == some [])
  let breaks := Stmt.caseE (.copy (.loc "flag"))
    (.cons "true" [] (blk [.assign (.loc "x") (.use (.nat 1)),.brk "L"])
      (.cons "false" [] (.cont "L") .nil))
  require "writes on continuing breaks remain carried"
    ((ProofLoop.carriedPlaces state breaks).toOption == some [("x",.int 32)])
  let call := Stmt.assign (.loc "flag") (.call "mutator" [.mut (.loc "x")] [] [])
  require "a backedge cannot reuse either the old mutable argument or the old call destination"
    ((ProofLoop.carriedPlaces state (blk [call,.cont "L"])).toOption ==
      some [("x",.int 32),("flag",.bool)])
  let nested := Stmt.loop "inner" (Stmt.caseE (.copy (.loc "flag"))
    (.cons "true" [] (blk [.assign (.loc "x") (.use (.nat 1)),.cont "inner"])
      (.cons "false" [] (.brk "inner") .nil)))
  require "nested earlier iterations can change a later continuing exit"
    ((ProofLoop.carriedPlaces state (blk [nested,.cont "L"])).toOption == some [("x",.int 32)])
  let post : Proverb.TypedPostcondition := {
    condition := .lam (constant "Bool") (.lam (constant "Bool") (boolEq (.bound 0) (constant "Bool.false")))
    proof := constant "True.intro"}
  let loopBody := Stmt.caseE (.copy (.loc "flag"))
    (.cons "true" [] (blk [.drop (.loc "flag"),.assign (.loc "flag") (.use (.bool false)),.cont "L"])
      (.cons "false" [] (.brk "L") .nil))
  let toggle : FnDecl := {
    name := "toggle",params := [{name := "flag",mode := .val,ty := .bool}],ret := .bool
    typedPostcondition := some post
    body := some (blk [.loop "L" loopBody,.ret (.copy (.loc "flag")) []])}
  let (_,goal) ← checked (ProofLoop.obligation toggle post)
  require "loop invariant VC is a genuine proposition"
    (ProofKernel.check env {term := goal,type := .sort 0}).isOk
  let .pi input (.pi proposition (.pi handler _)) := goal
    | throw (IO.userError "unexpected loop certificate shape")
  let guardTrue := boolEq (.bound 1) (constant "Bool.true")
  let guardFalse := boolEq (.bound 1) (constant "Bool.false")
  let yesType := ProofKernel.Term.pi guardTrue (constant "True")
  let noType := ProofKernel.Term.pi guardFalse (boolEq (.bound 2) (constant "Bool.false"))
  let stepType := ProofKernel.Term.pi (constant "Bool") (.pi (constant "True") (andType yesType noType))
  let stepProof := ProofKernel.Term.lam (constant "Bool") (.lam (constant "True")
    (andProof yesType noType (.lam guardTrue (constant "True.intro")) (.lam guardFalse (.bound 0))))
  let package := andProof (constant "True") stepType (constant "True.intro") stepProof
  let certificate := ProofKernel.Term.lam input (.lam proposition (.lam handler
    (apply (.bound 0) [.lam (constant "Bool") (constant "True"),package])))
  let proved := {post with proof := certificate}
  require "entry, body, backedge and break obligations accept the real toggle loop"
    (ProofLoop.check env [] toggle proved).isOk
  require "whole-program admission checks the valid loop certificate as well as runtime ownership"
    (checkProgram {fns := [{toggle with typedPostcondition := some proved}]} (some env)).isOk
  let mutablePost := {proved with condition := .lam input (.lam input (.lam input
    (boolEq (.bound 1) (constant "Bool.false"))))}
  let mutableToggle := {toggle with
    params := [{name := "flag",mode := .mut,ty := .bool}]
    typedPostcondition := some mutablePost}
  require "the loop proves the final mutable formal is false"
    (checkProgram {fns := [mutableToggle]} (some env)).isOk
  let stalePost := {mutablePost with condition := .lam input (.lam input (.lam input
    (boolEq (.bound 2) (constant "Bool.false"))))}
  require "a certificate about the final flag cannot prove the entry flag was false"
    (!(checkProgram {fns := [{mutableToggle with typedPostcondition := some stalePost}]} (some env)).isOk)
  let .lam _ originalBody := certificate | throw (IO.userError "missing loop entry binder")
  let required := boolEq (.bound 0) (constant "Bool.true")
  let withRequirement := {proved with
    requirement := some (.lam input required)
    proof := .lam input (.lam required (ProofLoop.shift 1 originalBody))}
  require "normal admission validates a typed loop with its entry requirement"
    (checkProgram {fns := [{toggle with typedPostcondition := some withRequirement}]} (some env)).isOk
  let uncertified := {withRequirement with proof := certificate}
  require "changing the loop requirement invalidates the old body certificate"
    (!(checkProgram {fns := [{toggle with typedPostcondition := some uncertified}]} (some env)).isOk)
  let malformed := {withRequirement with requirement := some (.lam input (constant "Bool.true"))}
  require "an unused loop requirement must still return Prop"
    (!(checkProgram {fns := [{toggle with typedPostcondition := some malformed}]} (some env)).isOk)
  let .pi _ cutpoint := goal | throw (IO.userError "missing loop cutpoint")
  let predicate := ProofKernel.Term.lam (constant "Bool") (constant "True")
  let specialized ← checked (ProofLoop.specializeInvariant env [] [input] cutpoint predicate)
  require "specializing an invariant exposes a real entry obligation"
    (ProofKernel.check env {
      term := .lam input (constant "True.intro")
      type := .pi input specialized.entry}).isOk
  let rebuilt ← checked (ProofLoop.dischargeInvariant env [] [input] cutpoint predicate
    (constant "True.intro") stepProof)
  require "checked invariant entry and body reconstruct the original actual core goal"
    (ProofKernel.check env {term := .lam input rebuilt,type := goal}).isOk
  require "an invariant witness cannot replace the entry proof with an unrelated proposition"
    (!(ProofLoop.dischargeInvariant env [] [input] cutpoint
      (.lam (constant "Bool") (constant "False")) (constant "True.intro") stepProof).isOk)
  require "specializing a predicate never treats the body obligation as an assumed fact"
    (!(ProofLoop.dischargeInvariant env [] [input] cutpoint predicate
      (constant "True.intro") (constant "True.intro")).isOk)
  let escaping := ProofKernel.Term.pi (.sort 0)
    (.pi (.pi (.bound 0) (.pi (andType (constant "True") (constant "True")) (.bound 2))) (.bound 1))
  require "the Church result proposition cannot become a fabricated invariant witness type"
    (!(ProofLoop.specializeInvariant env [] [] escaping (constant "True.intro")).isOk)

  let wrongExit := Stmt.caseE (.copy (.loc "flag"))
    (.cons "true" [] (blk [.drop (.loc "flag"),.assign (.loc "flag") (.use (.bool false)),.cont "L"])
      (.cons "false" [] (blk [.drop (.loc "flag"),.assign (.loc "flag") (.use (.bool true)),.brk "L"]) .nil))
  let changed := {toggle with body := some (blk [.loop "L" wrongExit,.ret (.copy (.loc "flag")) []])}
  require "a break checks actual current contents, not the old head guard capture"
    (!(ProofLoop.check env [] changed proved).isOk)
  require "whole-program admission rejects reusing a certificate after changing an exit"
    (!(checkProgram {fns := [{changed with typedPostcondition := some proved}]} (some env)).isOk)
  let badCallee := {toggle with name := "invalid_unused_callee",typedPostcondition := some post}
  require "a valid caller loop never authorizes an invalid callee declaration"
    (!(checkProgram {fns := [{toggle with typedPostcondition := some proved},badCallee]} (some env)).isOk)
  let missing := {toggle with body := some (blk [.loop "L" (.cont "other"),.ret (.copy (.loc "flag")) []])}
  require "continue cannot invent a label or discharge another loop's backedge"
    (!(ProofLoop.obligation missing post).isOk)
  let uninitialized := {toggle with body := some (blk [.var "pending" .bool,.loop "L" (blk [
    .assign (.loc "pending") (.use (.bool false)),loopBody]),
    .ret (.copy (.loc "flag")) []])}
  require "loop entry does not invent contents for an unavailable carried place"
    (!(ProofLoop.obligation uninitialized post).isOk)
  let fallthrough := {toggle with body := some (blk [.loop "L" .skip,.ret (.copy (.loc "flag")) []])}
  require "a loop body cannot silently fall through without a checked backedge"
    (!(ProofLoop.obligation fallthrough post).isOk)
  let duplicate := {toggle with body := some (blk [.loop "L" (.loop "L" (.cont "L")),
    .ret (.copy (.loc "flag")) []])}
  require "duplicate enclosing loop labels fail instead of targeting an arbitrary head"
    (!(ProofLoop.obligation duplicate post).isOk)
  let comparison := {toggle with body := some (blk [.loop "L" (blk [
    .assign (.loc "flag") (.prim "eq" (.nat 1) (.nat 1)),.brk "L"]),
    .ret (.copy (.loc "flag")) []])}
  let truePost := {post with condition := .lam (constant "Bool") (.lam (constant "Bool") (constant "True"))}
  let (_,comparisonGoal) ← checked (ProofLoop.obligation comparison truePost)
  let .pi comparisonInput (.pi comparisonProposition (.pi comparisonHandler _)) := comparisonGoal
    | throw (IO.userError "unexpected comparison-loop certificate shape")
  let comparisonFact ← checked (TypedPostcondition.primitiveComparisonFacts "eq" (.int 32) (.nat "1") (.nat "1") (.bound 0))
  let comparisonStepType := ProofKernel.Term.pi (constant "Bool") (.pi (constant "True")
    (.pi (constant "Bool") (.pi comparisonFact (constant "True"))))
  let comparisonStep := ProofKernel.Term.lam (constant "Bool") (.lam (constant "True")
    (.lam (constant "Bool") (.lam comparisonFact (constant "True.intro"))))
  let comparisonPackage := andProof (constant "True") comparisonStepType (constant "True.intro") comparisonStep
  let comparisonProof := ProofKernel.Term.lam comparisonInput (.lam comparisonProposition (.lam comparisonHandler
    (apply (.bound 0) [.lam (constant "Bool") (constant "True"),comparisonPackage])))
  require "primitive loop comparisons introduce their exact ordinary checked facts"
    (ProofLoop.check env [] comparison {truePost with proof := comparisonProof}).isOk
  let otherComparison := {toggle with body := some (blk [.loop "L" (blk [
    .assign (.loc "flag") (.prim "eq" (.nat 1) (.nat 2)),.brk "L"]),
    .ret (.copy (.loc "flag")) []])}
  require "a loop comparison certificate cannot substitute another operand's relation"
    (!(ProofLoop.check env [] otherComparison {truePost with proof := comparisonProof}).isOk)

  let resetPost : Proverb.TypedPostcondition := {
    condition := post.condition
    proof := .lam (constant "Bool") (apply (.constant "Eq.refl" [1]) [constant "Bool",constant "Bool.false"])}
  let reset : FnDecl := {
    name := "reset",params := [{name := "input",mode := .val,ty := .bool}],ret := .bool
    typedPostcondition := some resetPost,body := some (.ret (.bool false) [])}
  require "the loop callee independently proves the contract used by its caller"
    (ProofLoop.check env [] reset resetPost).isOk
  let callLoop := {toggle with body := some (blk [.loop "L" (blk [
    .assign (.loc "flag") (.call "reset" [.val (.copy (.loc "flag"))] [] []),.brk "L"]),
    .ret (.copy (.loc "flag")) []])}
  let (_,callGoal) ← checked (ProofLoop.obligation callLoop post [reset])
  let .pi callInput (.pi callProposition (.pi callHandler _)) := callGoal
    | throw (IO.userError "unexpected call-loop certificate shape")
  let callFact := apply resetPost.condition [.bound 2,.bound 0]
  let callStepType := ProofKernel.Term.pi (constant "Bool") (.pi (constant "True")
    (.pi (constant "Bool") (.pi callFact (boolEq (.bound 1) (constant "Bool.false")))))
  let callStep := ProofKernel.Term.lam (constant "Bool") (.lam (constant "True")
    (.lam (constant "Bool") (.lam callFact (.bound 0))))
  let callPackage := andProof (constant "True") callStepType (constant "True.intro") callStep
  let callProof := ProofKernel.Term.lam callInput (.lam callProposition (.lam callHandler
    (apply (.bound 0) [.lam (constant "Bool") (constant "True"),callPackage])))
  require "loop call result and guarantee binders preserve the exit's actual state"
    (ProofLoop.check env [] callLoop {post with proof := callProof} [reset]).isOk
  require "an uncontracted loop call does not contribute an invented guarantee"
    (!(ProofLoop.check env [] callLoop {post with proof := callProof} [{reset with typedPostcondition := none}]).isOk)
  require "runtime call mode identity survives its shared logical model"
    (!(ProofLoop.obligation callLoop post [{reset with params := [{name := "input",mode := .shr,ty := .bool}]}]).isOk)
  let wrongRuntimeReturn := {toggle with ret := .int 32}
  require "runtime return types are checked even when the logical postcondition is vacuous"
    (!(ProofLoop.obligation wrongRuntimeReturn truePost).isOk)

  let invariant := ProofKernel.Term.lam (constant "Bool") (boolEq (.bound 0) (constant "Bool.false"))
  let keptPost : Proverb.TypedPostcondition := {
    condition := .lam (constant "Bool") (boolEq (.bound 0) (constant "Bool.false")),proof := constant "True.intro"}
  let repeated (initial : Bool) (tail : Stmt) : FnDecl := {
    name := "kept",params := [],ret := .bool,typedPostcondition := some keptPost
    body := some (blk [.var "flag" .bool,.assign (.loc "flag") (.use (.bool initial)),
      .loop "L" (blk [.assign (.loc "flag") (.use (.copy (.loc "flag"))),
        .caseE (.copy (.loc "flag")) (.cons "true" [] (.brk "L")
          (.cons "false" [] tail .nil))]),.ret (.copy (.loc "flag")) []])}
  let entryType := boolEq (constant "Bool.false") (constant "Bool.false")
  let entryProof := apply (.constant "Eq.refl" [1]) [constant "Bool",constant "Bool.false"]
  let keptGoal := boolEq (.bound 2) (constant "Bool.false")
  let left := ProofKernel.Term.pi guardTrue keptGoal
  let right := ProofKernel.Term.pi guardFalse keptGoal
  let keptStepType := ProofKernel.Term.pi (constant "Bool")
    (.pi (boolEq (.bound 0) (constant "Bool.false")) (andType left right))
  let keptStep := ProofKernel.Term.lam (constant "Bool")
    (.lam (boolEq (.bound 0) (constant "Bool.false"))
      (andProof left right (.lam guardTrue (.bound 1)) (.lam guardFalse (.bound 1))))
  let keptPackage := andProof entryType keptStepType entryProof keptStep
  let keptCertificate (f : FnDecl) : IO Proverb.TypedPostcondition := do
    let (_,goal) ← checked (ProofLoop.obligation f keptPost)
    let .pi proposition (.pi handler _) := goal | throw (IO.userError "unexpected kept-loop goal")
    return {keptPost with proof := .lam proposition (.lam handler
      (apply (.bound 0) [invariant,keptPackage]))}
  let stable := repeated false (.cont "L")
  require "a declared invariant is a checked entry and preservation witness"
    (ProofLoop.check env [] stable (← keptCertificate stable)).isOk
  let stale := repeated false (blk [.assign (.loc "flag") (.use (.bool true)),.cont "L"])
  require "a backedge cannot use a proof about the previous contents after mutation"
    (!(ProofLoop.check env [] stale (← keptCertificate stale)).isOk)
  let badEntry := repeated true (.cont "L")
  require "a valid preservation proof does not waive the invariant's entry obligation"
    (!(ProofLoop.check env [] badEntry (← keptCertificate badEntry)).isOk)
  let badReturn := repeated false (.ret (.bool true) [])
  require "an early loop return checks the real return value independently of the backedge"
    (!(ProofLoop.check env [] badReturn (← keptCertificate badReturn)).isOk)

  let same (model left right : ProofKernel.Term) := apply (.constant "Eq" [1]) [model,left,right]
  let abstractPost : Proverb.TypedPostcondition := {
    models := [.param "T"]
    condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1)
      (same (.bound 2) (.bound 0) (.bound 1))))
    proof := constant "True.intro"}
  let abstractLoop : FnDecl := {
    name := "abstractLoop",params := [{name := "x",mode := .val,ty := .param "T"}],ret := .param "T"
    typedPostcondition := some abstractPost
    body := some (blk [.loop "L" (blk [.assign (.loc "x") (.use (.copy (.loc "x"))),.brk "L"]),
      .ret (.move (.loc "x")) []])}
  let typeParameters : List TypeParameter := [{name := "T"}]
  let (_,abstractGoal) ← checked (ProofLoop.obligation abstractLoop abstractPost [] typeParameters)
  require "generic loop goals retain an arbitrary model without assuming it inhabited"
    (ProofKernel.check env {term := abstractGoal,type := .sort 0}).isOk
  let .pi modelDomain (.pi valueDomain abstractCutpoint) := abstractGoal
    | throw (IO.userError "generic loop has the wrong outer telescope")
  let abstractPredicate := ProofKernel.Term.lam (.bound 1) (same (.bound 2) (.bound 0) (.bound 1))
  let abstractEntry := apply (.constant "Eq.refl" [1]) [.bound 1,.bound 0]
  let abstractStep := ProofKernel.Term.lam (.bound 1)
    (.lam (same (.bound 2) (.bound 0) (.bound 1)) (.bound 0))
  let abstractCertificate ← checked (ProofLoop.dischargeInvariant env [] [modelDomain,valueDomain]
    abstractCutpoint abstractPredicate abstractEntry abstractStep)
  let abstractProof := ProofKernel.Term.lam modelDomain (.lam valueDomain abstractCertificate)
  require "a generic kept equation proves the return through the loop cutpoint"
    (ProofLoop.check env [] abstractLoop {abstractPost with proof := abstractProof} [] typeParameters).isOk

  let identityPost := {abstractPost with proof := .lam (.sort 1) (.lam (.bound 0)
    (apply (.constant "Eq.refl" [1]) [.bound 1,.bound 0]))}
  let identity : GenericFnDecl := {parameters := typeParameters,definition := {
    name := "identity",params := [{name := "x",mode := .val,ty := .param "T"}],ret := .param "T"
    typedPostcondition := some identityPost,body := some (.ret (.move (.loc "x")) [])}}
  require "the generic loop callee proves its independently checked equality contract"
    (ProofLoop.check env [] identity.definition identityPost [] typeParameters).isOk
  let abstractCall := {abstractLoop with body := some (blk [.loop "L" (blk [
    .assign (.loc "x") (.instance (.function "identity" [.param "T"] []) [.val (.move (.loc "x"))] [] []),
    .brk "L"]),.ret (.move (.loc "x")) []])}
  let (_,abstractCallGoal) ← checked (ProofLoop.obligation abstractCall abstractPost [] typeParameters [identity])
  let .pi _ (.pi _ callCutpoint) := abstractCallGoal | throw (IO.userError "generic call cutpoint missing")
  let guarantee := apply identityPost.condition [.bound 4,.bound 2,.bound 0]
  let motive := ProofKernel.Term.lam (.bound 5)
    (.lam (same (.bound 6) (.bound 4) (.bound 0)) (same (.bound 7) (.bound 3) (.bound 1)))
  let transitive := apply (.constant "Eq.rec" [0,1]) [.bound 5,.bound 3,motive,.bound 0,.bound 4,.bound 2]
  let abstractCallStep := ProofKernel.Term.lam (.bound 1)
    (.lam (same (.bound 2) (.bound 0) (.bound 1))
      (.lam (.bound 3) (.lam guarantee transitive)))
  let callCertificate ← checked (ProofLoop.dischargeInvariant env [] [modelDomain,valueDomain]
    callCutpoint abstractPredicate abstractEntry abstractCallStep)
  require "generic call models and captured invariant evidence shift independently through the loop body"
    (ProofLoop.check env [] abstractCall {abstractPost with proof := .lam modelDomain (.lam valueDomain callCertificate)}
      [] typeParameters [identity]).isOk
  let forgedStep := ProofKernel.Term.lam (.bound 1)
    (.lam (same (.bound 2) (.bound 0) (.bound 1)) (.lam (.bound 3) (.lam guarantee (.bound 1))))
  require "the pre-call invariant alone cannot describe an arbitrary generic call result"
    (!(ProofLoop.dischargeInvariant env [] [modelDomain,valueDomain] callCutpoint abstractPredicate abstractEntry forgedStep).isOk)

  let lawInterface := ProofKernel.Term.lam (.sort 1)
    (.pi (.bound 0) (same (.bound 1) (.bound 0) (.bound 0)))
  let relation : TraitDecl := {name := "Reflexive",logicalModels := ["Self"],logicalInterface := some lawInterface}
  let requirement : TraitApplication := {name := "Reflexive",receiver := .param "T"}
  let lawType := ProofKernel.Term.pi (.bound 0) (same (.bound 1) (.bound 0) (.bound 0))
  let lawPost : Proverb.TypedPostcondition := {
    models := [.param "T"],evidence := [requirement]
    condition := .lam (.sort 1) (.lam lawType (.lam (.bound 1) (.lam (.bound 2)
      (same (.bound 3) (.bound 0) (.bound 0)))))
    proof := constant "True.intro"}
  let declared : Program := {traits := [relation]}
  let withLaw := {abstractLoop with typedPostcondition := some lawPost}
  let (_,lawGoal) ← checked (ProofLoop.obligation withLaw lawPost [] typeParameters [] declared [requirement])
  let .pi lawModel (.pi evidenceDomain (.pi lawInput lawCutpoint)) := lawGoal
    | throw (IO.userError "logical evidence disappeared from the loop telescope")
  let lawPredicate := ProofKernel.Term.lam (.bound 2) (constant "True")
  let lawStep := ProofKernel.Term.lam (.bound 2) (.lam (constant "True") (.app (.bound 3) (.bound 1)))
  let lawCertificate ← checked (ProofLoop.dischargeInvariant env [] [lawModel,evidenceDomain,lawInput]
    lawCutpoint lawPredicate (constant "True.intro") lawStep)
  let lawProof := ProofKernel.Term.lam lawModel (.lam evidenceDomain (.lam lawInput lawCertificate))
  require "a generic loop body can actually apply its declared logical bound evidence"
    (ProofLoop.check env [] withLaw {lawPost with proof := lawProof} [] typeParameters [] declared [requirement]).isOk
  require "loop evidence cannot be replaced by the neighboring captured runtime value"
    (!(ProofLoop.dischargeInvariant env [] [lawModel,evidenceDomain,lawInput]
      lawCutpoint lawPredicate (constant "True.intro")
      (.lam (.bound 2) (.lam (constant "True") (.app (.bound 2) (.bound 1))))).isOk)

  let keptType := ProofKernel.Term.pi (constant "Bool") (.sort 0)
  let templates : List ProofLoop.KeptTemplate := [
    {id := 1,family := invariant},
    {id := 2,family := .lam (constant "Bool") (constant "True")}]
  let kept ← checked (ProofLoop.keptInvariant env [] [] keptType templates)
  let conjunctionEntry ← checked (kept.establish env [] [] [constant "Bool.false"]
    [entryProof,constant "True.intro"])
  let fields ← checked (kept.project env [] [] [constant "Bool.false"] conjunctionEntry)
  require "each declared kept proof is projected as an ordinary checked proof value"
    (fields.map (·.1) == [1,2] && fields.all fun field =>
      (ProofKernel.check env {term := field.2.2,type := field.2.1}).isOk)
  require "a kept proof about the previous value cannot establish the current template"
    (!(kept.establish env [] [] [constant "Bool.true"] [entryProof,constant "True.intro"]).isOk)
  require "projecting a kept name cannot manufacture its invariant premise"
    (!(kept.project env [] [] [constant "Bool.false"] (constant "True.intro")).isOk)
  require "every kept template needs exactly one proof argument"
    (!(kept.establish env [] [] [constant "Bool.false"] [entryProof]).isOk)
  require "duplicate source kept binding identities reject"
    (!(ProofLoop.keptInvariant env [] [] keptType [templates[0]!,templates[0]!]).isOk)
  require "a kept runtime-valued function cannot masquerade as a proposition template"
    (!(ProofLoop.keptInvariant env [] [] keptType [{id := 3,family := .lam (constant "Bool") (.nat "0")}]).isOk)

  let (_,stableGoal) ← checked (ProofLoop.obligation stable keptPost)
  let keptGoals ← checked (ProofLoop.specializeInvariant env [] [] stableGoal kept.predicate)
  let .pi headType (.pi assumption (.app (.app (.constant "And" []) yes) no)) := keptGoals.body
    | throw (IO.userError "kept conjunction has the wrong body telescope")
  let .pi yesGuard _ := yes | throw (IO.userError "missing kept conjunction true guard")
  let .pi noGuard _ := no | throw (IO.userError "missing kept conjunction false guard")
  let atHead ← checked (kept.project env [] [headType,assumption,yesGuard] [.bound 2] (.bound 1))
  let conjunctionStep := ProofKernel.Term.lam headType (.lam assumption
    (andProof yes no (.lam yesGuard atHead[0]!.2.2) (.lam noGuard (.bound 1))))
  let conjunctionCertificate ← checked (ProofLoop.dischargeInvariant env [] [] stableGoal kept.predicate
    conjunctionEntry conjunctionStep)
  require "explicit kept templates supply entry, named head facts and backedge reconstruction"
    (ProofLoop.check env [] stable {keptPost with proof := conjunctionCertificate}).isOk

  let nested : FnDecl := {
    name := "nested",params := [],ret := .bool,typedPostcondition := some keptPost
    body := some (blk [.var "flag" .bool,.assign (.loc "flag") (.use (.bool false)),
      .loop "outer" (.loop "inner" (blk [.assign (.loc "flag") (.use (.copy (.loc "flag"))),.brk "outer"])),
      .ret (.copy (.loc "flag")) []])}
  let (_,nestedGoal) ← checked (ProofLoop.obligation nested keptPost)
  let outerGoals ← checked (ProofLoop.specializeInvariant env [] [] nestedGoal invariant)
  let .pi outerHead (.pi outerAssumption innerGoal) := outerGoals.body
    | throw (IO.userError "nested loop lost the outer invariant scope")
  let innerStep := ProofKernel.Term.lam (constant "Bool")
    (.lam (boolEq (.bound 0) (constant "Bool.false")) (.bound 0))
  let innerCertificate ← checked (ProofLoop.dischargeInvariant env [] [outerHead,outerAssumption]
    innerGoal invariant (.bound 0) innerStep)
  let outerStep := ProofKernel.Term.lam outerHead (.lam outerAssumption innerCertificate)
  let nestedCertificate ← checked (ProofLoop.dischargeInvariant env [] [] nestedGoal invariant entryProof outerStep)
  require "a labeled nested break restores the outer continuation with actual inner contents"
    (ProofLoop.check env [] nested {keptPost with proof := nestedCertificate}).isOk
  let changedNested := {nested with body := some (blk [.var "flag" .bool,.assign (.loc "flag") (.use (.bool false)),
    .loop "outer" (.loop "inner" (blk [.assign (.loc "flag") (.use (.bool true)),.brk "outer"])),
    .ret (.copy (.loc "flag")) []])}
  require "nested breaks cannot restore an older outer-loop snapshot instead of current contents"
    (!(ProofLoop.check env [] changedNested {keptPost with proof := nestedCertificate}).isOk)
  IO.println "proof-loop: actual entry/body/backedge/exit VC and unsupported-boundary tests passed"
