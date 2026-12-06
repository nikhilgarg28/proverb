import Proverb.ProofJoin
open Proverb Proverb.ProofJoin

private def c (name : String) : ProofKernel.Term := .constant name []
private def eq (a b : ProofKernel.Term) : ProofKernel.Term :=
  [c "Nat",a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def refl (x : ProofKernel.Term) : ProofKernel.Term := [c "Nat",x].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  require "guarded join selection is an ordinary checked polymorphic term"
    (ProofKernel.check env {term := guardedSelect,type := guardedSelectType}).isOk
  let guard (b : Bool) : ProofKernel.Term := [c "Bool",c "Bool.true",c (if b then "Bool.true" else "Bool.false")].foldl
    ProofKernel.Term.app (.constant "Eq" [1])
  let yes := .lam (guard true) (.nat "7")
  let no := .lam (guard false) (.nat "9")
  let selected := selectedValue (c "Nat") (c "Bool.true") yes no
  require "guarded selection computes the actual true branch"
    (ProofKernel.check env {term := refl (.nat "7"),type := eq selected (.nat "7")}).isOk
  require "guarded selection does not substitute the unexecuted branch result"
    (!(ProofKernel.check env {term := refl (.nat "9"),type := eq selected (.nat "9")}).isOk)
  for actual in [false,true] do
    require "a guarded predecessor bridge checks for an arbitrary possibly empty model"
      (ProofKernel.check env {term := guardedBridge actual,type := guardedBridgeType actual}).isOk
    require "opposite guards cannot be exchanged in the predecessor bridge"
      (!(ProofKernel.check env {term := guardedBridge actual,type := guardedBridgeType (!actual)}).isOk)
    require "the general selection equation retains arbitrary opposite-branch values"
      (ProofKernel.check env {term := selectionEquation actual,type := selectionEquationType actual}).isOk
  let source : SourceLemma := {
    domains := [c "Nat"],goal := eq (.bound 0) (.bound 0),proof := refl (.bound 0)}
  let left : Predecessor := {
    domains := [c "Bool",c "Nat",eq (.bound 0) (.nat "7")],
    arguments := [.bound 1],goal := eq (.bound 1) (.bound 1)}
  let right : Predecessor := {
    domains := [c "Nat",c "Bool",c "Nat",eq (.bound 0) (.nat "9"),c "True"],
    arguments := [.bound 2],goal := eq (.bound 2) (.bound 2)}
  require "one source lemma instantiates in different private predecessor telescopes"
    (instantiate env [] source [left,right]).isOk
  let hidden : SourceLemma := {source with goal := eq (.bound 0) (.nat "7"),proof := .bound 0}
  require "a source lemma cannot reference a private predecessor guarantee"
    (!(instantiate env [] hidden [left]).isOk)
  let forged : SourceLemma := {
    domains := [c "False"],goal := c "False",proof := .bound 0}
  require "an invented source premise must be supplied on each actual edge"
    (!(instantiate env [] forged [{domains := [],arguments := [c "True.intro"],goal := c "False"}]).isOk)
  let unusedFalse : SourceLemma := {domains := [c "False"],goal := c "True",proof := c "True.intro"}
  require "unused source premises also require well-typed predecessor arguments"
    (!(instantiate env [] unusedFalse [{domains := [],arguments := [c "True.intro"],goal := c "True"}]).isOk)
  let specializedOnly : SourceLemma := {source with goal := eq (.bound 0) (.nat "7")}
  require "a proof valid only after specializing the predecessor is not a source join proof"
    (!(instantiate env [] specializedOnly [{domains := [],arguments := [.nat "7"],goal := eq (.nat "7") (.nat "7")}]).isOk)
  require "a source proof cannot be accepted by dropping all incoming edges"
    (!(instantiate env [] source []).isOk)
  require "source/edge substitution arity is exact"
    (!(instantiate env [] source [{left with arguments := []}]).isOk)
  require "an image must have its declared model type"
    (!(instantiate env [] source [{left with arguments := [.bound 2]}]).isOk)

  let nested : SourceLemma := {
    domains := [c "Nat"],
    goal := .pi (c "Nat") (eq (.bound 1) (.bound 1)),
    proof := .lam (c "Nat") (refl (.bound 1))}
  let nestedEdge : Predecessor := {
    domains := [c "Bool",c "Nat"],arguments := [.bound 0],
    goal := .pi (c "Nat") (eq (.bound 1) (.bound 1))}
  require "substitution preserves captured values beneath a fresh source binder"
    (instantiate env [] nested [nestedEdge]).isOk
  let captured := substitute [.bound 0] (.lam (c "Nat") (.letE (c "Nat") (.bound 1) (.bound 2)))
  require "lambda and let scopes both shift the predecessor image"
    (captured.toOption == some (.lam (c "Nat") (.letE (c "Nat") (.bound 1) (.bound 2))))
  require "unmapped source variables fail instead of becoming target binders"
    (!(substitute [] (.bound 0)).isOk)

  let dependent : SourceLemma := {
    domains := [c "Nat",eq (.bound 0) (.nat "7")],
    goal := eq (.bound 1) (.nat "7"),proof := .bound 0}
  require "dependent proof arguments are checked in the source telescope order"
    (instantiate env [] dependent [{left with arguments := [.bound 1,.bound 0],goal := eq (.bound 1) (.nat "7")}]).isOk
  require "a right-arm guarantee of nine cannot be passed as the left-arm guarantee of seven"
    (!(instantiate env [] dependent [{right with arguments := [.bound 2,.bound 1],goal := eq (.bound 2) (.nat "7")}]).isOk)

  let post : Proverb.TypedPostcondition := {
    condition := .lam (c "Bool") (.lam (c "Nat") (.lam (c "Nat") (eq (.bound 0) (.bound 1))))
    proof := c "True.intro"}
  let choose : FnDecl := {
    name := "choose"
    params := [{name := "choice",mode := .val,ty := .bool},{name := "n",mode := .val,ty := .int 32}]
    ret := .int 32
    typedPostcondition := some post
    body := some (blk [.var "answer" (.int 32),
      .caseE (.copy (.loc "choice"))
        (.cons "true" [] (.assign (.loc "answer") (.use (.copy (.loc "n"))))
          (.cons "false" [] (.assign (.loc "answer") (.use (.copy (.loc "n")))) .nil)),
      .ret (.copy (.loc "answer")) []])}
  let events : List ProofControl.Event := [
    {boundary := {path := [],phase := .before},kind := .enter 0 1},
    {boundary := {path := [.seqRight,.seqLeft,.arm "true"],phase := .before},kind := .enter 1 2},
    {boundary := {path := [.seqRight,.seqLeft,.arm "true"],phase := .after},kind := .leave 2},
    {boundary := {path := [.seqRight,.seqLeft,.arm "false"],phase := .before},kind := .enter 1 3},
    {boundary := {path := [.seqRight,.seqLeft,.arm "false"],phase := .after},kind := .leave 3},
    {boundary := {path := [.seqRight,.seqRight],phase := .before},kind := .proofSite 90}]
  let .ok joined := deriveCommon env [choose] choose post events
    | throw (IO.userError "real same-value join did not derive")
  require "one merged source context replaces both predecessor proof searches" (joined.points.length == 1)
  let result := joined.points[0]!
  require "opposite guards do not enter the merged source facts" result.point.source.facts.isEmpty
  require "equal mathematical captures retain their common input identity"
    ((result.point.kernel.capture "answer").toOption == some (.bound 0) && result.edges.length == 2)
  let sharedProof : SourceLemma := {
    domains := result.point.kernel.telescope.map (·.domain)
    goal := eq (.bound 0) (.bound 0)
    proof := refl (.bound 0)}
  let actualEdges := result.edges.map fun edge => ({
    domains := edge.domains,arguments := edge.arguments
    goal := eq (.bound 1) (.bound 1)} : Predecessor)
  require "the source return proof checks once and transports to both actual return obligations"
    (instantiate env [] sharedProof actualEdges).isOk

  let different := {choose with body := some (blk [.var "answer" (.int 32),
    .caseE (.copy (.loc "choice"))
      (.cons "true" [] (.assign (.loc "answer") (.use (.nat 7)))
        (.cons "false" [] (.assign (.loc "answer") (.use (.nat 9))) .nil)),
    .ret (.copy (.loc "answer")) []])}
  let .ok raw := ProofControl.derive env [different] different post events [] [] {} [] true
    | throw (IO.userError "different-value raw control did not derive")
  let .ok changed := mergeConditional env [] raw.points
    | throw (IO.userError "different-value conditional join did not derive")
  require "changed values get one fresh capture and one checked conditional equation"
    (changed.point.kernel.telescope.length == 4 && changed.point.source.facts.length == 1 &&
      (changed.point.kernel.capture "answer").toOption == some (.bound 1))
  let equation := changed.point.source.facts[0]!
  let joinedEquation : SourceLemma := {
    domains := changed.point.kernel.telescope.map (·.domain),goal := equation.type,proof := equation.proof}
  let transported ← changed.edges.mapM fun edge => do
    let .ok goal := substitute edge.arguments equation.type | throw (IO.userError "conditional goal substitution failed")
    pure ({domains := edge.domains,arguments := edge.arguments,goal} : Predecessor)
  require "the conditional equation is checked once then supplied by both actual edges"
    (instantiate env [] joinedEquation transported).isOk
  let stale := {joinedEquation with goal := eq (.bound 1) (.nat "7"),proof := refl (.bound 1)}
  require "the joined source proof cannot assume the first branch's actual value"
    (!(instantiate env [] stale transported).isOk)
  let badEdges := changed.edges.map fun edge => {edge with arguments := edge.arguments.set 2 (.nat "8")}
  require "forged current values do not inherit the genuine join equation"
    (!(instantiate env [] joinedEquation (badEdges.zip transported |>.map fun (edge,target) =>
      {target with arguments := edge.arguments})).isOk)

  let later : TypedPostcondition.PlanBinder := {origin := .sourceJoinValue 91 "answer",domain := c "Nat"}
  let .ok persistent := changed.extend env [] later [.nat "11",.nat "11"]
    | throw (IO.userError "persistent context extension did not check")
  require "a later value extension retains the old immutable capture and its equation"
    (persistent.point.kernel.telescope.take 4 == changed.point.kernel.telescope &&
      (persistent.point.kernel.capture "answer").toOption == some (.bound 2) &&
      persistent.point.source.facts[0]!.proof == .bound 1)
  require "a persistent extension cannot silently use an argument of another model"
    (!(changed.extend env [] later [c "Bool.true",.nat "11"]).isOk)

  let abstractPost : Proverb.TypedPostcondition := {
    models := [.param "T"]
    condition := .lam (.sort 1) (.lam (c "Bool") (.lam (.bound 1) (c "True")))
    proof := c "True.intro"}
  let unknownFn : GenericFnDecl := {parameters := [{name := "T"}],definition := {
    name := "opaque",params := [],ret := .param "T"}}
  let extra : FnDecl := {name := "extra",params := [],ret := .bool}
  let get := Stmt.assign (.loc "answer") (.instance (.function "opaque" [.param "T"] []) [] [] [])
  let privateCaller : FnDecl := {
    name := "privateCaller",params := [{name := "choice",mode := .val,ty := .bool}],ret := .param "T"
    typedPostcondition := some abstractPost
    body := some (blk [.var "answer" (.param "T"),
      .caseE (.copy (.loc "choice")) (.cons "true" [] get
        (.cons "false" [] (blk [.var "unused" .bool,
          .assign (.loc "unused") (.call "extra" [] [] []),get]) .nil)),
      .ret (.move (.loc "answer")) []])}
  let .ok privateRaw := ProofControl.derive env [extra] privateCaller abstractPost events
      [{name := "T"}] [unknownFn] {} [] true
    | throw (IO.userError "abstract branch-private call plan did not derive")
  let .ok privateJoin := mergeConditional env [] privateRaw.points
    | throw (IO.userError "abstract branch-private values did not join")
  require "different private call telescopes do not require an arbitrary model inhabitant"
    (privateJoin.edges[0]!.domains.length != privateJoin.edges[1]!.domains.length &&
      privateJoin.point.kernel.telescope.length == 6 && privateJoin.point.source.facts.length == 1)
  let privateEquation := privateJoin.point.source.facts[0]!
  let privateLemma : SourceLemma := {
    domains := privateJoin.point.kernel.telescope.map (·.domain)
    goal := privateEquation.type,proof := privateEquation.proof}
  let privateTargets ← privateJoin.edges.mapM fun edge => do
    let .ok goal := substitute edge.arguments privateEquation.type | throw (IO.userError "private equation substitution failed")
    pure ({domains := edge.domains,arguments := edge.arguments,goal} : Predecessor)
  require "the private-result equation independently checks under both actual call contexts"
    (instantiate env [] privateLemma privateTargets).isOk
  require "swapping guarded choices cannot fabricate the unexecuted branch result"
    (!(instantiate env [] privateLemma (privateTargets.map fun edge =>
      {edge with arguments := edge.arguments.set 2 edge.arguments[3]!})).isOk)

  let keepPost : Proverb.TypedPostcondition := {
    condition := .lam (c "Nat") (.lam (c "Nat") (eq (.bound 0) (.bound 1))),proof := c "True.intro"}
  let keep : FnDecl := {
    name := "keep",params := [{name := "x",mode := .val,ty := .int 32}]
    ret := .int 32,typedPostcondition := some keepPost}
  let continued := {choose with body := some (blk [.var "answer" (.int 32),.var "copied" (.int 32),
    .caseE (.copy (.loc "choice"))
      (.cons "true" [] (.assign (.loc "answer") (.use (.nat 7)))
        (.cons "false" [] (.assign (.loc "answer") (.use (.nat 9))) .nil)),
    .assign (.loc "answer") (.use (.nat 11)),
    .assign (.loc "copied") (.call "keep" [.val (.copy (.loc "answer"))] [] []),
    .ret (.copy (.loc "copied")) []])}
  let location (index : Nat) : TypedPostcondition.Boundary := {
    path := List.replicate index .seqRight ++ (if index < 5 then [.seqLeft] else []),phase := .before}
  let continuedEvents : List ProofControl.Event := [
    {boundary := {path := [],phase := .before},kind := .enter 0 1},
    {boundary := location 3,kind := .proofSite 100},
    {boundary := location 4,kind := .proofSite 101},
    {boundary := location 5,kind := .proofSite 102}]
  let .ok continuedRaw := ProofControl.derive env [keep] continued post continuedEvents [] [] {} [] true
    | throw (IO.userError "continued source control did not derive")
  let incoming (id : Nat) := continuedRaw.points.filter (·.id == id)
  let .ok beginning := mergeConditional env [] (incoming 100)
    | throw (IO.userError "continued source join did not derive")
  let .ok saved := (FlowState.mk beginning (incoming 100)).applyEvent env []
      (.boundProof 700 beginning.point.source.facts[0]!.type beginning.point.source.facts[0]!.proof)
    | throw (IO.userError "joined source equation binding did not check")
  let .ok overwritten := saved.advanceStraight env [] (incoming 101)
    | throw (IO.userError "persistent continuation after overwrite did not check")
  require "overwriting a runtime place does not retarget a saved joined equation"
    ((overwritten.joined.point.kernel.capture "answer").toOption == some (.nat "11") &&
      overwritten.joined.point.source.facts == saved.joined.point.source.facts &&
      overwritten.joined.point.kernel.telescope == saved.joined.point.kernel.telescope)
  let .ok called := overwritten.advanceStraight env [] (incoming 102)
    | throw (IO.userError "persistent continuation after contracted call did not check")
  require "new shared call binders extend rather than rebuild the source capture telescope"
    (called.joined.point.kernel.telescope.take 4 == saved.joined.point.kernel.telescope &&
      called.joined.point.kernel.telescope.length == 6 &&
      (called.joined.point.kernel.capture "copied").toOption == some (.bound 1))
  require "the older explicit proof and the newly checked call guarantee are both visible"
    (called.joined.point.source.facts.any (·.origin == .named 700) &&
      called.joined.point.source.facts.any fun f => match f.origin with
        | .runtime (.callGuarantee _) => true | _ => false)
  for fact in called.joined.point.source.facts do
    let lemma : SourceLemma := {
      domains := called.joined.point.kernel.telescope.map (·.domain),goal := fact.type,proof := fact.proof}
    let actual ← called.joined.edges.mapM fun edge => do
      let .ok goal := substitute edge.arguments fact.type | throw (IO.userError "continued fact substitution failed")
      pure ({domains := edge.domains,arguments := edge.arguments,goal} : Predecessor)
    require "every persistent fact still transports into every actual predecessor context"
      (instantiate env [] lemma actual).isOk
  require "a later source proof is still checked once before edge specialization"
    (!(called.applyEvent env [] (.proved 701 (eq (.bound 3) (.nat "7")) (refl (.bound 3)))).isOk)
  require "a persistent continuation cannot silently replace its preceding runtime context"
    (!(saved.advanceStraight env [] (incoming 102 |>.reverse)).isOk)
  let persistentEvents := continuedEvents.take 2 ++ [{
    boundary := location 3
    kind := ProofControl.EventKind.boundProof 700 beginning.point.source.facts[0]!.type
      beginning.point.source.facts[0]!.proof}] ++ continuedEvents.drop 2
  let .ok derivedFlow := derivePersistent env [keep] continued post persistentEvents
    | throw (IO.userError "persistent source event traversal did not derive")
  require "model control traversal keeps one source point per site and retains explicit proofs"
    (derivedFlow.points.length == 3 && derivedFlow.points[2]!.point.source.facts == called.joined.point.source.facts)
  let scopedEvents := continuedEvents.take 2 ++ [
    {boundary := location 3,kind := .enter 1 2},
    {boundary := location 3,kind := .boundProof 702 beginning.point.source.facts[0]!.type
      beginning.point.source.facts[0]!.proof},
    {boundary := location 3,kind := .exportProof 1 703 beginning.point.source.facts[0]!.type
      beginning.point.source.facts[0]!.proof},
    {boundary := location 3,kind := .leave 2}] ++ continuedEvents.drop 2
  let .ok scopedFlow := derivePersistent env [keep] continued post scopedEvents
    | throw (IO.userError "persistent lexical source events did not derive")
  require "persistent lexical cleanup retains only the explicitly exported nested proof"
    (!(scopedFlow.points[2]!.point.source.facts.any (·.origin == .named 702)) &&
      scopedFlow.points[2]!.point.source.facts.any (·.origin == .named 703))

  let some (.seq a (.seq b (.seq branch (.seq _ tail)))) := continued.body
    | throw (IO.userError "continued test shape changed")
  let oneArmValue := {continued with body := some (.seq a (.seq b (.seq branch
    (.seq (.assign (.loc "answer") (.use (.nat 7))) tail))))}
  let .ok oneArmRaw := ProofControl.derive env [keep] oneArmValue post continuedEvents [] [] {} [] true
    | throw (IO.userError "one-arm equality raw control did not derive")
  let oneArmPoints (id : Nat) := oneArmRaw.points.filter (·.id == id)
  let .ok oneArmJoin := mergeConditional env [] (oneArmPoints 100)
    | throw (IO.userError "one-arm equality source join did not derive")
  let .ok oneArmFlow := (FlowState.mk oneArmJoin (oneArmPoints 100)).advanceStraight env [] (oneArmPoints 101)
    | throw (IO.userError "one-arm equality continuation did not derive")
  require "inverse substitution never chooses an old image that agrees on only one edge"
    ((oneArmFlow.joined.point.kernel.capture "answer").toOption == some (.nat "7"))

  let quantifiedKeep := {keep with typedPostcondition := some {keepPost with
    condition := .lam (c "Nat") (.lam (c "Nat")
      (.pi (c "Nat") (.letE (c "Nat") (.bound 2) (eq (.bound 2) (.bound 0)))))}}
  let quantified := {oneArmValue with body := some (.seq a (.seq b (.seq branch tail)))}
  let quantifiedEvents : List ProofControl.Event := [
    {boundary := {path := [],phase := .before},kind := .enter 0 1},
    {boundary := {path := List.replicate 3 .seqRight ++ [.seqLeft],phase := .before},kind := .proofSite 110},
    {boundary := {path := List.replicate 4 .seqRight,phase := .before},kind := .proofSite 111}]
  let .ok quantifiedFlow := derivePersistent env [quantifiedKeep] quantified post quantifiedEvents
    | throw (IO.userError "dependent Pi/let continuation did not derive")
  let last := quantifiedFlow.points[1]!
  let some guarantee := last.point.source.facts.find? (fun fact => match fact.origin with
    | .runtime (.callGuarantee _) => true | _ => false)
    | throw (IO.userError "dependent continuation guarantee disappeared")
  let expected := ProofKernel.Term.app (.app quantifiedKeep.typedPostcondition.get!.condition (.bound 3)) (.bound 1)
  require "dependent continuation domains retain the old virtual capture below Pi and let"
    (ProofKernel.check env {
      term := (last.point.kernel.telescope.map (·.domain)).foldr ProofKernel.Term.lam guarantee.proof
      type := (last.point.kernel.telescope.map (·.domain)).foldr ProofKernel.Term.pi expected}).isOk

  let secondPost : Proverb.TypedPostcondition := {
    condition := .lam (c "Bool") (.lam (c "Bool") (.lam (c "Nat") (c "True"))),proof := c "True.intro"}
  let branchAgain : FnDecl := {
    name := "branchAgain",params := [{name := "choice",mode := .val,ty := .bool},
      {name := "other",mode := .val,ty := .bool}],ret := .int 32,typedPostcondition := some secondPost
    body := some (blk [.var "answer" (.int 32),
      .caseE (.copy (.loc "choice")) (.cons "true" [] (.assign (.loc "answer") (.use (.nat 7)))
        (.cons "false" [] (.assign (.loc "answer") (.use (.nat 9))) .nil)),.skip,
      .caseE (.copy (.loc "other")) (.cons "true" [] (blk [.skip,.assign (.loc "answer") (.use (.nat 13))])
        (.cons "false" [] (blk [.skip,.assign (.loc "answer") (.use (.nat 17))]) .nil)),
      .ret (.copy (.loc "answer")) []])}
  let branchPath : TypedPostcondition.StatementPath := List.replicate 3 .seqRight ++ [.seqLeft]
  let repeatedEvents : List ProofControl.Event := [
    {boundary := {path := [],phase := .before},kind := .enter 0 1},
    {boundary := {path := List.replicate 2 .seqRight ++ [.seqLeft],phase := .before},kind := .proofSite 200},
    {boundary := {path := branchPath ++ [.arm "true",.seqLeft],phase := .before},kind := .proofSite 201},
    {boundary := {path := branchPath ++ [.arm "false",.seqLeft],phase := .before},kind := .proofSite 202},
    {boundary := {path := List.replicate 4 .seqRight,phase := .before},kind := .proofSite 203}]
  let .ok repeatedRaw := ProofControl.derive env [] branchAgain secondPost repeatedEvents [] [] {} [] true
    | throw (IO.userError "repeated branch raw plan did not derive")
  let repeatedAt (id : Nat) := repeatedRaw.points.filter (·.id == id)
  let .ok firstJoin := mergeConditional env [] (repeatedAt 200)
    | throw (IO.userError "first repeated-branch join did not derive")
  let .ok initial := (FlowState.mk firstJoin (repeatedAt 200)).applyEvent env []
      (.boundProof 800 firstJoin.point.source.facts[0]!.type firstJoin.point.source.facts[0]!.proof)
    | throw (IO.userError "first repeated-branch equation did not bind")
  for (id,tag) in [(201,true),(202,false)] do
    let literal := c (if tag then "Bool.true" else "Bool.false")
    let .ok joined := initial.joined.extend env []
        {origin := .sourceJoinValue 200 "captured", domain := c "Bool"}
        (initial.predecessors.map fun _ => literal)
      | throw (IO.userError "could not capture the same Boolean on each predecessor")
    let .ok arm := ({initial with joined} : FlowState).enterBranch env [] (repeatedAt id)
      | throw (IO.userError "branch with a literal-valued capture did not check")
    let domain := arm.joined.point.kernel.telescope.getLast!.domain
    require "the constructor in a guard equation stays literal when another capture has its value"
      (match domain with | .app _ rhs => rhs == literal | _ => false)
  let .ok trueArm := initial.enterBranch env [] (repeatedAt 201)
    | throw (IO.userError "persistent true arm did not derive")
  let .ok falseArm := initial.enterBranch env [] (repeatedAt 202)
    | throw (IO.userError "persistent false arm did not derive")
  let ending (tag : Bool) := (repeatedAt 203).filter fun point =>
    point.kernel.telescope.any (·.origin == .branchGuard branchPath tag)
  let .ok trueDone := trueArm.advanceStraight env [] (ending true)
    | throw (IO.userError "persistent true arm continuation did not derive")
  let .ok falseDone := falseArm.advanceStraight env [] (ending false)
    | throw (IO.userError "persistent false arm continuation did not derive")
  let .ok rejoined := joinContinuations env [] [trueDone,falseDone] (repeatedAt 203)
    | throw (IO.userError "second persistent join did not derive")
  require "a second join retains the old source telescope and all four actual predecessor paths"
    (rejoined.joined.point.kernel.telescope.take 4 == firstJoin.point.kernel.telescope &&
      rejoined.joined.point.kernel.telescope.length == 6 && rejoined.joined.edges.length == 4 &&
      rejoined.joined.point.source.facts.any (·.origin == .named 800))
  for fact in rejoined.joined.point.source.facts do
    let lemma : SourceLemma := {
      domains := rejoined.joined.point.kernel.telescope.map (·.domain),goal := fact.type,proof := fact.proof}
    let actual ← rejoined.joined.edges.mapM fun edge => do
      let .ok goal := substitute edge.arguments fact.type | throw (IO.userError "rejoined fact substitution failed")
      pure ({domains := edge.domains,arguments := edge.arguments,goal} : Predecessor)
    require "composed source equations independently check on every nested predecessor"
      (instantiate env [] lemma actual).isOk
  require "joining continuations cannot omit one actual path"
    (!(joinContinuations env [] [trueDone,falseDone] ((repeatedAt 203).drop 1)).isOk)
  require "joining continuations cannot duplicate one path in place of another"
    (!(joinContinuations env [] [trueDone,falseDone] ((repeatedAt 203).set 1 (repeatedAt 203)[0]!)).isOk)
  let extraPremise := {trueDone with joined := {trueDone.joined with edges := trueDone.joined.edges.map fun edge =>
    {edge with
      domains := edge.domains ++ [.constant "True" []]
      arguments := edge.arguments.map (fun term =>
        (substitute ((List.range edge.domains.length).map fun i => ProofKernel.Term.bound (edge.domains.length-i)) term).toOption.get!)}}}
  require "a composed edge cannot name an actual predecessor while adding a private premise"
    (!(joinContinuations env [] [extraPremise,falseDone] (repeatedAt 203)).isOk)

  for (throughComparison,ordered) in [(false,false),(true,false),(true,true)] do
    let scalarPost : Proverb.TypedPostcondition := {
      condition := .lam (c "Bool") (.lam (c "Bool") (c "True")),proof := c "True.intro"}
    let statements := [Stmt.var "negated" .bool,.var "unrelated" (.int 32),
      .caseE (.copy (.loc "b"))
        (.cons "true" [] (blk [.assign (.loc "negated") (.use (.bool false)),.assign (.loc "unrelated") (.use (.nat 7))])
          (.cons "false" [] (blk [.assign (.loc "negated") (.use (.bool true)),.assign (.loc "unrelated") (.use (.nat 9))]) .nil)),
      .skip] ++
      (if throughComparison then [Stmt.var "condition" .bool,
        .assign (.loc "condition") (.prim (if ordered then "lt" else "eq")
          (.copy (.loc (if ordered then "unrelated" else "negated")))
          (if ordered then .nat 8 else .bool false))] else []) ++
      [.caseE (.copy (.loc (if throughComparison then "condition" else "negated")))
        (.cons "true" [] (.ret (.copy (.loc "b")) []) (.cons "false" [] .skip .nil)),
       .ret (.copy (.loc "b")) []]
    let scalar : FnDecl := {
      name := "guardedJoin",params := [{name := "b",mode := .val,ty := .bool}]
      ret := .bool,typedPostcondition := some scalarPost,body := some (blk statements)}
    let site (index : Nat) : TypedPostcondition.StatementPath :=
      List.replicate index .seqRight ++ (if index+1 < statements.length then [.seqLeft] else [])
    let casePath := site (statements.length-2)
    let events : List ProofControl.Event := [
      {boundary := {path := [],phase := .before},kind := .enter 0 1},
      {boundary := {path := site 3,phase := .before},kind := .proofSite 300},
      {boundary := {path := casePath,phase := .before},kind := .proofSite 301},
      {boundary := {path := casePath ++ [.arm "false"],phase := .before},kind := .proofSite 302}]
    let .ok raw := ProofControl.derive env [] scalar scalarPost events [] [] {} [] true
      | throw (IO.userError "guard-dependent conditional facts did not derive")
    let points (id : Nat) := raw.points.filter (·.id == id)
    let .ok first := mergeConditional env [] (points 300)
      | throw (IO.userError "guard-dependent conditional source join did not derive")
    let .ok comparison := (FlowState.mk first (points 300)).advanceStraight env [] (points 301)
      | throw (IO.userError "guard-dependent comparison continuation did not derive")
    let .ok selected := comparison.enterBranch env [] (points 302)
      | throw (IO.userError "guard-dependent source branch did not derive")
    let relevant := if ordered then "unrelated" else "negated"
    let irrelevant := if ordered then "negated" else "unrelated"
    let some equation := selected.joined.point.source.facts.find? (·.origin == .joinValue 300 relevant)
      | throw (IO.userError "conditional Bool equation disappeared")
    let .ok named := selected.applyEvent env [] (.boundProof 901 equation.type equation.proof)
      | throw (IO.userError "control equation named copy did not check")
    let .ok copied := named.applyEvent env [] (.proved 902 equation.type equation.proof)
      | throw (IO.userError "control equation anonymous copy did not check")
    let .ok outside := copied.applyEvent env [] (.leave 1)
      | throw (IO.userError "control equation lexical cleanup failed")
    require "a surviving actual guard retains its checked conditional Bool definition transitively"
      (outside.joined.point.source.facts.any (·.origin == .joinValue 300 relevant) &&
        outside.joined.point.source.facts.length == (if throughComparison then 3 else 2))
    require "control dependency retention does not export unrelated joins or source proof copies"
      (!(outside.joined.point.source.facts.any (·.origin == .joinValue 300 irrelevant)) &&
        !(outside.joined.point.source.facts.any (·.origin == .named 901)) &&
        !(outside.joined.point.source.facts.any (·.origin == .anonymous 902)))
  let namedPoints ← raw.points.mapM fun point => do
    let .ok value := point.kernel.capture "answer" | throw (IO.userError "named capture unavailable")
    let .ok source := point.source.eventAt env [] (point.kernel.telescope.map (·.domain))
      (.boundProof 910 (eq value value) (refl value)) | throw (IO.userError "named proof invalid")
    pure {point with source}
  let .ok namedJoin := mergeNamed env [] namedPoints
    | throw (IO.userError "changing named proofs did not merge")
  let some joinedNamed := namedJoin.point.source.facts.find? (·.origin == .named 910)
    | throw (IO.userError "joined named proof lost")
  let .ok value := namedJoin.point.kernel.capture "answer" | throw (IO.userError "joined capture unavailable")
  require "the joined named template refers to the actual joined value"
    (joinedNamed.type == eq value value)
  let namedLemma : SourceLemma := {
    domains := namedJoin.point.kernel.telescope.map (·.domain),goal := joinedNamed.type,proof := joinedNamed.proof}
  let namedEdges ← namedJoin.edges.mapM fun edge => do
    let .ok goal := substitute edge.arguments joinedNamed.type | throw (IO.userError "named image unavailable")
    pure ({domains := edge.domains,arguments := edge.arguments,goal} : Predecessor)
  require "all actual predecessor witnesses discharge one named source proof"
    (instantiate env [] namedLemma namedEdges).isOk
  let badPoints := namedPoints.modify 1 fun point => {point with source := {point.source with
    facts := point.source.facts.map fun fact => if fact.origin == .named 910 then {fact with proof := c "True.intro"} else fact}}
  require "a malformed named witness on one arm rejects even when unused"
    (!(mergeNamed env [] badPoints).isOk)
  let missing := namedPoints.modify 1 fun point => {point with source := {point.source with facts := []}}
  let .ok missingJoin := mergeNamed env [] missing | throw (IO.userError "one-arm fact join failed")
  require "one-arm named facts do not become common evidence"
    (!(missingJoin.point.source.facts.any (·.origin == .named 910)))
  let .ok inside := namedJoin.point.source.eventAt env [] (namedJoin.point.kernel.telescope.map (·.domain)) (.enter 1 4)
    | throw (IO.userError "kept update scope missing")
  let .ok updated := replaceNamed inside env [] (namedJoin.point.kernel.telescope.map (·.domain))
    910 (eq (.nat "11") (.nat "11")) (refl (.nat "11")) | throw (IO.userError "named update failed")
  let .ok outside := updated.eventAt env [] (namedJoin.point.kernel.telescope.map (·.domain)) (.leave 4)
    | throw (IO.userError "updated scope exit failed")
  require "a nested named update retains its original owner and survives scope exit"
    (outside.facts.any fun fact => fact.origin == .named 910 && fact.owner == 1 && fact.type == eq (.nat "11") (.nat "11"))
  require "a named update cannot claim a stale witness proves the current template"
    (!(replaceNamed outside env [] (namedJoin.point.kernel.telescope.map (·.domain))
      910 (eq (.nat "11") (.nat "12")) (refl (.nat "11"))).isOk)
  let valuePoints ← raw.points.mapM fun point => do
    let .ok captured := point.kernel.capture "answer" | throw (IO.userError "logical binding capture unavailable")
    let .ok source := point.source.eventAt env [] (point.kernel.telescope.map (·.domain))
      (.boundValue 911 (c "Nat") captured) | throw (IO.userError "named logical value invalid")
    pure {point with source}
  let .ok valueJoin := mergeNamed env [] valuePoints | throw (IO.userError "logical bindings did not join")
  let some retained := valueJoin.point.source.facts.find? (·.origin == .namedValue 911)
    | throw (IO.userError "joined logical binding lost")
  let sourceValue : SourceLemma := {
    domains := valueJoin.point.kernel.telescope.map (·.domain),goal := retained.type,proof := retained.proof}
  let valueEdges := valueJoin.edges.map fun edge =>
    ({domains := edge.domains,arguments := edge.arguments,goal := c "Nat"} : Predecessor)
  require "named logical bindings can be instantiated at every actual predecessor"
    (instantiateValue env [] sourceValue valueEdges).isOk
  let wrongValueEdges := valueEdges.modify 1 fun edge => {edge with goal := c "Bool"}
  require "a logical binding cannot have a different type on one predecessor"
    (!(instantiateValue env [] sourceValue wrongValueEdges).isOk)
  require "a logical value cannot serve as a proof at the same site"
    (!(instantiate env [] sourceValue valueEdges).isOk)
  require "a proof cannot reuse the identifier of a live logical value"
    (!(valueJoin.point.source.eventAt env [] sourceValue.domains
      (.boundProof 911 (c "True") (c "True.intro"))).isOk)
  let reclassified := valuePoints.modify 1 fun point => {point with source := {point.source with
    facts := point.source.facts.map fun fact => if fact.origin == .namedValue 911 then
      {fact with origin := .named 911,type := c "True",proof := c "True.intro"} else fact}}
  require "a shared logical binding cannot change to proof evidence on one predecessor"
    (!(mergeNamed env [] reclassified).isOk)
  IO.println "proof-join: checked source lemma transport, dependent telescopes and capture rejection controls passed"
