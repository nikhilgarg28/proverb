import Proverb.Litmus

namespace Proverb.GenericLitmus
open Litmus

def identity : GenericFnDecl := {
  parameters := [{name := "T",discard := false}]
  definition := {
    name := "identity"
    params := [{name := "x",mode := .val,ty := .param "T"}]
    ret := .param "T"
    givesP := [eq (tv "result") (tv "x")]
    body := some (.ret (mv "x") [])} }

private def mainReturning (t : Ty) (r : RVal) : FnDecl := {
  name := "main",ret := t
  body := some (.seq (letv "answer" t r) (.ret (mv "answer") [])) }

def identityProgram : Program := {
  genericFns := [identity]
  fns := [mainReturning u32 (.instance (.function "identity" [u32] []) [.val (.nat 37)] [] [])] }

private def abstractCopy (copy : Bool) : Program := {
  genericFns := [{
    parameters := [{name := "T",copy}]
    definition := {
      name := "copy"
      params := [{name := "x",mode := .shr,ty := .param "T"}]
      ret := .param "T"
      body := some (.ret (cp "x") [])}}]
  fns := [{name := "main",body := some retU}] }

private def discardParam (discard : Bool) : Program := {
  genericFns := [{
    parameters := [{name := "T",discard}]
    definition := {
      name := "discard"
      params := [{name := "x",mode := .val,ty := .param "T"}]
      body := some (.seq (.drop (.loc "x")) retU)}}]
  fns := [{name := "main",body := some retU}] }

def wrapper : GenericStructDecl := {
  parameters := [{name := "T",discard := false}]
  definition := {name := "Wrap",fields := [("value",.param "T")]} }

def unwrap : GenericFnDecl := {
  parameters := [{name := "T",discard := false}]
  definition := {
    name := "unwrap"
    params := [{name := "x",mode := .val,ty := .apply "Wrap" [.param "T"] []}]
    ret := .param "T"
    body := some (.seq (.unpack "x") (.ret (.move (.field "x" "value")) []))} }

private def unwrapProgram : Program := {
  genericStructs := [wrapper]
  genericFns := [unwrap]
  fns := [{name := "main",ret := u32,body := some (
    .seq (letv "wrapped" (.apply "Wrap" [u32] [])
      (.construct (.apply "Wrap" [u32] []) [("value",.nat 42)]))
    (.seq (letv "answer" u32
      (.instance (.function "unwrap" [u32] []) [.val (mv "wrapped")] [] []))
      (.ret (mv "answer") [])))}] }

private def getTrait : TraitDecl := {
  name := "Get"
  members := [{definition := {
    name := "get",params := [{name := "self",mode := .shr,ty := .param "Self"}]
    ret := u32}}] }

private def getImpl : ImplDecl := {
  name := "get-u32",application := {name := "Get",receiver := u32}
  members := [{definition := {
    name := "get",params := [{name := "value",mode := .shr,ty := u32}],ret := u32
    body := some (.ret (cp "value") [])}}] }

private def getGeneric : GenericFnDecl := {
  parameters := [{name := "T",discard := false}]
  bounds := [{name := "Get",receiver := .param "T"}]
  definition := {
    name := "get_generic",params := [{name := "x",mode := .shr,ty := .param "T"}],ret := u32
    body := some (.seq (letv "result" u32 (.instance
      (.member {name := "Get",receiver := .param "T"} "get" [] []) [.shr (.loc "x")] [] []))
      (.ret (mv "result") []))} }

private def dispatchProgram : Program := {
  traits := [getTrait],impls := [getImpl],genericFns := [getGeneric]
  fns := [{name := "main",ret := u32,body := some (
    .seq (letv "x" u32 (.use (.nat 65)))
      (.seq (letv "answer" u32 (.instance (.function "get_generic" [u32] [])
        [.shr (.loc "x")] [] [])) (.ret (mv "answer") [])))}] }

private def defaultContract : Program := Id.run do
  let guarantee := [eq (tv "result") (.nat 42)]
  let defaultMember := { getTrait.members.head! with definition := {
    getTrait.members.head!.definition with givesP := guarantee, body := some (.ret (.nat 42) []) } }
  return { dispatchProgram with
    traits := [{getTrait with members := [defaultMember]}]
    impls := [{getImpl with members := []}]
    genericFns := [{getGeneric with definition := {getGeneric.definition with givesP := guarantee}}] }

private def declarationNamespaces : Program := {
  traits := [getTrait],impls := [getImpl]
  genericFns := [{parameters := [{name := "T",discard := false}],definition := {
    name := "get-u32::get",ret := u32,body := some (.ret (.nat 1) [])}}]
  fns := [{name := "main",ret := u32,body := some (
    .seq (letv "ordinary" u32 (.instance (.function "get-u32::get" [u32] []) [] [] []))
    (.seq (letv "value" u32 (.use (.nat 42)))
    (.seq (letv "member" u32 (.instance (.member {name := "Get",receiver := u32} "get" [] [])
      [.shr (.loc "value")] [] []))
    (.seq (letv "answer" u32 (.prim "add" (cp "ordinary") (cp "member")))
      (.ret (mv "answer") [])))))}] }

private def genericAddress : Program := {
  genericFns := [{identity with definition := {identity.definition with givesP := []}}]
  fns := [{name := "main",ret := u32,body := some (
    .seq (letv "f" (.fnPtr [(.val,u32)] u32)
      (.use (.fnInstance (.function "identity" [u32] []))))
    (.seq (letv "answer" u32 (.callPtr (cp "f") [.val (.nat 42)]))
      (.ret (mv "answer") [])))}] }

private def enumChoice : Program := {
  genericEnums := [{parameters := [{name := "T"}],definition := {
    name := "Choice",variants := [("Empty",[]),("Value",[.param "T"])],plain := true}}]
  genericFns := [{parameters := [{name := "T"}],definition := {
    name := "choose",params := [
      {name := "value",mode := .val,ty := .apply "Choice" [.param "T"] []},
      {name := "fallback",mode := .val,ty := .param "T"}],ret := .param "T",
    body := some (.caseE (mv "value") (
      .cons "Empty" [] (.ret (mv "fallback") [])
      (.cons "Value" ["payload"]
        (.seq (.drop (.loc "fallback")) (.ret (mv "payload") [])) .nil)))}}]
  fns := [{name := "main",ret := u32,body := some (
    .seq (letv "present" (.apply "Choice" [u32] [])
      (.variant (.apply "Choice" [u32] []) "Value" [.nat 42]))
    (.seq (letv "answer" u32 (.instance (.function "choose" [u32] [])
      [.val (mv "present"),.val (.nat 7)] [] []))
    (.seq (letv "absent" (.apply "Choice" [.bool] [])
      (.variant (.apply "Choice" [.bool] []) "Empty" []))
    (.seq (letv "enabled" .bool (.instance (.function "choose" [.bool] [])
      [.val (mv "absent"),.val (.bool true)] [] []))
      (ite (cp "enabled") (.ret (mv "answer") []) (.ret (.nat 0) []))))))}] }

private def borrowedTag : Program := {
  genericEnums := enumChoice.genericEnums
  genericFns := [{parameters := [{name := "T"}],definition := {
    name := "inspect", params := [⟨"value", .shr, .apply "Choice" [.param "T"] []⟩], ret := u32,
    body := some (.casePlace .shr (.loc "value") (.cons "Value" [] (.ret (.nat 42) [])
      (.cons "Empty" [] (.ret (.nat 0) []) .nil)))}}]
  fns := [mainFn u32 [
    letv "empty" (.apply "Choice" [.unit] []) (.variant (.apply "Choice" [.unit] []) "Empty" []),
    letv "present" (.apply "Choice" [u32] []) (.variant (.apply "Choice" [u32] []) "Value" [.nat 7]),
    letv "a" u32 (.instance (.function "inspect" [.unit] []) [.shr (.loc "empty")] [] []),
    letv "b" u32 (.instance (.function "inspect" [u32] []) [.shr (.loc "present")] [] []),
    letv "zero" .bool (.prim "eq" (cp "a") (.nat 0)), ite (cp "zero") (.ret (mv "b") []) (.ret (.nat 1) [])]] }

private def genericPayloadSelector (mode : Mode) : Program :=
  let packet (element : Ty) := Ty.apply "Packet" [element] []
  let arg := if mode == .shr then Arg.shr (.loc "p") else Arg.val (mv "p")
  { genericEnums := [{parameters := [{name := "T"}], definition := {
      name := "Packet", plain := true, variants := [("Pair",[.param "T",.param "T"])]}}]
    genericFns := [{parameters := [{name := "T"}], definition := {
      name := "select", params := [⟨"input",mode,packet (.param "T")⟩],
      retMode := .shr, ret := .param "T",
      body := some (.casePlace .shareBound (.loc "input")
        (.cons "Pair" ["first","second"] (.returnPlace (.loc "second") []) .nil))}}]
    fns := [mainFn u32 [
      letv "p" (packet u32) (.variant (packet u32) "Pair" [.nat 7,.nat 42]),
      .holdCallInstance "view" (.function "select" [u32] []) [arg] [] [],
      letv "answer" u32 (.use (cp "view")), .release "view", .ret (mv "answer") [] ]] }

private def binderCapture : Program := {
  structs := [{name := "S",fields := [],plain := true}]
  traits := [{
    name := "Family",parameters := [{name := "A"}]
    members := [{parameters := [{name := "B"}],definition := {
      name := "convert",params := [{name := "b",mode := .val,ty := .param "B"}],
      ret := .param "A"}}]}]
  impls := [{
    name := "family",parameters := [{name := "B"}]
    application := {name := "Family",receiver := .named "S",types := [.param "B"]}
    members := [{parameters := [{name := "A"}],definition := {
      name := "convert",params := [{name := "b",mode := .val,ty := .param "A"}],
      ret := .param "A",body := some (.ret (mv "b") [])}}]}]
  fns := [mainReturning u32 (.instance
    (.member {name := "Family",receiver := .named "S",types := [u32]} "convert" [.bool] [])
    [.val (.bool true)] [] [])] }

private def memberRenamed : Program := {
  binderCapture with
  impls := [{
    name := "family",parameters := [{name := "B"}]
    application := {name := "Family",receiver := .named "S",types := [.param "B"]}
    members := [{parameters := [{name := "A"}],definition := {
      name := "convert",params := [{name := "b",mode := .val,ty := .param "A"}],
      ret := .param "B",body := some .abort}}]}]
  fns := [{name := "main",body := some retU}] }

private def logicalBinder (hasProof : Bool) : Program := {
  structs := [{name := "S",fields := [],plain := true}]
  traits := [{
    name := "F",indices := ["k"]
    members := [{definition := {
      name := "demand",params := [{name := "x",mode := .val,ty := u32}],
      needsP := [eq (tv "k") (tv "x")]}}]}]
  genericFns := [{
    bounds := [{name := "F",receiver := .named "S",indices := [tv "$generic 0"]}]
    definition := {
      name := "caller",lparams := ["$generic 0"]
      needsP := if hasProof then [eq (tv "$generic 0") (.nat 7)] else []
      body := some (.seq (letv "done" .unit (.instance
        (.member {name := "F",receiver := .named "S",indices := [tv "$generic 0"]}
          "demand" [] []) [.val (.nat 7)] [] [])) retU)}}]
  fns := [{name := "main",body := some retU}] }

private def recursiveCall (growing : Bool) (address : Bool := false) : Program := {
  genericStructs := [wrapper]
  genericFns := [{parameters := [{name := "T",discard := false}],definition := {
    name := "recursive",body := some (
      let arg := if growing then Ty.apply "Wrap" [.param "T"] [] else .param "T"
      let target := CallTarget.function "recursive" [arg] []
      .seq (if address then
        letv "pointer" (.fnPtr [] .unit) (.use (.fnInstance target))
      else letv "value" .unit (.instance target [] [] [])) retU)}}]
  fns := [{name := "main",body := some retU}] }

private def memberGrowth (inTrait : Bool) : Program := Id.run do
  let parameter : TypeParameter := {name := "T",discard := false}
  let app : TraitApplication := {name := "Chain", receiver := u32, types := if inTrait then [.param "T"] else []}
  let next : TraitApplication := {app with types := if inTrait then [.apply "Wrap" [.param "T"] []] else []}
  let member : GenericFnDecl := {parameters := (if inTrait then [] else [parameter]), definition := {name := "walk"}}
  return {
    genericStructs := [wrapper]
    traits := [{name := "Chain",parameters := (if inTrait then [parameter] else []),members := [member]}]
    impls := [{
      name := "chain-u32"
      parameters := if inTrait then [parameter] else []
      application := app
      members := [{member with definition := {member.definition with body := some (
        .seq (letv "value" .unit (.instance (.member next "walk"
          (if inTrait then [] else [.apply "Wrap" [.param "T"] []]) []) [] [] [])) retU)}}]}]
    fns := [{name := "main",body := some retU}] }

private def recursiveLayout : Program := {
  genericStructs := [wrapper,{
    parameters := [{name := "T",discard := false}]
    definition := {name := "Nest",fields := [("next",.ptr (.apply "Nest" [.apply "Wrap" [.param "T"] []] []))]}}]
  fns := [{name := "main",body := some retU}] }

private def shapeEvidence (copy : Bool) : Program := Id.run do
  let app : TraitApplication := {name := "ShapeFamily",receiver := .named "S"}
  let box := Ty.apply "EvidenceBox" [] []
  return {
    structs := [{name := "S",fields := [],plain := true}]
    traits := [{name := "ShapeFamily",associated := [{name := "Out",copy}]}]
    impls := [{name := "family-s",application := app,associated := [{name := "Out",value := u32}]}]
    genericStructs := [{bounds := [app],definition := {
      name := "EvidenceBox",copy := true,
      fields := [("value",.assoc "ShapeFamily" (.named "S") [] [] "Out" [])]}}]
    fns := [{name := "seed_concrete_shape",params := [{name := "x",mode := .shr,ty := box}],body := some retU},
      {name := "main",body := some retU}]
    genericFns := [{parameters := [{name := "Unused",discard := false}],bounds := [app],definition := {
      name := "copy_abstract",params := [{name := "x",mode := .shr,ty := box}],ret := box,
      body := some (.ret (cp "x") [])}}] }

private def scopeIdentity (marked address exit : Bool) : Program := Id.run do
  let name := if exit then "scope_exit" else "scope_enter"
  let target := CallTarget.function name [u32] []
  return {
    scopes := if marked then [("scope_enter","scope_exit")] else []
    genericFns := [{parameters := [{name := "T",discard := false}],definition := {name,body := some retU}}]
    fns := [{name := "main",body := some (
      .seq (if address then letv "pointer" (.fnPtr [] .unit) (.use (.fnInstance target))
        else letv "result" .unit (.instance target [] [] [])) retU)}] }

private inductive ScopeExitCase where
  | correct | wrongDeed | reusedName | effects

private def scopeExit (which : ScopeExitCase) (genericCaller := false) : Program := Id.run do
  let deed := Ty.perm "Gate" (.nat 0)
  let issue : FnDecl := {
    name := "issue", permissionStep := true, trusted := some "test ledger issues a gate deed",
    gives := [("deed", deed)] }
  let spend : FnDecl := {
    name := "spend", permissionStep := true, trusted := some "test ledger consumes a gate deed",
    needs := [⟨"deed", .val, deed⟩] }
  let held : List Param := [⟨"place", .shr, .param "T"⟩]
  let enter : FnDecl := {
    name := "open_gate", params := held, ret := .param "T", gives := [("deed", deed)],
    body := some (.seq (.step issue.name [] ["t"]) (.ret (cp "place") ["t"])) }
  let finish : FnDecl := {
    name := "close_gate", params := held, needs := [⟨"t", .val, deed⟩],
    body := some (.seq (.step spend.name [.own "t"] []) (match which with
      | .effects => .abort
      | _ => retU)) }
  let t := if genericCaller then Ty.param "T" else u32
  let enterTarget := CallTarget.function enter.name [t] []
  let exitTarget := CallTarget.function finish.name [t] []
  let exit := fun name => letv "done" .unit (.instance exitTarget [.shr (.loc "held")] [.own name] [])
  let cleanup := match which with
    | .correct | .effects => [exit "pinned"]
    | .wrongDeed => [.step issue.name [] ["other"], exit "other", .end_ "done", exit "pinned"]
    | .reusedName => [exit "pinned", .end_ "done", .step issue.name [] ["pinned"], exit "pinned"]
  let body := blk ((if genericCaller then [] else [letv "x" u32 (.use (.nat 42))]) ++
      [.hold "held" .shr (.loc "x"),
      .enterInstance "inside" enterTarget exitTarget "held" ["pinned"]] ++ cleanup ++
      [.release "held", .ret (mv "inside") []])
  let worker : FnDecl := {name := "run_gate", params := [⟨"x", .shr, t⟩], ret := t, body := some body}
  let main := if genericCaller then
    mainFn u32 [letv "input" u32 (.use (.nat 42)),
      letv "answer" u32 (.instance (.function worker.name [u32] []) [.shr (.loc "input")] [] []),
      .ret (mv "answer") []]
    else {name := "main", ret := u32, body := some body}
  let generic := [enter, finish] ++ (if genericCaller then [worker] else [])
  return {
    perms := [("Gate", true)], scopes := [(enter.name, finish.name)]
    genericFns := generic.map fun definition =>
      { parameters := [{ name := "T", copy := true, discard := false }], definition }
    fns := [issue, spend, main] }

private def scopeExitCases : List Test :=
  [{name := "a scope exits by consuming its pinned deed", rule := "core.check.enter.pinned",
    accept := true, prog := scopeExit .correct, run := some (.returned "42")},
   {name := "an unpinned permission with the same type cannot exit a scope", rule := "core.check.enter.pinned",
    accept := false, prog := scopeExit .wrongDeed},
   {name := "reusing a deed name cannot exit an already exited hold", rule := "core.check.enter.pinned",
    accept := false, prog := scopeExit .reusedName},
   {name := "an ordinary scope exit executes its checked body", rule := "core.dyn.steps",
    accept := true, prog := scopeExit .effects, run := some .aborted},
   {name := "a generic caller executes the ordinary scope body's returned value", rule := "core.dyn.steps",
    accept := true, prog := scopeExit .correct true, run := some (.returned "42")},
   {name := "a generic caller keeps an effectful unit scope exit", rule := "core.dyn.steps",
    accept := true, prog := scopeExit .effects true, run := some .aborted}]

private def associatedDispatch (promised : Bool := true) (implemented : Bool := true) : Program := Id.run do
  let out := fun t => Ty.assoc "Factory" t [] [] "Out" []
  let reader := fun t => TraitApplication.mk "Read" t [] []
  return {
    traits := [{name := "Read",members := [{definition := {
      name := "read",params := [{name := "self",mode := .val,ty := .param "Self"}],ret := u32}}]},
      {name := "Factory",associated := [{name := "Out",bounds := if promised then [reader (out (.param "Self"))] else []}],
        members := [{definition := {name := "make",ret := out (.param "Self")}}]}]
    impls := [{
      name := "factory-bool",application := {name := "Factory",receiver := .bool}
      associated := [{name := "Out",value := u32}]
      members := [{definition := {name := "make",ret := u32,body := some (.ret (.nat 42) [])}}]}] ++
      (if implemented then [{name := "read-u32",application := reader u32,members := [{definition := {
        name := "read",params := [{name := "value",mode := .val,ty := u32}],ret := u32,
        body := some (.ret (mv "value") [])}}]}] else [])
    genericFns := [{
      parameters := [{name := "T"}],bounds := [{name := "Factory",receiver := .param "T"}]
      definition := {name := "create",ret := u32,body := some (
        .seq (letv "value" (out (.param "T"))
          (.instance (.member {name := "Factory",receiver := .param "T"} "make" [] []) [] [] []))
        (.seq (letv "answer" u32
          (.instance (.member (reader (out (.param "T"))) "read" [] []) [.val (mv "value")] [] []))
          (.ret (mv "answer") [])))}}]
    fns := [mainReturning u32 (.instance (.function "create" [.bool] []) [] [] [])] }

private def normalizedDeclaredBound (same : Bool := true) : Program := Id.run do
  let read := fun (receiver argument : Ty) => TraitApplication.mk "Get" receiver [argument] []
  let output := Ty.assoc "Family" .bool [] [] "Out" []
  let get := {getGeneric with bounds := [read (.param "T") u32],definition := {
    getGeneric.definition with body := some (.seq (letv "result" u32 (.instance
      (.member (read (.param "T") u32) "get" [] []) [.shr (.loc "x")] [] []))
      (.ret (mv "result") []))}}
  return {
    traits := [{getTrait with parameters := [{name := "A"}]},
      {name := "Family",associated := [{name := "Out"}]}]
    impls := [{getImpl with application := read u32 u32},{
      name := "family-bool"
      application := {name := "Family",receiver := .bool}
      associated := [{name := "Out",value := if same then u32 else .bool}]}]
    genericFns := [get,{
      parameters := [{name := "T",discard := false}]
      bounds := [read (.param "T") output]
      definition := {
        name := "forward",params := [{name := "x",mode := .shr,ty := .param "T"}],ret := u32
        body := some (.seq (letv "result" u32 (.instance (.function "get_generic" [.param "T"] [])
          [.shr (.loc "x")] [] [])) (.ret (mv "result") []))}}]
    fns := [{name := "main",ret := u32,body := some (
      .seq (letv "x" u32 (.use (.nat 42)))
      (.seq (letv "answer" u32 (.instance (.function "forward" [u32] []) [.shr (.loc "x")] [] []))
      (.ret (mv "answer") [])))}] }

private def targetIdentity (width : Nat) (fixed : Bool) (both : Bool := false) : Program := Id.run do
  let t := Ty.targetInt width false
  let targetImpl : ImplDecl := {
    name := "get-usize"
    application := { name := "Get", receiver := t }
    members := [{definition := {
      name := "get", params := [{name := "x",mode := .shr,ty := t}]
      ret := u32, body := some (.ret (.nat 42) [])}}] }
  let fixedImpl : ImplDecl := {
    name := "get-fixed"
    application := { name := "Get", receiver := .int width }
    members := [{definition := {
      name := "get", params := [{name := "x",mode := .shr,ty := .int width}]
      ret := u32, body := some (.ret (.nat 7) [])}}] }
  let valueTy := if fixed then Ty.int width else t
  let value := if fixed then Operand.integer width false 1 else .targetInteger width false 1
  return {
    traits := [getTrait]
    impls := [targetImpl] ++ (if both then [fixedImpl] else [])
    genericFns := [getGeneric]
    fns := [{
      name := "main", ret := u32
      body := some (.seq (letv "x" valueTy (.use value))
        (.seq (letv "answer" u32 (.instance (.function "get_generic" [valueTy] []) [.shr (.loc "x")] [] []))
          (.ret (mv "answer") [])))}] }

private def indexedBox (key : String) : Ty := .apply "Keyed" [u32] [.const key]

private def keyed : GenericStructDecl := {
  parameters := [{name := "T"}], indices := ["key"],
  definition := {name := "Keyed", fields := [("value", .param "T")], plain := true} }

private def indexedRead (matching : Bool) : Program :=
  let ty := indexedBox (if matching then "left" else "right")
  let read : FnDecl := {
    name := "read"
    params := [{name := "box", mode := .shr, ty := indexedBox "left"}]
    ret := u32
    body := some (.ret (.copy (.field "box" "value")) []) }
  let main : FnDecl := {
    name := "main"
    ret := u32
    body := some (blk [
      letv "box" ty (.construct ty [("value", .nat 42)]),
      letv "other" (indexedBox "extra") (.construct (indexedBox "extra") [("value", .nat 0)]),
      letv "answer" u32 (.call "read" [.shr (.loc "box")] [] []),
      .ret (mv "answer") []]) }
  {genericStructs := [keyed], fns := [read, main]}

private def indexedEnum : Program :=
  let ty : Ty := .apply "Tagged" [u32] [.const "key"]
  { genericEnums := [{
      parameters := [{name := "T"}], indices := ["key"]
      definition := {name := "Tagged", variants := [("Some", [.param "T"])], plain := true} }]
    fns := [{
      name := "main", ret := u32
      body := some (blk [
        letv "item" ty (.variant ty "Some" [.nat 42]),
        .caseE (mv "item") (.cons "Some" ["value"] (.ret (mv "value") []) .nil)]) }] }

private def indexedFunction (matching : Bool) : Program :=
  let value : Ty := .apply "Keyed" [.param "T"] [tv "key"]
  let argument := indexedBox (if matching then "call-key" else "other-key")
  let result := indexedBox "call-key"
  { genericStructs := [keyed]
    genericFns := [{
      parameters := [{name := "T"}]
      definition := {
        name := "forward"
        lparams := ["key"]
        params := [{name := "input", mode := .val, ty := value}]
        ret := value
        body := some (.ret (mv "input") []) } }]
    fns := [{
      name := "main", ret := u32
      body := some (blk [
        letv "source" argument (.construct argument [("value", .nat 42)]),
        letv "answer" result (.instance (.function "forward" [u32] [.const "call-key"])
          [.val (mv "source")] [] []),
        .ret (.copy (.field "answer" "value")) []]) }] }

private def sharedLifetime (wrongKey : Bool) (escape : Bool := false)
    (modelClaim : Option String := none) (invalidContract : Bool := false) : Program :=
  let key := tv "k"
  let refTy := Ty.indexed "LibraryRef" [key]
  let alive := Ty.perm "Deed" (.app (.const "std::lifetime::exclusive stake") key)
  let held := [{ name := "place", mode := Mode.shr, ty := u32 }]
  let begin : FnDecl := {
    name := "scope_begin", trusted := some "Lend held", intrinsic := some .beginSharedLifetime
    params := held, lresults := ["k"], ret := refTy, gives := [("alive",alive)],
    givesP := if modelClaim.isSome then [eq (sharedReferent (tv "result")) (tv "place")] else [] }
  let finish : FnDecl := {
    name := "scope_finish", trusted := some "End", intrinsic := some .endSharedLifetime
    params := held, lparams := ["k"], needs := [{name := "alive", mode := .val, ty := alive}] }
  let read : FnDecl := {
    name := "read_ref", trusted := some "Read", intrinsic := some .readSharedRef
    params := [{name := "r", mode := .val, ty := refTy}], lparams := ["k"],
    needs := [{name := "alive", mode := .shr, ty := alive}], ret := u32,
    givesP := if invalidContract then [eq (tv "result") (.nat 7)] else
      if modelClaim.isSome then [eq (tv "result") (sharedReferent (tv "r"))] else [] }
  { structs := [{
      name := "LibraryRef", sharedReference := true, copy := true, plain := true
      fields := [("pointer",.ptr u32)]}]
    scopes := [(begin.name, finish.name)]
    perms := [("Deed",true)]
    fns := [begin,finish,read,{
      name := "main", ret := u32
      body := some (blk ([
        letv "x" u32 (.use (.nat 42)), letv "y" u32 (.use (.nat 7)),
        .hold "held_x" .shr (.loc "x"), .enter "r" begin.name "held_x" ["alive"],
        .hold "held_y" .shr (.loc "y"), .enter "s" begin.name "held_y" ["other_alive"],
        letv "answer" u32 (.call read.name [.val (cp "r")] [.shr (if wrongKey then "other_alive" else "alive")] [])] ++
        (modelClaim.toList.map fun referent => prove (eq (tv "answer") (tv referent))) ++ [
        letv "uy" .unit (.call finish.name [.shr (.loc "held_y")] [.own "other_alive"] []),
        if escape then .skip else .end_ "s",
        .release "held_y",
        .end_ "r",
        letv "ux" .unit (.call finish.name [.shr (.loc "held_x")] [.own "alive"] []),
        .release "held_x",
        .ret (mv "answer") []])) }] }

private def genericSharedLifetime (wrongKey : Bool) : Program :=
  let scalar := Ty.param "T"
  let key := tv "k"
  let refTy := Ty.apply "LibraryRef" [scalar] [key]
  let alive := Ty.perm "Deed" (.app (.const "std::lifetime::exclusive stake") key)
  let held := [{ name := "place", mode := Mode.shr, ty := scalar }]
  let begin : FnDecl := {
    name := "scope_begin", trusted := some "Lend held", intrinsic := some .beginSharedLifetime
    params := held, lresults := ["k"], ret := refTy, gives := [("alive",alive)] }
  let finish : FnDecl := {
    name := "scope_finish", trusted := some "End", intrinsic := some .endSharedLifetime
    params := held, lparams := ["k"], needs := [{name := "alive", mode := .val, ty := alive}] }
  let read : FnDecl := {
    name := "read_ref", trusted := some "Read", intrinsic := some .readSharedRef
    params := [{name := "r", mode := .val, ty := refTy}], lparams := ["k"],
    needs := [{name := "alive", mode := .shr, ty := alive}], ret := scalar }
  let start := CallTarget.function begin.name [u32] []
  let endX := CallTarget.function finish.name [u32] [tv "leftKey"]
  let endY := CallTarget.function finish.name [u32] [tv "rightKey"]
  let nested := Ty.apply "Slot" [Ty.apply "LibraryRef" [u32] [tv "leftKey"]] []
  { genericStructs := [{
      parameters := [{name := "T", discard := false}], indices := ["k"]
      definition := {
        name := "LibraryRef", sharedReference := true, copy := true, plain := true
        fields := [("pointer",.ptr scalar)] }},
      { parameters := [{name := "T"}], definition := {name := "Slot", plain := true, fields := [("value", scalar)]} }]
    genericFns := [
      {parameters := [{name := "T", discard := false}], definition := begin},
      {parameters := [{name := "T", discard := false}], definition := finish},
      {parameters := [{name := "T", copy := true}], definition := read}]
    scopes := [(begin.name, finish.name)]
    perms := [("Deed",true)]
    fns := [{
      name := "main", ret := u32
      body := some (blk [
        letv "x" u32 (.use (.nat 42)), letv "y" u32 (.use (.nat 7)),
        .hold "held_x" .shr (.loc "x"), .enterInstance "r" start endX "held_x" ["leftKey","alive"],
        .hold "held_y" .shr (.loc "y"), .enterInstance "s" start endY "held_y" ["rightKey","other_alive"],
        letv "holder" nested (.construct nested [("value",cp "r")]),
        letv "answer" u32 (.instance (.function read.name [u32] [tv "leftKey"])
          [.val (.copy (.field "holder" "value"))] [.shr (if wrongKey then "other_alive" else "alive")] []),
        .end_ "s",
        letv "uy" .unit (.instance endY [.shr (.loc "held_y")] [.own "other_alive"] []),
        .release "held_y",
        .drop (.loc "holder"), .end_ "holder", .end_ "r",
        letv "ux" .unit (.instance endX [.shr (.loc "held_x")] [.own "alive"] []),
        .release "held_x",
        .ret (mv "answer") []]) }] }

private inductive MutableScopeCase
  | write | sharedParent | aliasAnchor | staleProof | copyReference | freeze | rekeyFreeze
  | afterDeath | beforeDeath | wrongDeathKey | falseEndContract
  deriving BEq

private def mutableLifetime (test : MutableScopeCase) : Program :=
  let key := tv "k"
  let refTy := Ty.indexed "LibraryRefMut" [key]
  let alive := Ty.perm "Deed" (.app (.const "std::lifetime::exclusive stake") key)
  let held := [{ name := "place", mode := Mode.shr, ty := u32 }]
  let begin : FnDecl := {
    name := "scope_begin_mut", trusted := some "Lend held", intrinsic := some .beginMutableLifetime
    params := held, lresults := ["k"], ret := refTy, gives := [("alive",alive)] }
  let finish : FnDecl := {
    name := "scope_finish_mut", trusted := some "End", intrinsic := some .endMutableLifetime
    params := held, lparams := ["k"], needs := [{name := "alive", mode := .val, ty := alive}]
    givesP := if [.afterDeath, .beforeDeath, .wrongDeathKey, .falseEndContract].contains test then
      [deadLifetime (if test == .falseEndContract then .const "other" else key)] else [] }
  let openRef : FnDecl := {
    name := "open_ref_mut", trusted := some "Open", intrinsic := some .borrowMutableRef
    params := [{name := "r", mode := .mut, ty := refTy}], lparams := ["k"],
    needs := [{name := "alive", mode := .shr, ty := alive}], retMode := .mut, ret := u32 }
  let shared := Ty.indexed "LibraryRef" [key]
  let freeze : FnDecl := {
    name := "freeze_ref_mut", trusted := some "Freeze", intrinsic := some .freezeMutableRef
    params := [{name := "r", mode := .val, ty := refTy}], lparams := ["k"],
    ret := if test == .rekeyFreeze then .indexed "LibraryRef" [.const "other"] else shared }
  let read : FnDecl := {
    name := "read_frozen", trusted := some "Read", intrinsic := some .readSharedRef
    params := [{name := "r", mode := .val, ty := shared}], lparams := ["k"],
    needs := [{name := "alive", mode := .shr, ty := alive}], ret := u32 }
  let freezeBody := if test == .freeze || test == .rekeyFreeze then [
      letv "frozen" (.indexed "LibraryRef" [tv "key"]) (.call freeze.name [.val (mv "r")] [] []),
      letv "read_back" u32 (.call read.name [.val (cp "frozen")] [.shr "alive"] []),
      .end_ "frozen"] else []
  let forbidden := if test == .aliasAnchor then [letv "alias_value" u32 (.use (cp "anchor"))]
    else if test == .copyReference then [letv "copy" (.indexed "LibraryRefMut" [tv "key"]) (.use (cp "r"))]
    else []
  { structs := [{
      name := "LibraryRefMut", mutableReference := true, plain := true
      fields := [("pointer",.ptr u32)]},
      { name := "LibraryRef", sharedReference := true, copy := true, plain := true
        fields := [("pointer", .ptr u32)] }]
    scopes := [(begin.name, finish.name)]
    perms := [("Deed",true)]
    fns := [begin,finish,openRef,freeze,read,{
      name := "main", ret := u32
      body := some (blk ([
        letv "x" u32 (.use (.nat 5)),
        .hold "parent" (if test == .sharedParent then .shr else .mut) (.loc "x"),
        .hold "anchor" .shr (.loc "parent"),
        .enter "r" begin.name "anchor" ["key","alive"]] ++ forbidden ++ [
        .holdCall "access" openRef.name [.mut (.loc "r")] [.shr "alive"] [],
        .drop (.loc "access"),
        .assign (.loc "access") (.use (.nat 42)),
        .release "access"] ++ freezeBody ++ [
        .end_ "r",
        if test == .beforeDeath then prove (deadLifetime (tv "key")) else .skip,
        letv "done" .unit (.call finish.name [.shr (.loc "anchor")] [.own "alive"] []),
        if test == .afterDeath then prove (deadLifetime (tv "key"))
        else if test == .wrongDeathKey then prove (deadLifetime (.const "other")) else .skip,
        .release "anchor", .release "parent",
        if test == .staleProof then prove (eq (tv "x") (.nat 5)) else .skip,
        .ret (mv (if test == .freeze then "read_back" else "x")) []])) }] }

private def sharedAccessor (releaseFirst : Bool) : Program :=
  let prog := genericSharedLifetime false
  let scalar := Ty.param "T"
  let key := tv "k"
  let borrowed := Ty.perm "Deed" (.app (.const "std::lifetime::exclusive stake") key)
  let accessor : GenericFnDecl := {
    parameters := [{name := "T", discard := false}]
    definition := {
      name := "borrow_ref", trusted := some "Read yields a shared place", intrinsic := some .borrowSharedRef
      lparams := ["k"], params := [{name := "r",mode := .val,ty := .apply "LibraryRef" [scalar] [key]}]
      needs := [{name := "alive",mode := .shr,ty := borrowed}], retMode := .shr, ret := scalar } }
  let cell := Ty.named "Cell"
  let start := CallTarget.function "scope_begin" [cell] []
  let finish := CallTarget.function "scope_finish" [cell] [tv "key"]
  let read := CallTarget.function "borrow_ref" [cell] [tv "key"]
  { prog with
    structs := [{name := "Cell", plain := true, fields := [("value",u32)]}]
    genericFns := prog.genericFns ++ [accessor]
    fns := [{
      name := "main", ret := u32
      body := some (blk [
        letv "cell" cell (.struct "Cell" [("value",.nat 42)]),
        .hold "loan" .shr (.loc "cell"),
        .enterInstance "r" start finish "loan" ["key","alive"],
        .holdCallInstance "view" read [.val (cp "r")] [.shr "alive"] [],
        letv "answer" u32 (.use (.copy (.field "view" "value"))),
        if releaseFirst then .release "view" else .skip,
        .end_ "r",
        letv "closed" .unit (.instance finish [.shr (.loc "loan")] [.own "alive"] []),
        if releaseFirst then .skip else .release "view",
        .release "loan",
        .ret (mv "answer") []]) }] }

private def sharedRange : Program :=
  let prog := sharedAccessor true
  let element := Ty.param "T"
  let input := Ty.array element 2
  let view := Ty.slice element
  let key := tv "key"
  let start := CallTarget.function "scope_begin" [view] []
  let finish := CallTarget.function "scope_finish" [view] [key]
  let read := CallTarget.function "borrow_ref" [view] [key]
  let rangeLen : GenericFnDecl := {
    parameters := [{name := "T"}]
    definition := {
      name := "range_len", ret := u32
      params := [{name := "items", mode := .shr, ty := input}]
      body := some (blk [
        letv "hi" u32 (.use (.nat 2)),
        .hold "range" .shr (.range (.loc "items") (.lit 1) (.loc "hi")),
        .drop (.loc "hi"),
        .assign (.loc "hi") (.use (.nat 1)),
        .enterInstance "ref" start finish "range" ["key", "alive"],
        .holdCallInstance "view" read [.val (cp "ref")] [.shr "alive"] [],
        letv "size" u32 (.len (.loc "view")),
        .release "view", .end_ "ref",
        letv "closed" .unit (.instance finish [.shr (.loc "range")] [.own "alive"] []),
        .release "range",
        .ret (mv "size") []]) } }
  { prog with
    structs := [], genericFns := prog.genericFns ++ [rangeLen]
    fns := [{name := "main", ret := u32, body := some (blk [
      letv "array" (.array u32 2) (.array [.nat 41, .nat 42]),
      letv "size" u32 (.instance (.function "range_len" [u32] []) [.shr (.loc "array")] [] []),
      .ret (mv "size") []])}] }

private def indexedPermission (matching : Bool) : Program := {
  perms := [("Own", true)]
  genericStructs := [{
    indices := ["key"]
    definition := {
      name := "TaggedDeed"
      fields := [("stamp", u32), ("own", .perm "Own" (tv "key"))]
      invariants := [eq (tv "key") (.nat 7)] } }]
  fns := [{
    name := "exchange", lparams := ["stamp", "other"],
    needs := [{name := "deed", mode := .val, ty := .perm "Own" (tv (if matching then "stamp" else "other"))}],
    needsP := [eq (tv "stamp") (.nat 7)],
    gives := [("returned", .perm "Own" (tv "stamp"))],
    body := some (blk [
      .var "box" (.apply "TaggedDeed" [] [tv "stamp"]),
      .assign (.field "box" "stamp") (.use (.nat 42)),
      .put (.field "box" "own") "deed",
      .pack "box",
      letv "done" .unit (.call "touch" [.mut (.field "box" "stamp")] [] []),
      .unpack "box",
      .take "saved" (.field "box" "own"),
      .end_ "box",
      .ret .unit ["saved"]])},
    {name := "touch", params := [{name := "stamp", mode := .mut, ty := u32}],
      body := some (blk [.drop (.loc "stamp"), .assign (.loc "stamp") (.use (.nat 7)), retU])},
    {name := "main", body := some retU}] }

#guard (checkProgram (indexedPermission true)).isOk
#guard match checkProgram (indexedPermission false) with
  | .error e => e.startsWith "exchange: pack box: field own holds"
  | .ok _ => false

private def permissionFieldRoundTrip (borrowed : Bool) : Program := Id.run do
  let key := tv "k"
  let owned := Ty.perm "Deed" (Term.app (.const "std::lifetime::exclusive stake") key)
  let holder := Ty.apply "Envelope" [] [key]
  let build : FnDecl := {
    name := "build", lparams := ["k"], ret := holder,
    needs := [{name := "permission", mode := .val, ty := owned}], body := some (blk [
      .var "envelope" holder, .unpack "envelope",
      .assign (.field "envelope" "data") (.use (.nat 42)),
      .put (.field "envelope" "permission") "permission",
      .pack "envelope", .ret (mv "envelope") []]) }
  let extract : FnDecl := {
    name := "extract", ret := u32, lparams := ["k"],
    params := [{name := "envelope", mode := if borrowed then .shr else .val, ty := holder}],
    gives := [("permission", owned)], body := some (blk [
      .destruct "envelope", .take "permission" (.field "envelope" "permission"),
      letv "data" u32 (.use (.copy (.field "envelope" "data"))),
      .end_ "envelope", .ret (mv "data") ["permission"]]) }
  let closed := Ty.perm "Deed" (Term.app (.const "std::lifetime::exclusive stake") (.const "envelope key"))
  let mint : FnDecl := {
    name := "mintEnvelope", permissionStep := true, trusted := some "fixture supplies one permission",
    gives := [("permission", closed)] }
  let redeem : FnDecl := {
    name := "redeemEnvelope", permissionStep := true, trusted := some "fixture consumes one permission",
    needs := [{ name := "permission", mode := .val, ty := closed }] }
  let main : FnDecl := {
    name := "main", ret := u32, body := some (if borrowed then .ret (.nat 42) [] else blk [
      .step "mintEnvelope" [] ["input"],
      letv "box" (.apply "Envelope" [] [.const "envelope key"]) (.call "build" [] [.own "input"] []),
      letv "data" u32 (.call "extract" [.val (mv "box")] [] ["output"]),
      .step "redeemEnvelope" [.own "output"] [], .ret (mv "data") []]) }
  let shape : GenericStructDecl := {
    indices := ["k"], definition := {
      name := "Envelope", linear := true, fields := [("data", u32), ("permission", owned)] } }
  return {perms := [("Deed", true)], genericStructs := [shape], fns := [build, extract, mint, redeem, main]}

private def permissionStepProgram (ordinary : Bool) (hasEffect : Bool) : Program :=
  let base := sharedLifetime false
  let permit := Ty.perm "Deed" (.app (.const "std::lifetime::exclusive stake") (tv "key"))
  let needs : List Param := [{ name := "p", mode := .shr, ty := permit }]
  let check : FnDecl := {
    name := "check", permissionStep := !ordinary, needs := needs, lparams := ["key"],
    body := some (if hasEffect then .abort else retU) }
  let main : FnDecl := {
    name := "main", ret := u32, body := some (blk [
      letv "x" u32 (.use (.nat 42)), .hold "view" .shr (.loc "x"),
      .enter "r" "scope_begin" "view" ["alive"],
      .step "check" [.shr "alive"] [],
      .end_ "r",
      letv "done" .unit (.call "scope_finish" [.shr (.loc "view")] [.own "alive"] []),
      .release "view",
      .ret (mv "x") []]) }
  { base with fns := (base.fns.filter (·.name != "main")) ++ [check, main] }

private inductive PermissionTransferCase
  | roundTrip | runtimeRoundTrip | returnBorrowed | reuseConsumed | wrongIndex | leaveOwned
  deriving BEq

private def permissionTransfer (test : PermissionTransferCase) : Program :=
  let permit := Ty.perm "Deed" (.app (.const "std::lifetime::exclusive stake") (tv "key"))
  let needs : List Param := [{ name := "p", mode := .val, ty := permit }]
  let gives := [("returned", permit)]
  let relay : FnDecl := {
    name := "relay", permissionStep := true,
    lparams := ["key"], needs, gives, body := some (.ret .unit ["p"]) }
  let caller : FnDecl := {
    name := "caller", permissionStep := test != .runtimeRoundTrip,
    lparams := ["key"],
    needs := if test == .returnBorrowed then needs.map (fun p => {p with mode := .shr}) else needs,
    gives := if test == .wrongIndex then [("returned", .perm "Deed"
        (.app (.const "std::lifetime::exclusive stake") (.const "other")))]
      else if test == .leaveOwned then [] else gives,
    body := some (if test == .returnBorrowed then .ret .unit ["p"]
      else blk ([.step relay.name [.own "p"] ["out"]] ++
        (if test == .reuseConsumed then [.step relay.name [.own "p"] ["again"]] else []) ++
        [.ret .unit (if test == .leaveOwned then [] else ["out"])])) }
  if test == .runtimeRoundTrip then
    let closed := Ty.perm "Deed" (.app (.const "std::lifetime::exclusive stake") (.const "fixture key"))
    let mint : FnDecl := {
      name := "mint", permissionStep := true,
      trusted := some "fixture supplies one permission", gives := [("p", closed)] }
    let redeem : FnDecl := {
      name := "redeem", permissionStep := true,
      trusted := some "fixture consumes one permission", needs := [{ name := "p", mode := .val, ty := closed }] }
    let main : FnDecl := {
      name := "main", ret := u32, body := some (blk [
      .step "mint" [] ["input"],
      letv "value" .unit (.call "caller" [] [.own "input"] ["output"]),
      .step "redeem" [.own "output"] [], .ret (.nat 42) []]) }
    { perms := [("Deed", true)], fns := [relay, caller, mint, redeem, main] }
  else
    let main : FnDecl := { name := "main", ret := u32, body := some (.ret (.nat 42) []) }
    { perms := [("Deed", true)], fns := [relay, caller, main] }

private inductive PermissionBranchCase
  | terminalArms | survivingArm | disagree

private def permissionBranch (test : PermissionBranchCase) : Program :=
  let terminal (name : String) := blk [
    .step "relay" [.own "p"] [name], .ret .unit [name]]
  let branch yes no := Stmt.caseE (.bool true) (.cons "true" [] yes (.cons "false" [] no .nil))
  let body := match test with
    | .terminalArms => branch (terminal "yes") (terminal "no")
    | .survivingArm => blk [branch (terminal "yes") .skip, .ret .unit ["p"]]
    | .disagree => blk [
        branch (.step "relay" [.own "p"] ["yes"]) .skip, .ret .unit ["p"]]
  let base := permissionTransfer .runtimeRoundTrip
  { base with fns := base.fns.map fun f =>
    if f.name == "caller" then { f with body := some body } else f }

private inductive PermissionLoopCase
  | preserve | differentBackedge | differentExits

private def permissionLoop (test : PermissionLoopCase) : Program :=
  let transfer := .step "relay" [.own "p"] ["replacement"]
  let branch (yes no : Stmt) := Stmt.caseE (.bool true) (.cons "true" [] yes (.cons "false" [] no .nil))
  let iteration := match test with
    | .preserve => branch (.brk "L") (.cont "L")
    | .differentBackedge => branch (.brk "L") (blk [transfer, .cont "L"])
    | .differentExits => branch (.brk "L") (blk [transfer, .brk "L"])
  let body := blk [.loop "L" iteration, .ret .unit ["p"]]
  let base := permissionTransfer .runtimeRoundTrip
  { base with fns := base.fns.map fun f =>
    if f.name == "caller" then { f with body := some body } else f }

private def permissionMatch (different : Bool) : Program :=
  let ty := Ty.named "Choice"
  let choice : EnumDecl := {
    name := "Choice", variants := [("Exit", []), ("Keep", [.int 32]), ("Other", [])],
    plain := true }
  let exit := blk [.step "relay" [.own "p"] ["exiting"], .ret .unit ["exiting"]]
  let keep := if different then .step "relay" [.own "p"] ["left"] else .skip
  let arms := Arms.cons "Exit" [] exit
    (.cons "Keep" [] keep (.cons "Other" [] .skip .nil))
  let body := blk [letv "choice" ty (.enum "Choice" "Keep" [.nat 7]),
    .casePlace (.borrow .shr) (.loc "choice") arms, .end_ "choice", .ret .unit ["p"]]
  let base := permissionTransfer .runtimeRoundTrip
  { base with enums := [choice], fns := base.fns.map fun f =>
    if f.name == "caller" then { f with body := some body } else f }

private inductive CharterInstanceCase
  | transfer | wrongIndex | runtimeTarget | cycle

private def permissionStepInstance (test : CharterInstanceCase) : Program :=
  let base := permissionTransfer .runtimeRoundTrip
  let relay := (base.fn? "relay").get!
  let parameters : List TypeParameter := [{ name := "Carrier" }]
  let target (ty : Ty) (key : Term) := CallTarget.function relay.name [ty] [key]
  let relay := match test with
    | .runtimeTarget => { relay with permissionStep := false }
    | .cycle => { relay with body := some (blk [
        .stepInstance (target (.param "Carrier") (tv "key")) [.own "p"] ["out"], .ret .unit ["out"]]) }
    | _ => relay
  let key := match test with
    | .wrongIndex => Term.const "different key"
    | _ => tv "key"
  let body := blk [.stepInstance (target .bool key) [.own "p"] ["out"], .ret .unit ["out"]]
  { base with
    genericFns := [{ parameters, definition := relay }]
    fns := (base.fns.filter (·.name != "relay")).map fun f =>
      if f.name == "caller" then { f with body := some body } else f }

private def charterDecl : TraitDecl := {
    name := "Charter", charter := true, logicalModels := ["Self"]
    logicalInterface := some LogicalWitness.charterInterface }

private def charterProgram (traits : List TraitDecl) : Program :=
  {traits, fns := [{name := "main", ret := u32, body := some (.ret (.nat 42) [])}]}

def createInput (count : Nat) (value : ProofKernel.Term) (passProof : Bool) : Program :=
  let program := charterProgram [charterDecl]
  let context : Generics.Scope := {
    parameters := [{name := "R"}], bounds := [{name := charterDecl.name, receiver := .param "R"}] }
  -- R, its Charter witness, then distinct stakes of R. The proof
  -- in scope is about the first stake.
  let values := (List.range count).map fun i => ProofKernel.Term.bound (i + 1)
  let result : Except String ProofKernel.Definition := do
    let (_, validityOfA) ← LogicalWitness.createRequirement program context values (.param "R") (.bound (count - 1))
    let (domains, requirement) ← LogicalWitness.createRequirement program context
      (values ++ [validityOfA]) (.param "R") value
    let proof := if passProof then .bound 0 else .constant "True.intro" []
    return {name := "create-input", type := domains.foldr .pi requirement, value := domains.foldr .lam proof}
  match result with
  | .ok definition => {program with logicalDefinitions := [definition]}
  | .error message => panic! message

private abbrev LT := ProofKernel.Term

private def assetModel : ProofKernel.Definition := {
  name := "CharterAsset"
  type := .pi (.sort 1) (.sort 1)
  value := .lam (.sort 1) (.constant "Nat" [])
  opaqueBody := true }

private def deedCharterDecl : TraitDecl :=
  {charterDecl with charterAsset := some assetModel.name}

private def instantiateOne (argument : LT) (body : LT) : LT :=
  let rec go (depth : Nat) : LT → LT
    | .bound index =>
      if index == depth then LogicalWitness.liftTerm depth argument
      else .bound (if index > depth then index - 1 else index)
    | .app f x => .app (go depth f) (go depth x)
    | .lam d b => .lam (go depth d) (go (depth + 1) b)
    | .pi d b => .pi (go depth d) (go (depth + 1) b)
    | .letE d v b => .letE (go depth d) (go depth v) (go (depth + 1) b)
    | t => t
  go 0 body

private def charterUnit : LT := .constant "PUnit" [1]
private def unitPiece : LT := .constant "PUnit.unit" [1]

private def proofApps (name : String) (levels : List ProofKernel.Univ) (arguments : List LT) : LT :=
  arguments.foldl ProofKernel.Term.app (.constant name levels)

private def charterTestWitness (model : LT) (fields : List LT) : Except String LT := do
  let rec pack (type : LT) : List LT → Except String LT
    | [] => pure (.constant "True.intro" [])
    | value :: rest => do
      let .app (.app (.constant "PSigma" levels) domain) (.lam binder body) := type
        | throw "malformed Charter test witness"
      let tail ← pack (instantiateOne value body) rest
      return proofApps "PSigma.mk" levels [domain,.lam binder body,value,tail]
  let .lam _ body := LogicalWitness.charterInterface | throw "malformed Charter test family"
  pack (instantiateOne model body) fields

/-- The unit's implementation of `Charter`, field by field in
`LogicalWitness.charterInterface`'s order. -/
def unitCharterFields : List LT :=
  let equal value := proofApps "Eq" [1] [charterUnit, unitPiece, value]
  let reflexive := proofApps "Eq.refl" [1] [charterUnit, unitPiece]
  let unique value := proofApps "PUnit.rec" [0,1]
    [.lam charterUnit (equal (.bound 0)), reflexive, value]
  let overUnit := ProofKernel.Term.lam charterUnit
  [overUnit (overUnit unitPiece), overUnit (equal (.bound 0)), unitPiece,
    overUnit (overUnit reflexive), overUnit (overUnit (overUnit reflexive)),
    overUnit (unique (.bound 0)), overUnit (overUnit (.lam (equal unitPiece) (unique (.bound 2)))),
    reflexive]

def unitCharterWitness : Except String LT :=
  charterTestWitness charterUnit unitCharterFields

private def deedBool : LT := .constant "Bool" []
private def deedFalse : LT := .constant "Bool.false" []
private def deedTrue : LT := .constant "Bool.true" []
private def boolEqual (a b : LT) : LT := proofApps "Eq" [1] [deedBool,a,b]
private def boolRefl (a : LT) : LT := proofApps "Eq.refl" [1] [deedBool,a]
private def boolJoinOp : LT := .lam deedBool (.lam deedBool (
  proofApps "Bool.rec" [1] [.lam deedBool deedBool, .bound 0, deedTrue, .bound 1]))
def boolJoin (a b : LT) : LT := .app (.app boolJoinOp a) b

private def boolForall (goal : List LT → LT) (values : List LT) (arity : Nat) : LT :=
  match arity with
  | 0 => goal values
  | n + 1 => .pi deedBool (boolForall goal (values.map (LogicalWitness.liftTerm 1) ++ [.bound 0]) n)
termination_by arity

private def boolLaw (sides : List LT → LT × LT) (values : List LT) (arity : Nat) : LT :=
  match arity with
  | 0 => boolRefl (sides values).1
  | n + 1 =>
    let goal (xs : List LT) := boolEqual (sides xs).1 (sides xs).2
    let motive := ProofKernel.Term.lam deedBool (boolForall goal (values.map (LogicalWitness.liftTerm 2) ++ [.bound 0]) n)
    let branch (value : LT) := LogicalWitness.liftTerm 1 (boolLaw sides (values ++ [value]) n)
    .lam deedBool (proofApps "Bool.rec" [0] [motive,branch deedFalse,branch deedTrue,.bound 0])
termination_by arity

/-- `bool`'s implementation of `Charter`, field by field in
`LogicalWitness.charterInterface`'s order. -/
def boolCharterFields : List LT :=
  let comm (xs : List LT) := (boolJoin xs[0]! xs[1]!, boolJoin xs[1]! xs[0]!)
  let assoc (xs : List LT) := (boolJoin (boolJoin xs[0]! xs[1]!) xs[2]!, boolJoin xs[0]! (boolJoin xs[1]! xs[2]!))
  let unit (xs : List LT) := (boolJoin xs[0]! deedFalse, xs[0]!)
  let joined := boolJoin (.bound 1) (.bound 0)
  [boolJoinOp, .lam deedBool (boolEqual (.bound 0) (.bound 0)), deedFalse,
    boolLaw comm [] 2, boolLaw assoc [] 3, boolLaw unit [] 1,
    .lam deedBool (.lam deedBool (.lam (boolEqual joined joined) (boolRefl (.bound 2)))), boolRefl deedFalse]

def boolCharterWitness : Except String LT :=
  charterTestWitness deedBool boolCharterFields

-- Transport True.intro along the proposed false = true equation, using a
-- motive whose instance at true is False.
def falseNotTrue : LT := .lam (boolEqual deedFalse deedTrue) (
  let discriminator := proofApps "Bool.rec" [1]
    [.lam deedBool (.sort 0), .constant "True" [], .constant "False" [], .bound 1]
  let motive := ProofKernel.Term.lam deedBool (.lam (boolEqual deedFalse (.bound 0)) discriminator)
  proofApps "Eq.rec" [0,1] [deedBool,deedFalse,motive,.constant "True.intro" [],deedTrue,.bound 0])

inductive DeedPairCase where
  | update | noFrame | wrongOld | wrongNew | stale | wrongCarrier
  | pair | alias | equalStakes | differentAssets | wrongProof | wrongConclusion | preservesAsset
  deriving BEq, Inhabited

def deedPairProgram (test : DeedPairCase) : Program := Id.run do
  let .ok witness := boolCharterWitness | panic! "malformed Boolean Charter fixture"
  let create value asset deed := Stmt.deedStep (.create .bool value (boolRefl value) asset deed)
  let split := Stmt.deedStep (.split "whole" (if test == .equalStakes then deedTrue else deedFalse)
    deedTrue "left" "right")
  let splitBody := [create deedTrue "asset" "whole", split]
  let verify value := Stmt.deedStep (.create .bool value (.term (.bound 0)) "another asset" "another deed")
  let frame := if test == .noFrame then boolRefl deedTrue else
    .lam deedBool (.lam (if test == .wrongOld then boolEqual deedTrue deedTrue
      else boolEqual (.bound 0) (.bound 0)) (if test == .wrongNew then .bound 0 else boolRefl deedTrue))
  let update := Stmt.deedStep (.update "left" (if test == .wrongCarrier then unitPiece else deedTrue) frame "updated")
  let pair := Stmt.deedStep (.validateTwo "left" (if test == .alias then "left" else "right")
    (.term (if test == .wrongProof then .constant "True.intro" [] else falseNotTrue)) "combined")
  let steps := match test with
    | .pair | .alias | .equalStakes | .wrongProof | .wrongConclusion =>
      splitBody ++ [pair,verify (if test == .wrongConclusion then deedFalse else deedTrue),
        .deedStep (.join "left" "right" "joined")]
    | .differentAssets => [create deedFalse "asset" "left", create deedTrue "other" "right", pair]
    | .preservesAsset => splitBody ++ [update,.deedStep (.join "updated" "right" "joined"),
        .deedStep (.validate "joined" "valid"), verify deedTrue]
    | _ => [create deedFalse "asset" "left", .deedStep (.validate "left" "before"), update,
        .deedStep (.validate (if test == .stale then "left" else "updated") "valid"), verify deedTrue]
  return {
    traits := [deedCharterDecl], logicalDefinitions := [assetModel]
    impls := [{
      name := "Boolean charter"
      application := {name := charterDecl.name, receiver := .bool}
      logicalWitness := some witness }]
    fns := [{name := "main", ret := u32, body := some (blk (steps ++ [.ret (.nat 42) []]))}] }

inductive DeedStepCase where
  | accept | missing | duplicateAsset | duplicateDeed | unrelatedProof | wrongCarrier
  | roundTrip | differentAssets | alias | consumed | wrongSplit
  deriving BEq, Inhabited

def deedStepProgram (test : DeedStepCase) : Program := Id.run do
  let .ok witness := unitCharterWitness | return charterProgram []
  let validity := [charterUnit,unitPiece].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
  let create asset deed := Stmt.deedStep (.create .unit unitPiece validity asset deed)
  let first := create "asset" "deed"
  let splitThenJoin := test == .roundTrip || test == .consumed || test == .wrongSplit
  let proof := Stmt.deedStep (.validate (if test == .missing then "asset"
    else if test == .roundTrip then "joined" else "deed") "valid")
  let second := .deedStep (.create .unit unitPiece
    (.term (if test == .unrelatedProof then .constant "True.intro" [] else .bound 0))
    (if test == .duplicateAsset then "asset" else "new asset")
    (if test == .duplicateDeed then "deed" else "new deed"))
  let first := if test == .wrongCarrier then
    .deedStep (.create .unit (.constant "Bool.true" []) validity "asset" "deed") else first
  let splitSteps := if test == .alias then [Stmt.deedStep (.join "deed" "deed" "joined")]
    else if splitThenJoin then [
      .deedStep (.split "deed" (if test == .wrongSplit then .constant "Bool.true" [] else unitPiece)
        unitPiece "first" "second"),
      .deedStep (.join "first" "second" "joined")]
    else []
  let finalSteps := if test == .differentAssets then [.deedStep (.join "deed" "new deed" "joined")] else []
  let body := blk ([first] ++ splitSteps ++ [proof,second] ++ finalSteps ++ [.ret (.nat 42) []])
  return {
    traits := [deedCharterDecl], logicalDefinitions := [assetModel]
    impls := [{
      name := "Unit charter"
      application := {name := charterDecl.name, receiver := .unit}
      logicalWitness := some witness }]
    fns := [{name := "main", ret := u32, body := some body}] }

inductive RuntimeDeedCase where
  | correct | wrongAsset | useAfterMove | untyped | erased | address | erasedReturn | entry | wrongRuntimeArgument
  deriving BEq

def runtimeDeedProgram (test : RuntimeDeedCase) (number := 42) : Program := Id.run do
  let base := deedStepProgram .accept
  let [main] := base.fns | panic! "expected a single entry"
  let some (.seq (.deedStep (.create carrier value validity asset deed)) _) := main.body
    | panic! "expected the original checked deed creation"
  let .ok (_, _, assetType) := LogicalWitness.deedDomains base {} [] carrier
    | panic! "expected an asset type"
  let deedType : DeedType := {carrier,asset := .bound 0,stake := value}
  let deedContract : DeedContract := {
    domains := [assetType],
    needs := [{name := "owned",mode := .val,ty := deedType}],
    results := [],gives := [deedType]}
  let receiverReturn := if test == .erasedReturn then .unit else .int 32
  let receiverBody := if test == .erasedReturn then Stmt.deedStep (.return_ [] ["owned"])
    else .ret (.copy (.loc "number")) ["owned"]
  let receiver : FnDecl := {
    name := "forward",params := [{name := "number",mode := .val,ty := .int 32}],
    ret := receiverReturn, deedContract := some deedContract, body := some receiverBody}
  let first := Stmt.deedStep (.create carrier value validity asset deed)
  let setup := if test == .wrongAsset then
    [first,.deedStep (.create carrier value validity "other asset" "other deed")]
  else [first]
  let output := Place.loc "answer"
  let input := [Arg.val (if test == .wrongRuntimeArgument then .bool true else .nat number)]
  let call := match test with
    | .address => Stmt.assign output (.use (.fnAddr "forward"))
    | .untyped => Stmt.assign output (.call "forward" input [] [])
    | .erased => Stmt.deedStep (.call "forward" [.bound 0] [.own deed] ["forwarded"])
    | _ => Stmt.deedStep (.runtimeCall output "forward" input [.bound 0] [.own deed] ["forwarded"])
  let inspect := match test with
    | .correct => [Stmt.deedStep (.validate "forwarded" "valid")]
    | .useAfterMove => [Stmt.deedStep (.validate deed "invalid reuse")]
    | _ => []
  let outputType := match test with
    | .address => Ty.fnPtr [(.val,.int 32)] (.int 32)
    | .erasedReturn => .unit
    | _ => .int 32
  let body := (setup ++ [Stmt.var "answer" outputType,call] ++ inspect ++ [Stmt.ret (.copy output) []]).foldr
    Stmt.seq .skip
  if test == .entry then
    return {base with fns := [{receiver with name := "main"}]}
  if test == .erasedReturn || test == .address then
    return {base with fns := [{main with body := some (blk (setup ++
      [Stmt.var "answer" outputType,call,.ret (.nat 42) []]))},receiver]}
  return {base with fns := [{main with body := some body},receiver]}

private def runtimeDeedCases : List Test :=
  [
    (RuntimeDeedCase.correct, "a runtime call transfers an owned deed with a data argument"),
    (.wrongAsset, "a runtime deed call requires the exact asset"),
    (.useAfterMove, "a runtime call consumes the transferred deed"),
    (.untyped, "an ordinary call cannot omit its deed arguments"),
    (.erased, "an erased call cannot invoke a runtime deed function"),
    (.address, "function pointers cannot bypass a runtime deed contract"),
    (.erasedReturn, "a runtime deed function cannot use an erased return"),
    (.entry, "the program entry cannot accept a deed contract"),
    (.wrongRuntimeArgument, "deed arguments cannot bypass runtime argument checks")
  ].map fun (test, name) => {
    name, rule := "perm.value", accept := test == .correct,
    prog := runtimeDeedProgram test, run := if test == .correct then some (.returned "42") else none
  }

private def runtimeExclusiveDeedCases : List Test := Id.run do
  let base := runtimeDeedProgram .correct
  let [main, observe] := base.fns | panic! "expected a runtime deed call"
  let some (.seq (.deedStep (.create carrier value validity asset deed)) _) := main.body
    | panic! "expected deed creation"
  let some contract := observe.deedContract | panic! "expected a deed contract"
  let [deedInput] := contract.needs | panic! "expected one deed input"
  let primary := {deedInput with mode := .mut}
  let validate name := Stmt.deedStep (.validate name "held validity")
  let test name (overlap wrongAsset accept : Bool) : Test :=
    let needs := primary :: if overlap then [{deedInput with name := "alias", mode := .shr}] else []
    let observe := {observe with
      deedContract := some {contract with needs, gives := []}
      body := some (blk [validate deedInput.name, .ret (.copy (.loc "number")) []])}
    let create first second := Stmt.deedStep (.create carrier value validity first second)
    let setup := [create asset deed] ++
      if wrongAsset then [create "second asset" "second deed"] else []
    let place := Place.loc "answer"
    let args := LArg.mut deed :: if overlap then [.shr deed] else []
    let call := Stmt.deedStep (.runtimeCall place observe.name [.val (.nat 42)] [.bound 0] args [])
    let body := blk (setup ++ [.var "answer" u32, call, validate deed, .ret (.copy place) []])
    {name, rule := "core.check.step", accept, prog := {base with fns := [{main with body := some body},observe]},
      run := if accept then some (.returned "42") else none}
  return [
    test "runtime deed calls preserve the deed after an exclusive loan" false false true,
    test "runtime deed calls reject overlapping exclusive loans" true false false,
    test "runtime exclusive deed arguments retain their asset identity" false true false]

private inductive DeedContractOutputCase where
  | valid | borrowed | consumed | differentKey | loop | loopBackedge | loopExits
  | forward | reuseForwarded | readForwarded | readConsumed
  deriving BEq

private def permissionOutputs (test : DeedContractOutputCase) : Program := Id.run do
  let base := deedStepProgram .accept
  let [main] := base.fns | panic! "expected one entry"
  let some (.seq creation _) := main.body | panic! "expected a creation"
  let .deedStep (.create carrier piece validity _ deed) := creation
    | panic! "expected a creation"
  let .ok (_, _, assetType) := LogicalWitness.deedDomains base {} [] carrier
    | panic! "expected an asset type"
  let input : DeedType := {carrier, stake := piece, asset := .bound 0}
  let output : DeedType := {input with asset :=
    if test == .differentKey then .bound 1 else .bound 0}
  let split := Stmt.deedStep (.split "permission" piece piece "left" "right")
  let loops := match test with
    | .loop | .loopBackedge | .loopExits =>
      let other := match test with
        | .loopBackedge => blk [split, .cont "outer"]
        | .loopExits => blk [split, .brk "outer"]
        | _ => .cont "outer"
      let choose := Stmt.caseE (.bool true)
        (.cons "true" [] (.brk "outer") (.cons "false" [] other .nil))
      [.loop "outer" (.loop "inner" choose)]
    | _ => []
  let relay : FnDecl := {
    name := "relay", ret := u32,
    params := [{name := "input", mode := .val, ty := u32}],
    deedContract := some {
      domains := if test == .differentKey then [assetType, assetType] else [assetType],
      needs := [{name := "permission", mode := if test == .borrowed then .shr else .val, ty := input}],
      results := [], gives := [output]}
    body := some (blk ([.deedStep (.validate "permission" "validity")] ++
      loops ++ (if test == .consumed then [split] else []) ++
      [.ret (.copy (.loc "input")) ["permission"]]))}
  let reads := test == .readForwarded || test == .readConsumed
  let forwards := test == .forward || test == .reuseForwarded || reads
  let some signature := relay.deedContract | panic! "expected one deed signature"
  let [permission] := signature.needs | panic! "expected one permission input"
  let observe := {relay with
    name := "observe",
    deedContract := some {signature with needs := [{permission with mode := .shr}], gives := []},
    body := some (blk [.deedStep (.validate "permission" "checked"), .ret (.copy (.loc "input")) []])}
  let observed := if reads then [Stmt.var "seen" u32,
    .deedStep (.runtimeCall (.loc "seen") observe.name [.val (.copy (.loc "answer"))]
      [.bound 0] [.shr (if test == .readConsumed then "permission" else "unnamed output")] [])] else []
  let forwarding := {relay with name := "forward", body := some (blk ([
    .var "answer" u32,
    .deedStep (.runtimeCall (.loc "answer") relay.name [.val (.copy (.loc "input"))]
      [.bound 0] [.own "permission"] ["unnamed output"])] ++ observed ++
    [.ret (.copy (.loc (if reads then "seen" else "answer")))
      [if test == .reuseForwarded then "permission" else "unnamed output"]]))}
  let callee := if forwards then forwarding.name else relay.name
  let call := Stmt.deedStep (.runtimeCall (.loc "answer") callee [.val (.nat 42)]
    (if test == .differentKey then [.bound 0, .bound 1] else [.bound 0])
    [if test == .borrowed then .shr deed else .own deed] ["returned"])
  let main := {main with body := some (blk (
    [creation] ++ (if test == .differentKey then [
      .deedStep (.create carrier piece validity "other asset" "other deed")] else []) ++
    [.var "answer" u32, call, .deedStep (.validate "returned" "returned validity"),
      .ret (.copy (.loc "answer")) []]))}
  return {base with fns := [main, relay] ++ (if forwards then [forwarding] else []) ++
    (if reads then [observe] else [])}


def deedContractOutputCases : List Test :=
  let cases : List (DeedContractOutputCase × String) := [
    (.valid, "an owned permission returns through a checked output slot"),
    (.borrowed, "a shared permission cannot satisfy an owned output slot"),
    (.consumed, "a consumed permission cannot satisfy an output slot"),
    (.differentKey, "an output slot requires the declared resource location"),
    (.loop, "nested loop edges preserve a returned primitive permission"),
    (.loopBackedge, "a backedge cannot consume a returned primitive permission"),
    (.loopExits, "breaks must agree on ownership of a returned primitive permission"),
    (.forward, "a relay forwards an unbound primitive permission output"),
    (.reuseForwarded, "a relay cannot return the permission consumed by its call"),
    (.readForwarded, "borrow a forwarded permission without consuming it"),
    (.readConsumed, "cannot borrow the consumed input of a forwarding call")]
  cases.map fun (which, name) =>
    let accept := which == .valid || which == .loop || which == .forward || which == .readForwarded
    { name, rule := "fn.contract.return", accept,
      run := if accept then some (.returned "42") else none,
      prog := permissionOutputs which }

private def erasedDeedContract (reuse : Bool) : Program := Id.run do
  let base := deedStepProgram .accept
  let [main] := base.fns | panic! "expected one entry"
  let some (.seq creation _) := main.body | panic! "expected a creation"
  let .deedStep (.create carrier stake _ _ deed) := creation | panic! "expected a creation"
  let .ok (_, _, asset) := LogicalWitness.deedDomains base {} [] carrier
    | panic! "expected an asset type"
  let ty : DeedType := {carrier, stake, asset := .bound 0}
  let signature : DeedContract := {
    domains := [asset], needs := [{name := "held", mode := .val, ty}], gives := [ty]}
  let carry : FnDecl := {
    name := "carry", ret := .unit, permissionStep := true, deedContract := some signature,
    body := some (.ret .unit ["held"])}
  let forward := {carry with name := "forward", body := some (blk [
    .deedStep (.call carry.name [.bound 0] [.own "held"] ["next"]),
    .ret .unit [if reuse then "held" else "next"]])}
  let main := {main with body := some (blk [creation,
    .deedStep (.call forward.name [.bound 0] [.own deed] ["returned"]),
    .deedStep (.validate "returned" "checked"), .ret (.nat 42) []])}
  return {base with fns := [main, carry, forward]}

def erasedDeedContractCases : List Test :=
  [(false, "erased calls forward an owned deed through contracts"),
    (true, "an erased return cannot reuse the consumed deed")].map fun (reuse, name) => {
      name, rule := "fn.contract.return", accept := !reuse,
      run := if reuse then none else some (.returned "42"), prog := erasedDeedContract reuse }

private def primitivePermissionSnapshot (consume : Bool) : Program := Id.run do
  let base := deedStepProgram .accept
  let [main] := base.fns | panic! "expected one entry"
  let some (.seq creation _) := main.body | panic! "expected a creation"
  let .deedStep (.create carrier stake _ _ deed) := creation | panic! "expected a creation"
  let .ok (_, _, asset) := LogicalWitness.deedDomains base {} [] carrier
    | panic! "expected an asset type"
  let ty : DeedType := {carrier, stake, asset := .bound 0}
  let unit : LT := .constant "PUnit" [1]
  let equality : LT := .app (.app (.app (.constant "Eq" [1]) unit) unitPiece) unitPiece
  let proof : LT := .app (.app (.constant "Eq.refl" [1]) unit) unitPiece
  let same : FnDecl := {
    name := "same snapshots", permissionStep := true,
    deedContract := some {
      domains := [asset],
      needs := [{name := "first", mode := .shr, ty}, {name := "second", mode := .shr, ty}],
      results := [equality], gives := [] },
    body := some (.deedStep (.return_ [proof] [])) }
  let split := Stmt.deedStep (.split deed stake stake "left" "right")
  let run := Stmt.deedStep (.call same.name [.bound 0] [.shr deed, .shr deed] ["equality"])
  let main := {main with body := some (blk ([creation] ++
    (if consume then [split] else []) ++ [run, .ret (.nat 42) []]))}
  return {base with fns := [main, same]}

private def primitiveSnapshotValue (wrongResult : Bool) : Program := Id.run do
  let base := primitivePermissionSnapshot false
  let [main, read] := base.fns | panic! "expected a caller and snapshot helper"
  let some contract := read.deedContract | panic! "expected typed deed inputs"
  let signature := {contract with results := [.constant "PUnit" [1]]}
  let value := if wrongResult then ProofKernel.Term.nat "0" else unitPiece
  let read := {read with
    deedContract := some signature
    body := some (.deedStep (.return_ [value] []))}
  return {base with fns := [main, read]}

def primitivePermissionSnapshotCases : List Test :=
  [(true, "two shared reads of a primitive deed have the unit snapshot",
      primitivePermissionSnapshot false),
    (false, "a unit snapshot proof cannot borrow a consumed deed",
      primitivePermissionSnapshot true),
    (true, "a primitive deed snapshot can return as a typed unit value",
      primitiveSnapshotValue false),
    (false, "a natural number cannot inhabit a primitive deed snapshot",
      primitiveSnapshotValue true)].map fun (accept, name, prog) => {
      name, rule := "types.logical.snapshot.perm", accept, prog,
      run := if accept then some (.returned "42") else none }

private def trustedDeedDeclarationCases : List Test := Id.run do
  let base := primitivePermissionSnapshot false
  let [entry, helper] := base.fns | panic! "expected a caller and typed deed helper"
  let some signature := helper.deedContract | panic! "expected typed charter ports"
  let trusted := {helper with body := none, trusted := some "The two shared deed snapshots are equal"}
  let invalid := {trusted with deedContract := some {signature with results := [.nat "1"]}}
  let unused := {entry with body := some (.ret (.nat 42) [])}
  let cases := [
    (true, "a trusted erased declaration can return a typed proof", [entry, trusted]),
    (false, "an erased declaration without a body needs trust", [entry, {trusted with trusted := none}]),
    (false, "a trusted erased declaration rejects an ill-typed unused signature", [unused, invalid])]
  return cases.map fun (accept, name, fns) => {
    name, rule := "core.sound.trusted", accept, prog := {base with fns},
    run := if accept then some (.returned "42") else none }

private def erasedProofRequirement (invalid : Bool) : Except String Program := do
  let base := primitivePermissionSnapshot false
  let [entry, read] := base.fns | throw "expected a caller and erased helper"
  let some signature := read.deedContract | throw "expected typed arguments"
  let some (.seq creation _) := entry.body | throw "expected deed creation"
  let .deedStep (.create _ _ _ _ deed) := creation | throw "expected a deed"
  let natType : LT := .constant "Nat" []
  let number : LT := .nat "42"
  let equality (value : LT) : LT :=
    .app (.app (.app (.constant "Eq" [1]) natType) value) number
  let reflexivity : LT := .app (.app (.constant "Eq.refl" [1]) natType) number
  let contract : DeedContract := {signature with
    domains := signature.domains ++ [natType, equality (.bound 0)]
    needs := signature.needs.map fun input => {input with ty := {input.ty with asset := .bound 2}}
    results := [equality (.bound 1)]}
  let read := {read with
    deedContract := some contract
    body := some (.deedStep (.return_ [.bound 0] []))}
  let call := Stmt.deedStep (.call read.name [.bound 0, if invalid then .nat "41" else number, reflexivity]
    [.shr deed, .shr deed] ["checked"])
  return {base with fns := [{entry with body := some (blk [creation, call, .ret (.nat 42) []])}, read]}

def erasedProofRequirementCases : List Test :=
  [(false, "an erased permission step call checks a proof requirement beside deed inputs"),
    (true, "a proof of a different proposition cannot satisfy an erased requirement")].map fun (invalid, name) => {
      name, rule := "fn.contract.discharge", accept := !invalid,
      prog := match erasedProofRequirement invalid with
        | .ok prog => prog
        | .error message => panic! message,
      run := if invalid then none else some (.returned "42") }

private def replayErasedContractProof (invalid : Bool) : Except String Program := do
  let base ← erasedProofRequirement false
  let [entry, read] := base.fns | throw "expected a caller and erased helper"
  let some (.seq creation (.seq first _)) := entry.body | throw "expected an erased call"
  let .deedStep (.call target _ deeds _) := first | throw "expected typed call arguments"
  let number : LT := .nat "42"
  let second := Stmt.deedStep (.call target
    [.bound 1, number, if invalid then number else .bound 0] deeds ["used"])
  return {base with fns := [{entry with body := some (blk [creation, first, second, .ret (.nat 42) []])}, read]}

def erasedContractProofResultCases : List Test :=
  [(false, "an erased call can replay the typed proof returned by another step"),
    (true, "an erased proof result slot cannot be replaced by an ordinary value")].map fun (invalid, name) => {
      name, rule := "fn.contract.return", accept := !invalid,
      prog := match replayErasedContractProof invalid with
        | .ok prog => prog
        | .error message => panic! message,
      run := if invalid then none else some (.returned "42") }

private def pureSharedView (valid : Bool) : Program :=
  let equality (shift : Nat) : LT := .app (.app (.app (.constant "Eq" [1])
    (.bound (2 + shift))) (.bound (1 + shift))) (.bound shift)
  let ty : LT := .pi (.sort 1) (.pi (.bound 0) (.pi (.bound 1) (.pi (equality 0) (equality 1))))
  let value : LT := .lam (.sort 1) (.lam (.bound 0)
    (.lam (.bound 1) (.lam (equality 0) (if valid then .bound 0 else .bound 1))))
  {logicalDefinitions := [{name := "shared logical view", type := ty, value}],
    fns := [{name := "main", ret := u32, body := some (.ret (.nat 42) [])}]}

def pureSharedViewCases : List Test :=
  [(true, "an equality witness relates two shared pure logical views"),
    (false, "a shared pure logical view is not an equality witness")].map fun (valid, name) => {
      name, rule := "types.logical.snapshot", accept := valid,
      run := if valid then some (.returned "42") else none, prog := pureSharedView valid }

private def erasedDeedWrapperCases (number := 42) : List Test := Id.run do
  let base := deedStepProgram .accept
  let [entry] := base.fns | panic! "expected one entry"
  let some (.seq create _) := entry.body | panic! "expected deed creation"
  let .deedStep (.create carrier value _ _ deed) := create | panic! "expected deed creation"
  let .ok (_, _, assetType) := LogicalWitness.deedDomains base {} [] carrier
    | panic! "expected an asset type"
  let ty : DeedType := {carrier,asset := .bound 0,stake := value}
  let holder (op : DeedRecordStep) := Stmt.deedStep (.record op)
  let establish : FnDecl := {
    name := "establish", ret := u32, deedContract := some {
      domains := [],needs := [],results := [assetType],gives := [ty]}
    body := some (blk [create,holder (.declareLinear "right" [("owned",ty)]),
      holder (.put "right" "owned" deed), holder (.pack "right" []),
      holder (.unpack "right"), holder (.take "right" "owned" "payload"),
      .deedStep (.runtimeReturn (.nat number) [.bound 0] ["payload"])])}
  let observe : FnDecl := {
    name := "observe", ret := u32, deedContract := some {
      domains := [assetType],needs := [{name := "owned",mode := .val,ty}],
      results := [],gives := []}
    body := some (blk [holder (.declareLinear "right" [("owned",ty)]),
      holder (.put "right" "owned" "owned"),holder (.pack "right" []),
      holder (.unpack "right"),holder (.take "right" "owned" "payload"),
      holder (.end_ "right"), .deedStep (.validate "payload" "valid"),.ret (.nat number) []])}
  let receive dest loc payload := Stmt.deedStep (.runtimeCall (.loc dest) establish.name [] [] [] [loc,payload])
  let inspect := Stmt.deedStep (.runtimeCall (.loc "answer") observe.name [] [.bound 0] [.own "received"] [])
  let test name accept (before after : List Stmt) : Test := {
    name,rule := "perm.define",accept,prog := {base with fns := [
      {entry with body := some (blk ([.var "data" u32,receive "data" "loc" "received",
        .var "answer" u32] ++ before ++ [inspect] ++ after ++ [.ret (.copy (.loc "answer")) []]))},
      establish,observe]}, run := if accept then some (.returned (toString number)) else none}
  let keep := [create,holder (.declareLinear "right" [("owned",ty)]),
    holder (.put "right" "owned" deed),holder (.pack "right" [])]
  let retained name accept (body : Stmt) : Test := {
    name,rule := "perm.linear",accept,prog := {base with fns := [{entry with body := some body}]},
    run := if accept then some .aborted else none}
  return [
    test "an erased deed wrapper travels beside ordinary call data" true [] [],
    test "a transferred wrapper keeps the original deed asset" false
      [.var "other data" u32,receive "other data" "other loc" "other payload"] [],
    test "an erased deed wrapper cannot be used twice after transfer" false [] [inspect],
    retained "a packed linear logical wrapper cannot be abandoned on return" false
      (blk (keep ++ [.ret (.nat 42) []])),
    retained "a packed linear logical wrapper cannot be abandoned at a branch join" false
      (blk [.caseE (.bool true) (.cons "true" [] (blk keep) (.cons "false" [] .skip .nil)),
        .ret (.nat 42) []]),
    retained "a packed linear logical wrapper cannot be abandoned on a loop backedge" false
      (.loop "again" (blk (keep ++ [.cont "again"]))),
    retained "a linear logical wrapper must be consumed at the end of its scope" false
      (blk (keep ++ [holder (.end_ "right"),.abort])),
    retained "process abort does not consume a linear logical wrapper" true
      (blk (keep ++ [.abort]))]

private inductive IndexedWrapperCase where
  | roundTrip | wrongInputIndex | wrongOutputIndex
  deriving BEq

private def indexedWrapperCase (case : IndexedWrapperCase) (number := 42) : Program := Id.run do
  let base := deedStepProgram .accept
  let [entry] := base.fns | panic! "expected one entry"
  let some (.seq (.deedStep (.create carrier value validity loc deed)) _) := entry.body
    | panic! "expected deed creation"
  let .ok (_, _, assetType) := LogicalWitness.deedDomains base {} [] carrier
    | panic! "expected an asset type"
  let ty : DeedType := {carrier, asset := .bound 0, stake := value}
  let record (op : DeedRecordStep) := Stmt.deedStep (.record op)
  let first := Stmt.deedStep (.create carrier value validity loc deed)
  let second := Stmt.deedStep (.create carrier value validity "other asset" "other deed")
  let wrongOutput := case == .wrongOutputIndex
  let forward : FnDecl := {
    name := "forward", ret := u32
    deedContract := some {
      domains := [assetType], needs := [{name := "input", mode := .val, ty}]
      results := [], gives := [ty]}
    body := some (blk ([
      record (.declareLinear "wrapper" [("owned", ty)]),
      record (.put "wrapper" "owned" "input"), record (.pack "wrapper" []),
      record (.move "wrapper" "output"), record (.unpack "output"),
      record (.take "output" "owned" "out"), record (.end_ "output")]
      ++ (if wrongOutput then [second] else [])
      ++ [.ret (.nat number) [if wrongOutput then "other deed" else "out"]]))}
  let wrongInput := case == .wrongInputIndex
  let call := Stmt.deedStep (.runtimeCall (.loc "answer") "forward" []
    [.bound 0] [.own deed] ["forwarded"])
  let main := {entry with body := some (blk ([first]
    ++ (if wrongInput then [second] else [])
    ++ [.var "answer" u32, call, .deedStep (.validate "forwarded" "valid"),
      .ret (.copy (.loc "answer")) []]))}
  return {base with fns := [main, forward]}

def indexedWrapperTests (number := 42) : List Test :=
  [(IndexedWrapperCase.roundTrip, "a linear wrapper can return at its declared index"),
   (.wrongInputIndex, "a linear wrapper cannot enter a call at another index"),
   (.wrongOutputIndex, "a linear wrapper cannot return at another index")].map fun (test, name) => {
    name, rule := "perm.index-eq", accept := test == .roundTrip,
    prog := indexedWrapperCase test number,
    run := if test == .roundTrip then some (.returned (toString number)) else none}

private def equalIndex (left right : ProofKernel.Term) : ProofKernel.Term :=
  [ .constant "Nat" [], left, right ].foldl ProofKernel.Term.app (.constant "Eq" [1])

private def indexProgram (wrongInput wrongOutput : Bool) (key : Nat) : Program := Id.run do
  let base := deedStepProgram .accept
  let [main] := base.fns | panic! "expected one entry"
  let some (.seq creation _) := main.body | panic! "expected a creation"
  let .deedStep (.create carrier value _ _ deed) := creation | panic! "expected a creation"
  let .ok (_, _, assetType) := LogicalWitness.deedDomains base {} [] carrier
    | panic! "expected an asset type"
  let natType : ProofKernel.Term := .constant "Nat" []
  let index := ProofKernel.Term.nat (toString key)
  let other := ProofKernel.Term.nat (toString (key + 1))
  let deedAt (depth : Nat) : DeedType :=
    {carrier, stake := value, asset := .bound depth}
  let forward : FnDecl := {
    name := "forward", ret := u32, deedContract := some {
      domains := [assetType, natType, natType, equalIndex (.bound 1) (.bound 0)]
      needs := [{name := "input", mode := .val, ty := deedAt 3}]
      results := [natType, equalIndex (.bound 3) (.bound 0)]
      gives := [deedAt 5]}
    body := some (.deedStep (.runtimeReturn (.nat 42)
      [if wrongOutput then other else .bound 1, .bound 0] ["input"]))}
  let actual := if wrongInput then other else index
  let valid := [natType, index].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
  let call := Stmt.deedStep (.runtimeCall (.loc "answer") forward.name []
    [.bound 0, index, actual, valid] [.own deed] ["index","evidence","forwarded"])
  let main := {main with body := some (blk [creation,.var "answer" u32,call,.ret (.copy (.loc "answer")) []])}
  return {base with fns := [main, forward]}

def separateIndexEvidenceTests (key := 7) : List Test := [
    { name := "ordinary transfer carries a separate erased index equality",
      rule := "perm.index-eq", accept := true, run := some (.returned "42"),
      prog := indexProgram false false key },
    { name := "same deed asset does not justify changing an index at input",
      rule := "perm.index-eq", accept := false, prog := indexProgram true false key },
    { name := "same deed asset does not justify changing an index at output",
      rule := "perm.index-eq", accept := false, prog := indexProgram false true key }]

def generatedErasedDeedWrapperChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let tests := erasedDeedWrapperCases sample ++ indexedWrapperTests sample ++
      separateIndexEvidenceTests sample
    match tests[sample % tests.length]? with
    | none => false
    | some test =>
      (checkProgram test.prog (some env)).isOk == test.accept &&
        (test.run.isNone || test.run == some (runMain test.prog))

inductive RuntimeDeedInstanceCase where
  | correct | wrongAsset | useAfterMove | untyped | erased | missingWitness
  deriving BEq

def runtimeDeedInstanceProgram (test : RuntimeDeedInstanceCase) : Except String Program := do
  let base := deedStepProgram .accept
  let [main] := base.fns | throw "expected a single entry"
  let [charter] := base.traits | throw "expected a Charter declaration"
  let some (.seq (.deedStep (.create carrier value validity asset deed)) _) := main.body
    | throw "expected the original checked deed creation"
  let abstract := Ty.param "R"
  let parameters := [({name := "R"} : TypeParameter)]
  let bounds := [({name := charter.name, receiver := abstract} : TraitApplication)]
  let scope : Generics.Scope := {parameters,bounds}
  let (_, model, assetType) ← LogicalWitness.deedDomains base scope [] abstract
  let deedType : DeedType := {carrier := abstract, asset := .bound 1, stake := .bound 0}
  let contract : DeedContract := {
    domains := [assetType, LogicalWitness.liftTerm 1 model],
    needs := [{name := "owned", mode := .val, ty := deedType}],
    results := [], gives := [deedType]}
  let receiver : GenericFnDecl := {
    parameters, bounds,
    definition := {
      name := "forward", params := [{name := "number", mode := .val, ty := .int 32}],
      ret := .int 32, deedContract := some contract,
      body := some (.ret (.copy (.loc "number")) ["owned"])}}
  let first := Stmt.deedStep (.create carrier value validity asset deed)
  let setup := if test == .wrongAsset then
    [first, .deedStep (.create carrier value validity "other asset" "other deed")]
  else [first]
  let output := Place.loc "answer"
  let input := [Arg.val (.nat 42)]
  let selected := CallTarget.function "forward" [if test == .missingWitness then .bool else carrier] []
  let call := match test with
    | .untyped => Stmt.assign output (.instance selected input [] [])
    | .erased => Stmt.deedStep (.callInstance selected [.bound 0,value] [.own deed] ["forwarded"])
    | _ => Stmt.deedStep (.runtimeCallInstance output selected input [.bound 0,value] [.own deed] ["forwarded"])
  let inspect := match test with
    | .correct => [Stmt.deedStep (.validate "forwarded" "valid")]
    | .useAfterMove => [Stmt.deedStep (.validate deed "invalid reuse")]
    | _ => []
  let body := blk (setup ++ [Stmt.var "answer" (.int 32),call] ++ inspect ++ [Stmt.ret (.copy output) []])
  return {base with fns := [{main with body := some body}], genericFns := [receiver]}


private def runtimeDeedInstanceCases : List Test :=
  [
    (RuntimeDeedInstanceCase.correct, "a generic runtime call transfers data and an owned deed"),
    (.wrongAsset, "a generic runtime deed call needs the exact asset"),
    (.useAfterMove, "a generic runtime call consumes the original deed"),
    (.untyped, "an ordinary generic call cannot drop its deed arguments"),
    (.erased, "an erased permission step call cannot invoke a runtime instance"),
    (.missingWitness, "a generic runtime deed call needs the selected Charter witness")
  ].map fun (test, name) => {
    name, rule := "perm.value", accept := test == .correct,
    prog := match runtimeDeedInstanceProgram test with
      | .ok program => program
      | .error message => panic! message,
    run := if test == .correct then some (.returned "42") else none
  }

private def runtimeDeedCertificateCases : List Test := Id.run do
  let base := runtimeDeedProgram .correct
  let [main,forward] := base.fns | panic! "expected a concrete runtime deed call"
  let some (.seq create _) := main.body | panic! "expected an initial deed"
  let .deedStep (.create _ _ _ _ deed) := create | panic! "expected the original deed"
  let flag := Place.loc "flag"
  let answer := Place.loc "answer"
  let forward := {forward with
    params := [{name := "flag", mode := .mut, ty := .bool}]
    body := some (blk [.drop flag, .assign flag (.use (.bool false)), .ret (.nat 42) ["owned"]])}

  let body := blk [create,.var "flag" .bool,.assign flag (.use (.bool true)),.var "answer" u32,
    .deedStep (.runtimeCall answer forward.name [.mut flag] [.bound 0] [.own deed] ["forwarded"]),
    .ret (.copy flag) []]
  let bool := ProofKernel.Term.constant "Bool" []
  let nat := ProofKernel.Term.constant "Nat" []
  let initial := ProofKernel.Term.constant "Bool.true" []
  let test (name : String) (accept : Bool) : Test :=
    let claimed := if accept then .bound 0 else initial
    let witness := if accept then .bound 1 else initial
    let refl := [.constant "Bool" [],witness].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
    {name, rule := "core.check.call", accept,
      prog := {base with fns := [{main with ret := .bool, body := some body, typedPostcondition := some {
        condition := .lam bool (boolEqual (.bound 0) claimed),
        proof := .lam bool (.lam nat refl) }},forward]},
      run := if accept then some (.returned "false") else none}
  return [
    test "typed runtime deed calls replay the final mutable argument" true,
    test "a certificate cannot reuse the old value across a runtime deed call" false
  ]

private inductive MixedDeedContractCase where
  | correct | wrongArgument | wrongReturn | missingDeed | uncheckedCaller | runtimeReturn
  deriving BEq

private def mixedDeedContractProgram (test : MixedDeedContractCase) : Program := Id.run do
  let base := runtimeDeedProgram .correct
  let [main, forward] := base.fns | panic! "expected a runtime deed call"
  let some (.seq create _) := main.body | panic! "expected deed creation"
  let .deedStep (.create _ _ _ _ deed) := create | panic! "expected the original deed"
  let c (name : String) : LT := .constant name []
  let nat := c "Nat"
  let number : LT := .nat "42"
  let equal (x : LT) := [nat,x,number].foldl ProofKernel.Term.app (.constant "Eq" [1])
  let predicate := ProofKernel.Term.lam nat (equal (.bound 0))
  let identity := ProofKernel.Term.lam nat (.lam (equal (.bound 0)) (.bound 0))
  let value := if test == .wrongReturn then Operand.nat 7 else Operand.copy (.loc "number")
  let ret := if test == .runtimeReturn then Stmt.deedStep (.runtimeReturn value [] ["owned"])
    else Stmt.ret value ["owned"]
  let forward := {forward with
    body := some ret
    typedPostcondition := some {
      requirement := some predicate,condition := .lam nat predicate,proof := identity}}
  let result := Place.loc "answer"
  let args := [.val (.nat (if test == .wrongArgument then 7 else 42))]
  let charters := if test == .missingDeed then [] else [.own deed]
  let validation := Stmt.deedStep (.validate "forwarded" "still valid")
  let body := blk [create,.var "answer" u32,
    .deedStep (.runtimeCall result "forward" args [.bound 0] charters ["forwarded"]),
    validation,.ret (.copy result) []]
  let refl := [nat,number].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
  let remaining := ProofKernel.Term.pi nat (.pi (equal (.bound 0)) (equal (.bound 1)))
  let proof := [equal number,remaining,refl,identity].foldl ProofKernel.Term.app (c "And.intro")
  let main := {main with
    body := some body
    typedPostcondition := if test == .uncheckedCaller then none else some {
      condition := predicate,proof}}
  return {base with fns := [main,forward]}

private def mixedDeedContractCases : List Test :=
  let fixture (test : MixedDeedContractCase) name accept : Test := {
    name,rule := "core.check.call",accept,prog := mixedDeedContractProgram test,
    run := if accept then some (.returned "42") else none}
  [
    fixture .correct "a runtime deed call checks its typed requirement and guarantee" true,
    fixture .runtimeReturn "a typed runtime deed return proves its data guarantee" true,
    fixture .wrongArgument "a deed does not discharge a mismatched typed requirement" false,
    fixture .wrongReturn "returning a deed does not prove a wrong data guarantee" false,
    fixture .missingDeed "a typed requirement proof cannot replace an owned deed" false,
    fixture .uncheckedCaller "a deed call still needs a typed requirement certificate" false
  ]

private def charterField (family witness : LT) (index : Nat) : Except String LT := do
  let .app (.app (.constant "PSigma" levels) domain) (.lam binder body) := family
    | throw "malformed Charter test family"
  let projection name := [domain,.lam binder body,witness].foldl ProofKernel.Term.app (.constant name levels)
  match index with
  | 0 => pure (projection "PSigma.fst")
  | i + 1 =>
    -- Reuse the field binder in the tail's type. Substituting a nested
    -- projection into every occurrence would duplicate its telescope.
    let next ← charterField (LogicalWitness.liftTerm 1 body) (.bound 0) i
    return .letE domain (projection "PSigma.fst")
      (.letE body (LogicalWitness.liftTerm 1 (projection "PSigma.snd")) next)
termination_by index

private def genericDeedSteps (withUpdate : Bool := false) : Program := Id.run do
  let p := deedStepProgram .accept
  let .lam _ body := LogicalWitness.charterInterface | panic! "malformed Charter test interface"
  let family := LogicalWitness.liftTerm 1 body
  let .ok empty := charterField family (.bound 0) 2 | panic! "missing Charter empty test field"
  let .ok validEmpty := charterField family (.bound 0) 7 | panic! "missing Charter valid_empty test field"
  let carrier := Ty.param "R"
  let body := [
    .deedStep (.create carrier empty validEmpty "asset" "deed"),
    .deedStep (.validate "deed" "valid")]
  let body := if withUpdate then
    let join := (charterField family (.bound 0) 0).toOption.get!
    let valid := (charterField family (.bound 0) 1).toOption.get!
    let lift := LogicalWitness.liftTerm 3
    let premise := ProofKernel.Term.app (lift valid) (.app (.app (lift join) (lift empty)) (.bound 0))
    let frame := ProofKernel.Term.lam (.bound 3) (.lam premise (.bound 0))
    body ++ [.deedStep (.update "deed" (LogicalWitness.liftTerm 2 empty) frame "updated"),
      .deedStep (.validate "updated" "new validity")]
    else body
  let value := LogicalWitness.liftTerm (if withUpdate then 3 else 2) empty
  let body := blk (body ++ [.deedStep (.create carrier value (.term (.bound 0)) "another asset" "another deed"), .ret (.nat 42) []])
  let worker : GenericFnDecl := {
    parameters := [{name := "R"}]
    bounds := [{name := charterDecl.name, receiver := carrier}]
    definition := {name := "worker", ret := u32, body := some body} }
  let main : FnDecl := {name := "main", ret := u32, body := some (blk [
    letv "result" u32 (.instance (.function "worker" [.unit] []) [] [] []),
    .ret (cp "result") []])}
  return {p with fns := [main], genericFns := [worker]}

private def deedStepCases : List Test := [
  { name := "deed creation can use the typed result of validation", rule := "perm.rules",
    accept := true, prog := deedStepProgram .accept, run := some (.returned "42") },
  { name := "validation needs a deed and rejects an asset binding", rule := "perm.rules",
    accept := false, prog := deedStepProgram .missing },
  { name := "create cannot rebind a live asset", rule := "core.check.step",
    accept := false, prog := deedStepProgram .duplicateAsset },
  { name := "create cannot rebind an owned deed", rule := "core.check.step",
    accept := false, prog := deedStepProgram .duplicateDeed },
  { name := "primitive create rejects an unrelated proof", rule := "perm.rules",
    accept := false, prog := deedStepProgram .unrelatedProof },
  { name := "primitive create rejects a value of a different carrier", rule := "perm.rules",
    accept := false, prog := deedStepProgram .wrongCarrier },
  { name := "split join and validate preserve one owned asset", rule := "perm.rules",
    accept := true, prog := deedStepProgram .roundTrip, run := some (.returned "42") },
  { name := "join rejects two separately created assets", rule := "perm.rules",
    accept := false, prog := deedStepProgram .differentAssets },
  { name := "join rejects consuming one deed twice", rule := "perm.rules",
    accept := false, prog := deedStepProgram .alias },
  { name := "validate rejects a deed consumed by split", rule := "perm.rules",
    accept := false, prog := deedStepProgram .consumed },
  { name := "split rejects a piece of the wrong carrier", rule := "perm.rules",
    accept := false, prog := deedStepProgram .wrongSplit },
  { name := "deed steps in a generic body use its selected Charter bound", rule := "perm.rules",
    accept := true, prog := genericDeedSteps, run := some (.returned "42") }
]

private def charterInterfaceCases : List Test :=
  [
    { name := "a charter interface advertises its complete checked law layout", rule := "perm.charter",
      accept := true, prog := charterProgram [charterDecl], run := some (.returned "42") },
    { name := "a charter interface with the wrong laws is rejected", rule := "perm.charter",
      accept := false, prog := charterProgram [{charterDecl with logicalInterface := some (.lam (.sort 1) (.constant "Nat" []))}] },
    { name := "a charter marker without its logical interface is rejected", rule := "perm.charter",
      accept := false, prog := charterProgram [{name := "Charter", charter := true}] },
    { name := "a second charter interface identity is rejected", rule := "perm.charter",
      accept := false, prog := charterProgram [charterDecl, {charterDecl with name := "Other"}] },
    { name := "create operands accept validity for the exact stake", rule := "perm.rules",
      accept := true, prog := createInput 2 (.bound 2) true, run := some (.returned "42") },
    { name := "create operands reject validity of a different stake", rule := "perm.rules",
      accept := false, prog := createInput 2 (.bound 1) true },
    { name := "create operands reject a stake of a different carrier", rule := "perm.rules",
      accept := false, prog := createInput 2 (.constant "Bool.true" []) true },
    { name := "create operands reject a proof of an unrelated proposition", rule := "perm.rules",
      accept := false, prog := createInput 2 (.bound 2) false }
  ]

private def deedPairCases : List Test := [
  { name := "update replaces the stake under every frame", rule := "perm.rules",
    accept := true, prog := deedPairProgram .update, run := some (.returned "42") },
  { name := "update preserves its deed asset", rule := "perm.rules",
    accept := true, prog := deedPairProgram .preservesAsset, run := some (.returned "42") },
  { name := "update keeps the selected charter in a generic frame proof", rule := "perm.rules",
    accept := true, prog := genericDeedSteps true, run := some (.returned "42") },
  { name := "update rejects validity without a frame proof", rule := "perm.rules",
    accept := false, prog := deedPairProgram .noFrame },
  { name := "update rejects a frame proof with the wrong premise", rule := "perm.rules",
    accept := false, prog := deedPairProgram .wrongOld },
  { name := "update rejects a frame proof with the wrong conclusion", rule := "perm.rules",
    accept := false, prog := deedPairProgram .wrongNew },
  { name := "update consumes the original deed", rule := "perm.rules",
    accept := false, prog := deedPairProgram .stale },
  { name := "update rejects a replacement of the wrong carrier", rule := "perm.rules",
    accept := false, prog := deedPairProgram .wrongCarrier },
  { name := "validate two proves the join without consuming either deed", rule := "perm.rules.validate-two.borrowed",
    accept := true, prog := deedPairProgram .pair, run := some (.returned "42") },
  { name := "validate two cannot reuse one deed as distinct stakes", rule := "perm.rules.validate-two.borrowed",
    accept := false, prog := deedPairProgram .alias },
  { name := "validate two requires different values even for different deed names", rule := "perm.rules.validate-two.borrowed",
    accept := false, prog := deedPairProgram .equalStakes },
  { name := "validate two rejects different assets even with valid disequality", rule := "perm.rules.validate-two.borrowed",
    accept := false, prog := deedPairProgram .differentAssets },
  { name := "validate two rejects a proof unrelated to stake disequality", rule := "perm.rules.validate-two.borrowed",
    accept := false, prog := deedPairProgram .wrongProof },
  { name := "validate two rejects using its proof for a single stake", rule := "perm.rules.validate-two.borrowed",
    accept := false, prog := deedPairProgram .wrongConclusion }
]

private def deedSnapshotCases : List Test := Id.run do
  let charter := deedPairProgram .update
  let flag := Place.loc "flag"
  let observe := Stmt.deedStep (.snapshot "flag" .bool)
  let create value (proof : LT) asset deed := Stmt.deedStep (.create .bool value proof asset deed)
  let first := create (.bound 0) (boolRefl (.bound 0)) "old asset" "old"
  let current := blk [.drop flag, .assign flag (.use (.bool true))]
  let proof := Stmt.deedStep (.validate "old" "old validity")
  let test (name rule : String) (accept : Bool) (code : List Stmt) : Test :=
    let body := blk ([.var "flag" .bool, .assign flag (.use (.bool false))] ++ code ++ [.ret (.nat 42) []])
    {name, rule, accept, prog := { charter with fns := [{ name := "main", ret := u32, body := some body }] },
      run := if accept then some (.returned "42") else none}
  return [
    test "a charter stake can use a checked scalar snapshot" "perm.rules" true [observe, first],
    test "an old snapshot still names its original stake" "perm.rules" true
      [observe, first, proof, current, observe, create (.bound 3) (.bound 1) "other asset" "other"],
    test "a proof for an old snapshot cannot prove a new read" "perm.rules" false
      [observe, first, proof, current, observe, create (.bound 0) (.bound 1) "other asset" "other"],
    test "a charter snapshot cannot read a dropped local" "core.check.copy" false [.drop flag, observe, first],
    test "a charter snapshot cannot change the type of its place" "core.check.step" false
      [.deedStep (.snapshot "flag" u32)]]

private def deedProofCases : List Test := Id.run do
  let charter := deedPairProgram .update
  let premise := boolEqual deedTrue deedTrue
  let create := Stmt.deedStep (.create .bool deedTrue (boolRefl deedTrue) "asset" "deed")
  let test (name rule : String) (accept : Bool) (validate : Stmt)
      (claimed : ProofKernel.Term := premise) : Test :=
    {name, rule, accept, prog := {charter with fns := [{
      name := "main", ret := u32
      body := some (blk [create,validate,.ret (.nat 42) []])
      typedPostcondition := some {
        condition := .lam (.constant "Nat" []) claimed
        proof := .lam claimed (.bound 0) }}]},
      run := if accept then some (.returned "42") else none}
  return [
    test "a charter validation can supply an ordinary proof premise" "perm.rules" true
      (.deedStep (.validateProof "deed" "valid" ⟨premise,[]⟩)),
    test "a charter validation cannot export a forged proof type" "perm.rules" false
      (.deedStep (.validateProof "deed" "valid" ⟨boolEqual deedTrue deedFalse,[]⟩))
      (boolEqual deedTrue deedFalse),
    test "an exported charter proof predicate cannot capture an open binder" "perm.rules" false
      (.deedStep (.validateProof "deed" "valid" ⟨.bound 0,[]⟩)),
    test "a runtime proof cannot assume an unexported charter premise" "core.check.return" false
      (.deedStep (.validate "deed" "valid")),
    test "an exported proof still needs a live deed" "perm.rules" false
      (.deedStep (.validateProof "missing" "valid" ⟨premise,[]⟩))]

private inductive RuntimeDeedProofExportCase where
  | correct | wrongProposition | nonproofBinder
  deriving BEq, Inhabited

private def runtimeDeedProofExportProgram (which : RuntimeDeedProofExportCase)
    (number := 42) (fact := true) : Program := Id.run do
  let base := runtimeDeedProgram .correct
  let [entry, forward] := base.fns | panic! "expected the deed caller and callee"
  let some (.seq create _) := entry.body | panic! "expected deed creation"
  let some contract := forward.deedContract | panic! "expected a deed contract"
  let flag := if fact then deedTrue else deedFalse
  let premise := boolEqual flag flag
  let predicate := if which == .wrongProposition then
    boolEqual flag (if fact then deedFalse else deedTrue)
    else premise
  let evidence := ProofKernel.Term.bound (if which == .nonproofBinder then 1 else 0)
  let forward := {forward with
    deedContract := some {contract with
      results := [premise]
      gives := contract.gives.map fun ty => {ty with asset := .bound 1}}
    body := some (.deedStep (.runtimeReturn (.copy (.loc "number")) [boolRefl flag] ["owned"]))}
  return {base with fns := [
    {entry with
      body := some (blk [create, .var "answer" u32,
        .deedStep (.runtimeCall (.loc "answer") "forward" [.val (.nat number)] [.bound 0]
          [.own "deed"] ["returned proof", "back"]),
        .deedStep (.exportProof "exported" evidence ⟨predicate,[]⟩),
        .ret (.copy (.loc "answer")) []])
      typedPostcondition := some {
        condition := .lam (.constant "Nat" []) predicate
        proof := .lam (.constant "Nat" []) (.lam predicate (.bound 0)) }},
    forward]}

private def runtimeDeedProofExportCases : List Test :=
  let test which name (accept : Bool) : Test := {
    name, rule := "perm.rules", accept, prog := runtimeDeedProofExportProgram which,
    run := if accept then some (.returned "42") else none}
  [test .correct "a runtime deed result supplies checked ordinary proof evidence" true,
    test .wrongProposition "a runtime deed result cannot export a different proposition" false,
    test .nonproofBinder "a runtime deed result cannot export a nonproof binder" false]

def generatedRuntimeDeedProofExportChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let cases := #[RuntimeDeedProofExportCase.correct, .wrongProposition, .nonproofBinder]
    let which := cases[sample % cases.size]!
    let program := runtimeDeedProofExportProgram which sample (sample / cases.size % 2 == 0)
    let accept := which == .correct
    (checkProgram program (some env)).isOk == accept &&
      (!accept || runMain program == .returned (toString sample))

private def runtimeDeedValueExportProgram (index : Nat) (useProof := true)
    (runtimeValue := 42) (ghostValue := 0) : Program := Id.run do
  let base := runtimeDeedProgram .correct
  let [entry, forward] := base.fns | panic! "expected the deed caller and callee"
  let some (.seq create _) := entry.body | panic! "expected deed creation"
  let some contract := forward.deedContract | panic! "expected a deed contract"
  let nat := ProofKernel.Term.constant "Nat" []
  let ghost := ProofKernel.Term.nat (toString ghostValue)
  let equal a b := proofApps "Eq" [1] [nat,a,b]
  let refl := proofApps "Eq.refl" [1] [nat,ghost]
  let forward := {forward with
    deedContract := some {contract with
      results := [nat,nat,equal (.bound 1) ghost]
      gives := contract.gives.map fun ty => {ty with asset := .bound 3}}
    body := some (.deedStep (.runtimeReturn (.copy (.loc "number"))
      [ghost,.nat (toString (ghostValue + 1)),refl] ["owned"]))}
  let family := DeedFamily.mk (.lam nat (equal (.bound 0) ghost)) ["shared"]
  let motive := ProofKernel.Term.lam nat (.lam (equal (.bound 2) (.bound 0))
    (equal (.bound 1) (.bound 1)))
  let proof := ProofKernel.Term.lam nat (.lam nat (.lam (equal (.bound 0) ghost)
    (proofApps "Eq.rec" [0,1] [nat,.bound 1,motive,
      proofApps "Eq.refl" [1] [nat,.bound 1],ghost,.bound 0])))
  return {base with fns := [
    {entry with
      body := some (blk ([create, .var "answer" u32,
        .deedStep (.runtimeCall (.loc "answer") "forward" [.val (.nat runtimeValue)] [.bound 0]
          [.own "deed"] ["value", "other", "returned proof", "back"]),
        .deedStep (.exportValue "shared" index ⟨nat,[]⟩)] ++
        (if useProof then [.deedStep (.exportProof "exported" (.bound 0) family)] else []) ++
        [.ret (.copy (.loc "answer")) []]))
      typedPostcondition := if useProof then some {condition := .lam nat (equal ghost ghost), proof}
        else none},
    forward]}

private def runtimeDeedValueExportCases : List Test :=
  let test name index accept (useProof := true) : Test := {
    name, rule := "perm.rules", accept, prog := runtimeDeedValueExportProgram index useProof,
    run := if accept then some (.returned "42") else none}
  [test "runtime deed results share a logical value with its dependent proof" 2 true,
    test "a dependent proof cannot use a different exported logical value" 1 false,
    test "a logical value export needs an available ledger binder" 4 false,
    test "a logical value export checks the binder type without a certificate" 0 false false]

def generatedRuntimeDeedValueExportChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let index := #[2,1,4,0][sample % 4]!
    let program := runtimeDeedValueExportProgram index (index != 0) sample (sample / 4)
    (checkProgram program (some env)).isOk == (index == 2) &&
      (index != 2 || runMain program == .returned (toString sample))

private def runtimeDeedProofImportCases (number := 42) : List Test := Id.run do
  let base := runtimeDeedProgram .correct number
  let [entry, forward] := base.fns | panic! "expected a checked deed call"
  let some (.seq create _) := entry.body | panic! "expected deed creation"
  let some contract := forward.deedContract | panic! "expected a deed contract"
  let premise := boolEqual deedTrue deedTrue
  let forward := {forward with deedContract := some {contract with
    domains := contract.domains ++ [premise]
    needs := contract.needs.map fun param => {param with ty := {param.ty with asset := .bound 1}}
    gives := contract.gives.map fun ty => {ty with asset := .bound 1}}}
  let nat := ProofKernel.Term.constant "Nat" []
  let truth := ProofKernel.Term.constant "True" []
  let truthIntro := ProofKernel.Term.constant "True.intro" []
  let continuation := ProofKernel.Term.lam nat truthIntro
  let relayTest (name : String) (accept : Bool) : Test :=
    let evidence := if accept then boolRefl deedTrue else truthIntro
    let proof := proofApps "And.intro" [] [premise,.pi nat truth,evidence,continuation]
    let relay := {forward with
      deedContract := some contract
      body := some (blk [.var "answer" u32,
        .deedStep (.importProof "argument" "provided" ⟨premise,[]⟩),
        .deedStep (.runtimeCall (.loc "answer") "inner" [.val (.copy (.loc "number"))]
          [.bound 1,.bound 0] [.own "owned"] ["back"]),
        .deedStep (.runtimeReturn (.copy (.loc "answer")) [] ["back"])])
      typedPostcondition := some {condition := .lam nat (.lam nat truth),proof := .lam nat proof}}
    {name,rule := "perm.rules",accept,prog := {base with fns :=
      [entry,relay,{forward with name := "inner"}]},run := if accept then some (.returned (toString number)) else none}
  let test name accept predicate evidence (certified := true) : Test :=
    let proof := proofApps "And.intro" [] [predicate,.pi nat truth,evidence,continuation]
    {name,rule := "perm.rules",accept,prog := {base with fns := [{entry with
      body := some (blk [create,.var "answer" u32,
        .deedStep (.importProof "argument" "provided" ⟨predicate,[]⟩),
        .deedStep (.runtimeCall (.loc "answer") "forward" [.val (.nat number)] [.bound 1,.bound 0]
          [.own "deed"] ["back"]),
        .ret (.copy (.loc "answer")) []])
      typedPostcondition := if certified then some {condition := .lam nat truth,proof} else none},
      forward]},run := if accept then some (.returned (toString number)) else none}
  return [
    test "a runtime certificate supplies an explicit logical deed proof argument" true premise
      (boolRefl deedTrue),
    test "an imported runtime proof must match the deed argument type" false truth truthIntro,
    test "an imported charter proof needs its runtime certificate" false premise
      (boolRefl deedTrue) false,
    test "a runtime certificate must actually prove its imported charter proposition" false
      premise truthIntro,
    relayTest "a runtime deed helper can import a proof from its own certificate" true,
    relayTest "a runtime deed helper must prove its own imported proposition" false]

def generatedRuntimeDeedProofImportChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let tests := runtimeDeedProofImportCases sample
    match tests[sample % tests.length]? with
    | none => false
    | some test =>
      (checkProgram test.prog (some env)).isOk == test.accept &&
        (test.run.isNone || test.run == some (runMain test.prog))

private def deedCapturedProofCases : List Test := Id.run do
  let charter := deedPairProgram .update
  let store value := Stmt.assign (.loc "flag") (.use (.bool value))
  let observe name := Stmt.deedStep (.captureSnapshot "flag" .bool name)
  let create := Stmt.deedStep (.create .bool (.bound 0) (boolRefl (.bound 0)) "asset" "deed")
  let predicate := ProofKernel.Term.lam deedBool (boolEqual (.bound 0) (.bound 0))
  let test (name rule : String) (accept : Bool) (setup : List Stmt)
      (capture : String) (claimed : ProofKernel.Term) : Test :=
    let validate := Stmt.deedStep (.validateProof "deed" "valid" ⟨predicate,[capture]⟩)
    {name, rule, accept, prog := {charter with fns := [{
      name := "main", ret := u32, body := some (blk (setup ++ [validate,.ret (.nat 42) []]))
      typedPostcondition := some {
        condition := .lam (.constant "Nat" []) claimed
        proof := .lam claimed (.bound 0) }}]},
      run := if accept then some (.returned "42") else none}
  let setup := [.var "flag" .bool,store true,observe "before",create,.drop (.loc "flag"),
    store false,observe "after"]
  let old := boolEqual deedTrue deedTrue
  let current := boolEqual deedFalse deedFalse
  return [
    test "a charter proof retains its captured value after assignment" "perm.rules" true setup "before" old,
    test "a charter proof cannot replace its capture with a later read" "perm.rules" false setup "after" current,
    test "a charter proof cannot refer to an unrecorded capture" "perm.rules" false setup "missing" old,
    test "a charter proof cannot observe the new value through an old capture" "core.check.return" false setup "before" current]

private def deedRequiredProofCases : List Test := Id.run do
  let charter := deedPairProgram .update
  let trueProp : LT := .constant "True" []
  let truth : LT := .constant "True.intro" []
  let predicate := ProofKernel.Term.lam deedBool (boolEqual (.bound 0) (.bound 0))
  let store flag := Stmt.assign (.loc "flag") (.use (.bool flag))
  let capture name := Stmt.deedStep (.captureSnapshot "flag" .bool name)
  let test (name : String) (accept certified valid : Bool) (source : String) (claimed : LT)
      (proof : LT) : Test :=
    let required := DeedInput.required "create" ⟨claimed,[source]⟩
    let create := Stmt.deedStep (.create .bool (.bound 1) required "asset" "deed")
    let actual := .app claimed (if source == "before" then deedTrue else deedFalse)
    let typedPostcondition := if certified then some {
      condition := .lam (.constant "Nat" []) trueProp
      proof := if valid then proofApps "And.intro" [] [actual,trueProp,proof,truth] else truth
    } else none
    {name, rule := "perm.rules", accept, prog := {charter with fns := [{
      name := "main", ret := u32, typedPostcondition
      body := some (blk [.var "flag" .bool,store true,capture "before",.drop (.loc "flag"),
        store false,capture "after",create,.ret (.nat 42) []]) }]},
      run := if accept then some (.returned "42") else none}
  return [
    test "a checked runtime proof can supply deed validity" true true true
      "before" predicate (boolRefl deedTrue),
    test "the runtime proof cannot substitute a new snapshot for the old one" false true true
      "after" predicate (boolRefl deedFalse),
    test "the runtime proof cannot substitute an unrelated proposition" false true true
      "before" (.lam deedBool trueProp) truth,
    test "matching the deed proposition does not prove the runtime obligation" false true false
      "before" predicate truth,
    test "a deed proof requirement needs a runtime certificate" false false false
      "before" predicate truth]

/-- A returning loop can use True as its invariant. The proof of its body
still has to establish each deed requirement and can use validation results
only through the independently checked ledger. -/
private def deedLoopProofCases : List Test := Id.run do
  let fixtures := deedRequiredProofCases ++ deedCapturedProofCases
  let wrap (original : Test) (name : String) (accept : Bool) (omitProof : Bool := false)
      : Test := Id.run do
    let entry := original.prog.fns.head!
    let some code := entry.body | return original
    let some post := entry.typedPostcondition | return original
    let .ok (_,goal) := TypedPostcondition.obligation [entry] entry post (program := original.prog)
      | return original
    let c := fun name => ProofKernel.Term.constant name []
    -- The invalid certificate claims exactly the goal it would owe if
    -- the loop checker ignored the deed input obligation.
    let goal := if omitProof then c "True" else goal
    let proposition := ProofKernel.Term.sort 0
    let property := proofApps "And" [] [.bound 0,.pi (.bound 0) (ProofLoop.shift 3 goal)]
    let handler := ProofKernel.Term.pi proposition (.pi property (.bound 2))
    let stepType := ProofKernel.Term.pi (c "True") (ProofLoop.shift 3 goal)
    let body := if omitProof then c "True.intro" else post.proof
    let stepProof := ProofKernel.Term.lam (c "True") (ProofLoop.shift 3 body)
    let package := proofApps "And.intro" [] [c "True",stepType,c "True.intro",stepProof]
    let proof := ProofKernel.Term.lam proposition (.lam handler (.app (.app (.bound 0) (c "True")) package))
    let fn := {entry with body := some (.loop "Charter loop" code), typedPostcondition := some {post with proof}}
    return {
      name
      rule := "perm.rules"
      accept
      prog := {original.prog with fns := [fn]}
      run := if accept then some (.returned "42") else none}
  let fixture name := fixtures.find? (·.name == name)
  let some requirement := fixture "a checked runtime proof can supply deed validity" | return []
  let some result := fixture "a charter proof retains its captured value after assignment" | return []
  let some stale := fixture "the runtime proof cannot substitute a new snapshot for the old one" | return []
  return [
    wrap requirement "a typed loop discharges a deed proof at its operation" true,
    wrap result "a typed loop uses a deed validation result" true,
    wrap requirement "a typed loop certificate cannot omit a deed proof" false true,
    wrap stale "a typed loop cannot substitute a later charter snapshot" false]

private def deedPairProofCases : List Test := Id.run do
  let charter := deedPairProgram .pair
  let premise := boolEqual deedTrue deedTrue
  let create value asset name :=
    Stmt.deedStep (.create .bool value (boolRefl value) asset name)
  let split := [create deedTrue "at" "whole",
    .deedStep (.split "whole" deedFalse deedTrue "left" "right")]
  let test (name : String) (accept : Bool) (setup : List Stmt)
      (distinct claimed : ProofKernel.Term) : Test :=
    let validate := Stmt.deedStep (.validateTwoProof "left" "right" distinct "valid" ⟨claimed,[]⟩)
    {name, rule := "perm.rules", accept, prog := {charter with fns := [{
      name := "main", ret := u32, body := some (blk (setup ++ [validate,.ret (.nat 42) []]))
      typedPostcondition := some {
        condition := .lam (.constant "Nat" []) claimed
        proof := .lam claimed (.bound 0) }}]},
      run := if accept then some (.returned "42") else none}
  return [
    test "combined charter validity supplies an ordinary proof premise" true split falseNotTrue premise,
    test "combined charter validity cannot export a forged proposition" false split falseNotTrue
      (boolEqual deedTrue deedFalse),
    test "combined proof export still needs distinct stakes" false split
      (.constant "True.intro" []) premise,
    test "combined proof export still needs the same asset" false
      [create deedFalse "at" "left",create deedTrue "other" "right"] falseNotTrue premise]

def deedFlowCases : List Test := Id.run do
  let charter := deedStepProgram .accept
  let validity := proofApps "Eq.refl" [1] [charterUnit,unitPiece]
  let create asset deed (proof : LT) := Stmt.deedStep (.create .unit unitPiece proof asset deed)
  let acquire := create "entry asset" "entry" validity
  let validate deed := Stmt.deedStep (.validate deed "valid")
  let split deed := Stmt.deedStep (.split deed unitPiece unitPiece "left" "right")
  let next := Stmt.ret (.nat 42) []
  let choose yes no := Stmt.caseE (.bool true)
    (.cons "true" [] yes (.cons "false" [] no .nil))
  let test (name rule : String) (accept : Bool) (body : Stmt) : Test :=
    {name, rule, accept, prog := {charter with
      fns := [{name := "main", ret := u32, body := some body}]},
      run := if accept then some (.returned "42") else none}
  return [
    test "a case borrows a live deed and uses its proof inside an arm" "perm.rules" true
      (blk [acquire, choose (blk [validate "entry", create "inner asset" "inner" (.bound 0)]) .skip,
        validate "entry", next]),
    test "a deed remains live when the consuming arm returns" "core.check.case" true
      (blk [acquire, choose (blk [split "entry", next]) .skip, validate "entry", next]),
    test "both continuing arms can consume the same incoming deed" "core.check.case" true
      (blk [acquire, choose (split "entry") (split "entry"), next]),
    test "continuing arms cannot disagree on ownership of a primitive deed" "core.check.case" false
      (blk [acquire, choose (split "entry") .skip, next]),
    test "validation in an arm does not export a proof binder" "core.check.case" false
      (blk [acquire, choose (validate "entry") (validate "entry"),
        create "later asset" "later" (.bound 0), next]),
    test "deeds created in separate arms do not escape as one asset" "perm.loc" false
      (blk [choose acquire acquire, validate "entry", next]),
    test "a loop can use a borrow and forget an iteration-local deed" "core.check.loop" true
      (blk [acquire, .loop "outer" (blk [validate "entry",
        create "inner asset" "inner" (.bound 0), choose (.brk "outer") (.cont "outer")]),
        validate "entry", next]),
    test "a labelled break may consume a deed before leaving nested loops" "core.check.loop" true
      (blk [acquire, .loop "outer" (.loop "inner" (blk [split "entry", .brk "outer"])), next]),
    test "a loop backedge cannot lose an inherited deed" "core.check.loop" false
      (blk [acquire, .loop "outer" (blk [split "entry", choose (.brk "outer") (.cont "outer")]), next]),
    test "a loop fallthrough cannot lose an inherited deed" "core.check.loop" false
      (blk [acquire, .loop "outer" (blk [split "entry", choose (.brk "outer") .skip]), next]),
    test "primitive deed ownership must agree at loop exits" "core.check.loop" false
      (blk [acquire, .loop "outer" (choose (blk [split "entry", .brk "outer"]) (.brk "outer")), next]),
    test "a labelled continue preserves its own loop entry deeds" "core.check.loop" false
      (blk [acquire, .loop "outer" (.loop "inner" (blk [split "entry",
        choose (.brk "outer") (.cont "outer")])), next])]

private def deedAssetCases : List Test := Id.run do
  let model := (deedPairProgram .pair)
  let loc carrier := ProofKernel.Term.app (.constant assetModel.name []) carrier
  let create name (proof : LT) := Stmt.deedStep (.create .bool deedTrue proof name (name ++ " deed"))
  let first := create "first" (boolRefl deedTrue)
  let second := create "second" (boolRefl deedTrue)
  let next := Stmt.ret (.nat 42) []
  let goal := proofApps "Eq" [1] [loc deedBool,.bound 0,.bound 0]
  let reflexivity := proofApps "Eq.refl" [1] [loc deedBool,.bound 0]
  let test name accept body : Test := {
    name, rule := "perm.loc", accept, run := if accept then some (.returned "42") else none
    prog := {model with fns := [{name := "main", ret := u32, body := some (blk (body ++ [next]))}]} }
  let ordinary := test "create cannot use an unmarked asset family" false [first]
  let finite := test "a finite representation cannot back fresh resource locations" false [first]
  let transparent := test "a resource location family must keep its representation opaque" false [first]
  let other := test "a different trait cannot designate a resource location family" false [first]
  let modelTests := [
    {ordinary with prog := {ordinary.prog with traits := [charterDecl]}},
    {finite with prog := {finite.prog with logicalDefinitions := [
      {assetModel with value := .lam (.sort 1) deedBool}]} },
    {transparent with prog := {transparent.prog with logicalDefinitions := [
      {assetModel with opaqueBody := false}]} },
    {other with prog := {other.prog with traits := model.traits ++ [
      {name := "Other", charterAsset := some assetModel.name}]}}]
  return modelTests ++ [
    test "create binds a typed asset usable in a logical proof" true
      [first,create "second" (.letE goal reflexivity (boolRefl deedTrue))],
    test "a created asset keeps its charter carrier" false
      [first,create "second" (.letE (loc charterUnit) (.bound 0) (boolRefl deedTrue))],
    test "two creates do not yield definitionally equal asset values" false
      [first,second,create "third" (.letE
        (proofApps "Eq" [1] [loc deedBool,.bound 1,.bound 0]) reflexivity (boolRefl deedTrue))]]

inductive DeedCallCase where
  | forward | borrow | borrowedAlias | wrongAsset | wrongStake | wrongArgument
  | useAfterMove | duplicateInput | duplicateReturn | borrowedReturn | borrowedSplit
  | bypass | cycle | bodyless | address | wrongReturn | dependent | wrongProof | sharedThenOwned
  deriving Inhabited, BEq

def deedCallProgram (which : DeedCallCase) : Program := Id.run do
  let base := deedPairProgram .pair
  let locTy := ProofKernel.Term.app (.constant assetModel.name []) deedBool
  let proofArg := which == .dependent || which == .wrongProof
  let proofDomain := boolEqual (.bound 0) deedTrue
  let domains := [locTy,deedBool] ++ if proofArg then [proofDomain] else []
  let ty : DeedType := {
    carrier := .bool
    asset := .bound (if proofArg then 2 else 1)
    stake := .bound (if proofArg then 1 else 0) }
  let borrowed := [.borrow, .borrowedAlias, .borrowedReturn, .borrowedSplit].contains which || which == .sharedThenOwned
  let input : DeedParam := {name := "input", mode := if borrowed then .shr else .val, ty}
  let twice := [DeedCallCase.borrowedAlias,.duplicateInput,.sharedThenOwned].contains which
  let needs := input :: if twice then [{input with
    name := "other"
    mode := if which == .sharedThenOwned then .val else input.mode}] else []
  let gives := if borrowed && which != .borrowedReturn && which != .sharedThenOwned then []
    else if which == .duplicateReturn then [ty,ty]
    else if which == .wrongReturn then [{ty with stake := deedFalse}] else [ty]
  let ret names := Stmt.ret .unit names
  let action operation := Stmt.deedStep operation
  let workerBody := match which with
    | .forward | .cycle => blk [action (.call (if which == .cycle then "worker" else "relay")
        [.bound 1,.bound 0] [.own "input"] ["output"]), ret ["output"]]
    | .borrow | .borrowedAlias => blk [action (.validate "input" "valid"),ret []]
    | .borrowedSplit => blk [action (.split "input" deedFalse deedTrue "left" "right"),ret []]
    | .duplicateReturn => ret ["input","input"]
    | .sharedThenOwned => ret ["other"]
    | _ => ret ["input"]
  let worker : FnDecl := {
    name := "worker"
    permissionStep := true
    deedContract := some {domains, needs, gives}
    body := if which == .bodyless then none else some workerBody }
  let relay : FnDecl := {worker with name := "relay", body := some (ret ["input"])}
  let create loc deed := action (.create .bool deedTrue (boolRefl deedTrue) loc deed)
  let returned := if gives.length == 2 then ["out","other out"] else if gives.isEmpty then [] else ["out"]
  let operand := if borrowed then LArg.shr "whole" else .own "whole"
  let stake := if which == .wrongStake then deedFalse
    else ProofKernel.Term.letE deedBool deedTrue (.bound 0)
  let args := [if which == .wrongArgument then deedTrue else .bound 0,stake] ++
    if which == .dependent then [boolRefl deedTrue]
    else if which == .wrongProof then [.constant "True.intro" []] else []
  let invoke := if which == .bypass then Stmt.step "worker" [] []
    else if which == .address then letv "address" (.fnPtr [] .unit) (.use (.fnAddr "worker"))
    else action (.call "worker" args
      (operand :: if which == .sharedThenOwned then [.own "whole"] else if twice then [operand] else []) returned)
  let validate := if borrowed || which == .useAfterMove then "whole" else "out"
  let mainBody := blk ([create "asset" (if which == .forward then "all" else "whole")] ++
    (if which == .wrongAsset then [create "second asset" "wrong"]
      else if which == .forward then [action (.split "all" deedFalse deedTrue "kept" "whole")] else []) ++
    [invoke] ++
    (if which == .forward then [action (.join "kept" "out" "joined"), action (.validate "joined" "result validity")]
      else if which == .bypass || which == .address then [] else [action (.validate validate "result validity")]) ++
    [.ret (.nat 42) []])
  return {base with fns := [{name := "main", ret := u32, body := some mainBody},worker] ++
    if which == .forward then [relay] else []}

private inductive TypedDeedMemberCase where
  | checked | default_ | abstract_ | wrongMode | wrongAsset | wrongResult | missingImplementation
  | runtimeBody | badProof | wrongCallMode | wrongCallAsset | illFormedDeclaration
  | indexed | wrongIndex | missingIndex | forgedIndexNames
  deriving BEq

private def typedDeedMemberProgram (which : TypedDeedMemberCase)
    (interveningAssets : Nat := 0) : Except String Program := do
  let base := deedCallProgram .borrow
  let [original, _] := base.fns | throw "expected a caller and deed helper"
  let some (.seq (.deedStep (.create carrier stake proof asset deed)) _) := original.body
    | throw "expected deed creation"
  let [charter] := base.traits | throw "expected Charter"
  let indexed := ([.indexed, .wrongIndex, .missingIndex, .forgedIndexNames] :
    List TypedDeedMemberCase).contains which
  let parameter : TypeParameter := {name := "R", discard := false}
  let bound : TraitApplication := {name := charter.name, receiver := .param "R"}
  let member : GenericFnDecl := {
    parameters := if indexed then [] else [parameter]
    bounds := if indexed then [] else [bound]
    logical := true
    definition := {name := "observe", permissionStep := true} }
  let interface : TraitDecl := {
    name := "InspectShared"
    members := [member]
    indices := if indexed then ["key"] else []}
  let application : TraitApplication := {
    name := interface.name
    receiver := .bool
    indices := if indexed then [.var "renamed key"] else []}
  let implementation : ImplDecl := {
    name := "Boolean inspector"
    application
    indices := if indexed then ["renamed key"] else []}
  let initial := {base with traits := interface :: base.traits}
  let signature scope name : Except String DeedContract := do
    let charterCarrier := if indexed then carrier else Ty.param "R"
    let (_,model,loc) ← LogicalWitness.deedDomains initial scope [] charterCarrier
    let domains := [loc, LogicalWitness.liftTerm 1 loc, LogicalWitness.liftTerm 2 model]
    let (_,validity) ← LogicalWitness.createRequirement initial scope domains charterCarrier (.bound 0)
    let ty : DeedType := {carrier := charterCarrier, asset := .bound 2, stake := .bound 0}
    return {domains, needs := [{name, mode := .shr, ty}], results := [validity], gives := []}
  let declarationScope := Generics.memberScope (Generics.traitScope interface) member
  let implementationScope := Generics.memberScope (Generics.implScope implementation) member
  let declared ← signature declarationScope "permission"
  let declared := {declared with indexInputs := if which == .forgedIndexNames then ["other"] else interface.indices}
  let declared := if which == TypedDeedMemberCase.illFormedDeclaration then {declared with domains := [.bound 99]} else declared
  let defaultBody := blk [.deedStep (.validate "permission" "valid"), .deedStep (.return_ [.bound 0] [])]
  let declaration := {member with definition := {member.definition with
    deedContract := some declared
    body := if which == TypedDeedMemberCase.default_ then some defaultBody else none}}
  let actual ← signature implementationScope "loan"
  let actual := {actual with indexInputs := implementation.indices}
  let actual := match which with
    | .wrongMode => {actual with needs := actual.needs.map fun p => {p with mode := .mut}}
    | .wrongAsset => {actual with needs := actual.needs.map fun p =>
        {p with ty := {p.ty with asset := .bound 1}}}
    | .wrongResult => {actual with results := [.constant "True" []]}
    | _ => actual
  let action := if which == TypedDeedMemberCase.runtimeBody then [Stmt.var "runtime data" .bool] else []
  let returned := if which == TypedDeedMemberCase.badProof || which == TypedDeedMemberCase.wrongResult then .constant "True.intro" [] else .bound 0
  let body := blk (action ++ [.deedStep (.validate "loan" "valid"), .deedStep (.return_ [returned] [])])
  let actualMember := {member with definition := {member.definition with
    deedContract := some actual, body := some body}}
  let implementation := {implementation with members := if which == TypedDeedMemberCase.default_ then [] else [actualMember]}
  let create := Stmt.deedStep (.create carrier stake proof asset deed)
  let other := if which == TypedDeedMemberCase.wrongCallAsset || which == .wrongIndex then
    [Stmt.deedStep (.create carrier stake proof "other asset" "other deed")]
    else []
  let callerApplication := if which == TypedDeedMemberCase.abstract_ then {application with receiver := .param "S"} else application
  let callerApplication := if indexed then {callerApplication with indices :=
    [.var (if which == .wrongIndex then "other asset" else if which == .missingIndex then "missing asset" else asset)]}
    else callerApplication
  let call := Stmt.deedStep (.callInstance
    (.member callerApplication "observe" (if indexed then [] else [carrier]) [])
    (if indexed then [.bound 0, stake] else [.bound 0, .bound 0, stake])
    [if which == TypedDeedMemberCase.wrongCallMode then .mut deed else .shr deed] ["proof"])
  let exhaust := Stmt.deedStep (.create carrier stake (.term (.bound 0)) "proof used" "new deed")
  let intervening := (List.range interveningAssets).map fun i =>
    Stmt.deedStep (.create carrier stake proof s!"extra asset {i}" s!"extra deed {i}")
  let client := {original with
    body := some (blk ([create] ++ other ++ intervening ++ [call,exhaust,.ret (.nat 42) []]))}
  let standalone := {original with body := some (.ret (.nat 42) [])}
  let program := {initial with
    traits := {interface with members := [declaration]} :: base.traits
    impls := if which == TypedDeedMemberCase.missingImplementation || which == TypedDeedMemberCase.illFormedDeclaration
      then base.impls else implementation :: base.impls }
  if which == TypedDeedMemberCase.abstract_ then
    let relay : GenericFnDecl := {
      parameters := [{name := "S", discard := false}]
      bounds := [callerApplication]
      definition := {client with name := "relay"} }
    let output := Place.loc "answer"
    let main := {original with body := some (blk [
      .var "answer" u32, .assign output (.instance (.function "relay" [.bool] []) [] [] []),
      .ret (.copy output) []])}
    return { program with fns := [main], genericFns := [relay] }
  return {program with fns := [if which == TypedDeedMemberCase.illFormedDeclaration then standalone else client]}

private def typedDeedMemberCases : List Test :=
  let check which name accept : Test := {
    name, rule := "core.check.generic-logic", accept,
    prog := match typedDeedMemberProgram which with
      | .ok prog => prog
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none }
  [check .checked "a typed charter member supplies checked evidence at a selected call" true,
    check .default_ "a typed charter member can use its checked default" true,
    check .abstract_ "a typed charter member supplies evidence through an abstract bound" true,
    check .wrongMode "a typed charter implementation cannot change the deed mode" false,
    check .wrongAsset "a typed charter implementation cannot change the deed asset" false,
    check .wrongResult "a typed charter implementation cannot change the proof result" false,
    check .missingImplementation "a typed charter member call requires selected evidence" false,
    check .runtimeBody "a typed charter member cannot hide a runtime operation" false,
    check .badProof "a typed charter member cannot return an unrelated proof" false,
    check .wrongCallMode "a typed charter member call checks the deed mode" false,
    check .wrongCallAsset "a typed charter member call checks the exact asset" false,
    check .illFormedDeclaration "an unused typed charter member requires a checked signature" false,
    check .indexed "a typed charter member uses the selected trait index as its logical input" true,
    check .wrongIndex "a typed charter member rejects another live trait index" false,
    check .missingIndex "a typed charter member rejects a trait index with no logical binding" false,
    check .forgedIndexNames "a typed charter member cannot rename its declared index ports" false]

def generatedIndexedDeedMemberChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let accept := seed % 2 == 0
    let which := if accept then TypedDeedMemberCase.indexed else .wrongIndex
    match typedDeedMemberProgram which (seed % 7) with
    | .ok program => (checkProgram program (some env)).isOk == accept
    | .error _ => false

private inductive IndexedCharterRelayCase where
  | checked | wrongKey | missingEvidence | localShadowsIndex
  deriving BEq

private def indexedCharterRelayProgram (which : IndexedCharterRelayCase) :
    Except String Program := do
  let p ← typedDeedMemberProgram (if which == .wrongKey then .wrongIndex else .indexed)
  let [caller] := p.fns | throw "expected one client"
  let traitDecl :: _ := p.traits | throw "expected the indexed trait"
  let [member] := traitDecl.members | throw "expected the indexed member"
  let some contract := member.definition.deedContract | throw "expected the member signature"
  let [key] := traitDecl.indices | throw "expected one trait index"
  let [input] := contract.needs | throw "expected a deed input"
  let shadows := which == .localShadowsIndex
  let bound : TraitApplication := {name := traitDecl.name, receiver := .param "S", indices := [.var key]}
  let relayName := "relay at a checked index"
  let some (.seq (.deedStep (.create carrier value validity _ _)) _) := caller.body
    | throw "expected client deed creation"
  let delegate name args := Stmt.deedStep
    (.callInstance (.member bound member.definition.name [] []) args [.shr name] ["relayed proof"])
  let body := if shadows then blk [
    .deedStep (.create carrier (LogicalWitness.liftTerm 1 value)
      (match validity with
      | .term term => .term (LogicalWitness.liftTerm 1 term)
      | .required site predicate => .required site predicate) key "local deed"),
    delegate "local deed" [.bound 0,LogicalWitness.liftTerm 1 value],
    .deedStep (.validate input.name "input validity"),
    .deedStep (.return_ [.bound 0] [])]
    else blk [
      delegate input.name [.bound 1,.bound 0],
      .deedStep (.return_ [.bound 0] [])]
  let relay : GenericFnDecl := {
    parameters := [{name := "S", discard := false}]
    bounds := if which == .missingEvidence then [] else [bound]
    definition := {
      name := relayName
      permissionStep := true
      lparams := if shadows then [] else [key]
      deedContract := some (if shadows then {contract with indexInputs := []} else contract)
      body := some body } }
  let rec forward : Stmt → Stmt
    | .seq a b => .seq (forward a) (forward b)
    | .deedStep (.callInstance (.member app _ _ _) args needs gives) =>
      let arguments := if shadows then .bound 0 :: args else args
      let indices := if shadows then [] else app.indices
      .deedStep (.callInstance (.function relayName [app.receiver] indices) arguments needs gives)
    | other => other
  return {p with fns := [{caller with body := caller.body.map forward}], genericFns := [relay]}

private def indexedCharterRelayCases : List Test :=
  let check which name accept : Test := {
    name, rule := "core.check.generic-logic", accept,
    prog := match indexedCharterRelayProgram which with
      | .ok program => program
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none }
  [check .checked "an erased generic helper forwards checked evidence indexed by a logical input" true,
   check .wrongKey "an erased generic helper rejects a deed at a different live input index" false,
   check .missingEvidence "an erased generic helper needs declared evidence at its input index" false,
   check .localShadowsIndex "creating a local key cannot retarget declared charter evidence" false]

private inductive NominalPermissionCase where
  | projected | differentDeclaration | overlap | materialized | runtimeArgument
  deriving BEq

private def nominalPermissionProgram (which : NominalPermissionCase) : Program :=
  let record : GenericPermissionDecl := {
    name := "Right", parameters := [{name := "Carrier", discard := false}], indices := ["key"] }
  let key := Term.var "key"
  let application carrier key : TraitApplication :=
    {name := "Output", receiver := .apply record.name [carrier] [key]}
  let provided name carrier result : ImplDecl := {
    name, indices := ["key"], application := application carrier key
    associated := [{name := "Value", value := result}]}
  let name := if which == .differentDeclaration then "OtherRight" else record.name
  let receiver := Ty.apply name [.bool] [.nat 7]
  let output := Ty.assoc "Output" receiver [] [] "Value" []
  let runtimeFn : GenericFnDecl := {
    parameters := [{name := "T", discard := false}]
    definition := {name := "ordinary local", ret := u32, body := some (blk [
      .var "place" (.param "T"), .ret (.nat 42) []])}}
  let body := if which == .materialized then blk [ .var "invented" receiver, .ret (.nat 42) []]
    else if which == .runtimeArgument then blk [
      .var "result" u32,
      .assign (.loc "result") (.instance (.function "ordinary local" [receiver] []) [] [] []),
      .ret (.copy (.loc "result")) []]
    else blk [.var "answer" output, .assign (.loc "answer") (.use (.nat 42)),
      .ret (.copy (.loc "answer")) []]
  { genericPermissions := [record, {record with name := "OtherRight"}]
    genericFns := if which == .runtimeArgument then [runtimeFn] else []
    traits := [{name := "Output", associated := [{name := "Value"}]}]
    impls := [provided "boolean right" .bool u32, provided "integer right" u32 .bool] ++
      (if which == .overlap then [{
        name := "same ordinary head at a different key"
        application := application .bool (.nat 81)
        associated := [{name := "Value", value := u32}]}] else [])
    fns := [{name := "main", ret := u32, body := some body}] }

private def nominalPermissionCases : List Test :=
  let case which name accept : Test := {
    name, rule := "core.check.generic", accept, prog := nominalPermissionProgram which
    run := if accept then some (.returned "42") else none }
  [case .projected "an erased permission head determines its associated output" true,
   case .differentDeclaration "an erased permission with another name has no selected evidence" false,
   case .overlap "permission keys do not distinguish overlapping ordinary heads" false,
   case .materialized "a nominal erased permission cannot be declared as a runtime local" false,
   case .runtimeArgument "an ordinary generic cannot materialize an erased permission argument" false]

private def boundedPermissionProgram (carrier : Ty) (boundName : String) : Program :=
  let parameter : TypeParameter := {name := "Carrier",discard := false}
  let bound : TraitApplication := {name := boundName,receiver := .param parameter.name}
  let declaration : GenericPermissionDecl := {
    name := "BoundedRight",parameters := [parameter],indices := ["key"],bounds := [bound]}
  let output ty key : TraitApplication := {name := "Output",receiver := .apply declaration.name [ty] [key]}
  let application := output carrier (.nat 7)
  let result := Ty.assoc application.name application.receiver [] [] "Value" []
  { genericPermissions := [declaration]
    traits := [{name := "CarrierModel"},{name := "Output",associated := [{name := "Value"}]}]
    impls := [
      {name := "boolean carrier",application := {name := "CarrierModel",receiver := .bool}},
      {name := "permission output",parameters := [parameter],indices := ["key"],
       application := output (.param parameter.name) (.var "key"),bounds := [bound],
       associated := [{name := "Value",value := u32}]}]
    fns := [{name := "main",ret := u32,body := some (blk [
      .var "selected" result, .assign (.loc "selected") (.use (.nat 42)), .ret (.copy (.loc "selected")) []])}] }

private def boundedPermissionCases : List Test :=
  let case carrier bound name accept : Test := {
    name,rule := "core.check.generic",accept,prog := boundedPermissionProgram carrier bound,
    run := if accept then some (.returned "42") else none}
  let good := boundedPermissionProgram .bool "CarrierModel"
  let uncheckedArgument : Ty := .apply "BoundedRight" [u32] [.nat 7]
  let marker : TraitDecl := {name := "Marker",parameters := [{name := "Arg",discard := false}]}
  let unused : GenericFnDecl := {
    parameters := [{name := "T"}]
    bounds := [{name := marker.name,receiver := .param "T",types := [uncheckedArgument]}]
    definition := {name := "unusable requirement",ret := u32,body := some (.ret (.nat 42) [])}}
  [case .bool "CarrierModel" "erased permission evidence checks the declared carrier bound" true,
   case u32 "CarrierModel" "an erased permission needs its declared carrier evidence" false,
   case .bool "MissingModel" "an erased permission cannot declare an unknown carrier bound" false,
   {name := "an erased permission bound is checked in an unused declaration",rule := "core.check.generic",
    accept := false,prog := {good with traits := marker :: good.traits,genericFns := [unused]}}]

private inductive PermissionStepCallChain where
  | selected | default_ | cycle | defaultCycle | unusedDefaultCycle
  deriving BEq

private def permissionStepCallChain (which : PermissionStepCallChain) : Except String Program := do
  let prog ← typedDeedMemberProgram .checked
  let [caller] := prog.fns | throw "expected main"
  let some (.seq create (.seq (.deedStep (.callInstance target inputs deeds results)) continuation)) := caller.body
    | throw "expected main's deed creation and call"
  let .member application name [carrier] [] := target | throw "expected a qualified member"
  let implementation :: rest := prog.impls | throw "expected the implementation"
  let [member] := implementation.members | throw "expected the override"
  let some signature := member.definition.deedContract | throw "expected a typed member"
  let [borrow] := signature.needs | throw "expected one input loan"
  let interface :: otherTraits := prog.traits | throw "expected the trait"
  let [declared] := interface.members | throw "expected the declaration"
  let some declaredContract := declared.definition.deedContract | throw "expected a declared contract"
  let [declaredLoan] := declaredContract.needs | throw "expected the declared loan"
  let relayName := "relay typed charter"
  let relayTarget := CallTarget.function relayName [.param "R"] []
  let callMember := CallTarget.member application name [.param "R"] []
  let arguments : List ProofKernel.Term := [.bound 2, .bound 1, .bound 0]
  let invoke (callee : CallTarget) (deed : String) := blk [
    .deedStep (.callInstance callee arguments [.shr deed] ["result"]),
    .deedStep (.return_ [.bound 0] [])]
  let relay := {member with definition := {member.definition with
    name := relayName, body := some (invoke callMember borrow.name)}}
  let program := {prog with
    fns := [{caller with body := some (blk [
      create, .deedStep (.callInstance (.function relayName [carrier] []) inputs deeds results),
      continuation])}]
    genericFns := [relay]}
  match which with
  | .selected => return program
  | .cycle =>
    let body := invoke relayTarget borrow.name
    return {program with impls := {implementation with members := [
      {member with definition := {member.definition with body := some body}}
    ]} :: rest}
  | .default_ | .defaultCycle =>
    let body := if which == PermissionStepCallChain.defaultCycle then invoke relayTarget declaredLoan.name else
      blk [.deedStep (.validate declaredLoan.name "valid"), .deedStep (.return_ [.bound 0] [])]
    let declared := {declared with definition := {declared.definition with body := some body}}
    return {program with
      traits := {interface with members := [declared]} :: otherTraits
      impls := {implementation with members := []} :: rest}
  | .unusedDefaultCycle =>
    let abstract := CallTarget.member {application with receiver := .param "Self"} name [.param "R"] []
    let declared := {declared with definition := {declared.definition with
      body := some (invoke abstract declaredLoan.name)}}
    return {prog with
      traits := {interface with members := [declared]} :: otherTraits
      impls := rest
      fns := [{caller with body := some (.ret (.nat 42) [])}]}

private def permissionStepCallChainCases : List Test :=
  let test which name accept : Test := {
    name, rule := "core.check.generic-logic", accept,
    prog := match permissionStepCallChain which with
      | .ok prog => prog
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none }
  [test .selected "an erased helper dispatches to a typed charter override" true,
   test .default_ "an erased helper dispatches to a typed charter default" true,
   test .cycle "a charter override cannot derive evidence through a mutual cycle" false,
   test .defaultCycle "a charter default cannot derive evidence through a mutual cycle" false,
   test .unusedDefaultCycle "an unused charter default cannot call itself" false]

private inductive RuntimeTypedMemberCase where
  | correct | wrongProof | wrongAsset | wrongRuntimeType | erasedCall | omittedContract
  deriving BEq

private def runtimeTypedMemberProgram (which : RuntimeTypedMemberCase) : Except String Program := do
  let program ← typedDeedMemberProgram .checked
  let [caller] := program.fns | throw "expected main"
  let some (.seq create (.seq (.deedStep (.callInstance target values deeds results)) (.seq useProof _))) := caller.body
    | throw "expected main's deed creation and call"
  let implementation :: otherImpls := program.impls | throw "expected the override"
  let [actual] := implementation.members | throw "expected one override"
  let interface :: otherTraits := program.traits | throw "expected the trait"
  let [declared] := interface.members | throw "expected one declared member"
  let some contract := actual.definition.deedContract | throw "expected a typed contract"
  let [loan] := contract.needs | throw "expected a shared deed port"
  let payload := Place.loc "payload"
  let runtime (member : GenericFnDecl) : GenericFnDecl := {
    member with
    logical := false
    definition := {member.definition with
      permissionStep := false, params := [{name := "payload", ty := u32, mode := .val}], ret := u32} }
  let proof := if which == RuntimeTypedMemberCase.wrongProof then
    ProofKernel.Term.constant "True.intro" [] else .bound 0
  let body := some (blk [.deedStep (.validate loan.name "valid"),
    .deedStep (.runtimeReturn (.copy payload) [proof] [])])
  let actual := runtime actual
  let actual := if which == RuntimeTypedMemberCase.omittedContract then
    {actual with definition := {actual.definition with
      deedContract := none, body := some (.ret (.copy payload) [])}}
    else {actual with definition := {actual.definition with body}}
  let declared := runtime declared
  let output := Place.loc "answer"
  let argument := if which == RuntimeTypedMemberCase.wrongRuntimeType then
    Operand.bool true else .nat 42
  let other := if which == RuntimeTypedMemberCase.wrongAsset then
    match create with
    | .deedStep (.create carrier value validity ..) =>
      [Stmt.deedStep (.create carrier value validity "other asset" "other deed")]
    | _ => []
    else []
  let values := if which == RuntimeTypedMemberCase.wrongAsset then
    [.bound 0, .bound 1] ++ values.drop 2 else values
  let operation := if which == RuntimeTypedMemberCase.erasedCall then
    DeedStep.callInstance target values deeds results
    else DeedStep.runtimeCallInstance output target [.val argument] values deeds results
  let caller := {caller with body := some (blk (
    [create] ++ other ++ [.var "answer" u32, .deedStep operation, useProof,
      .ret (if which == RuntimeTypedMemberCase.erasedCall then .nat 42 else .copy output) []]))}
  return {program with
    fns := [caller],
    traits := {interface with members := [declared]} :: otherTraits,
    impls := {implementation with members := [actual]} :: otherImpls}

private def runtimeTypedMemberCases : List Test :=
  let test which name accept : Test := {
    name, rule := "core.check.generic-logic", accept,
    prog := match runtimeTypedMemberProgram which with
      | .ok prog => prog
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none }
  [test .correct "a typed runtime member returns data and a checked proof" true,
   test .wrongProof "a typed runtime member rejects an unrelated proof result" false,
   test .wrongAsset "a typed runtime member checks the exact deed asset" false,
   test .wrongRuntimeType "a typed runtime member checks the ordinary argument type" false,
   test .erasedCall "an erased call cannot hide a typed runtime member" false,
   test .omittedContract "a runtime override cannot omit its typed deed contract" false]

private def exclusiveDeedPrograms : List (String × Bool × Program) := Id.run do
  let base := deedCallProgram .borrow
  let [client, worker] := base.fns | panic! "expected a caller and borrower"
  let some (.seq create _) := client.body | panic! "expected a creation"
  let some contract := worker.deedContract | panic! "expected a deed contract"
  let [input] := contract.needs | panic! "expected one deed input"
  let exclusive := {worker with deedContract := some {contract with needs := [{input with mode := .mut}]}}
  let overlapNeeds := [{input with mode := .mut}, {input with name := "other", mode := .shr}]
  let overlap := {exclusive with deedContract := some {contract with needs := overlapNeeds}}
  let splitBody := blk [.deedStep (.split "input" deedFalse deedTrue "left" "right"), .ret .unit []]
  let split := {exclusive with body := some splitBody}
  let relay (mode : Mode) : FnDecl :=
    let needs := [{input with mode := mode}]
    let relayContract := {contract with needs := needs}
    let relayBody := blk [.deedStep (.call "worker" [.bound 1, .bound 0] [.mut "input"] []), .ret .unit []]
    {worker with name := "relay", deedContract := some relayContract, body := some relayBody}
  let client (name : String) (args : List LArg) : FnDecl :=
    let call : Stmt := .deedStep (.call name [.bound 0, .constant "Bool.true" []] args [])
    let body := blk [create,call,.deedStep (.validate "whole" "still live"), .ret (.nat 42) []]
    {client with body := some body}
  return [
    ("typed deed helpers preserve the deed after an exclusive loan", true, {base with fns := [client "worker" [.mut "whole"], exclusive]}),
    ("typed deed helpers can reborrow an exclusive deed", true, {base with fns := [client "relay" [.mut "whole"], relay .mut, exclusive]}),
    ("shared deed loans cannot be reborrowed exclusively", false, {base with fns := [client "relay" [.shr "whole"], relay .shr, exclusive]}),
    ("exclusive and shared deed arguments cannot overlap", false, {base with fns := [client "worker" [.mut "whole", .shr "whole"], overlap]}),
    ("exclusive deed loans cannot consume their stake", false,
      {base with fns := [client "worker" [.mut "whole"], split]})]

private def exclusiveDeedCases : List Test :=
  exclusiveDeedPrograms.map fun (name, accept, prog) => {
    name, accept, prog, rule := "core.check.step"
    run := if accept then some (.returned "42") else none }

private def deedCallCases : List Test :=
  let test which name accept : Test := {
    name, rule := "core.check.step", prog := deedCallProgram which, accept
    run := if accept then some (.returned "42") else none }
  [test .forward "owned deed passes through two typed permission step calls" true,
    test .borrow "typed deed helper validates a borrowed deed without consuming it" true,
    test .borrowedAlias "typed deed helper permits two shared aliases of one deed" true,
    test .wrongAsset "typed permission step call rejects a deed at a different asset" false,
    test .wrongStake "typed permission step call rejects a different stake" false,
    test .wrongArgument "typed permission step call checks the type of its logical arguments" false,
    test .useAfterMove "typed permission step call consumes the original deed binding" false,
    test .duplicateInput "typed permission step call cannot transfer one owned deed twice" false,
    test .duplicateReturn "typed deed helper cannot return one deed twice" false,
    test .borrowedReturn "typed deed helper cannot return a borrowed deed by value" false,
    test .borrowedSplit "typed deed helper cannot split a borrowed deed" false,
    test .bypass "untyped permission step call cannot bypass the typed deed signature" false,
    test .cycle "typed permission step calls participate in the erased call cycle check" false,
    test .bodyless "typed deed signature requires a checked charter body" false,
    test .address "typed deed helper has no callable runtime address" false,
    test .wrongReturn "typed charter return checks the exact promised stake" false,
    test .dependent "typed permission step call supplies a proof about its preceding argument" true,
    test .wrongProof "typed permission step call rejects a proof unrelated to its preceding argument" false,
    test .sharedThenOwned "typed permission step call cannot consume an argument it also borrows" false]

inductive DeedResultCase where
  | create | validate | wrongAsset | separateAssets | wrongProof | missingProof | reusedName
  | malformedDomain | untypedReturn
  deriving BEq, Inhabited

def deedResultProgram (which : DeedResultCase) : Program := Id.run do
  let base := deedPairProgram .pair
  let loc := ProofKernel.Term.app (.constant assetModel.name []) deedBool
  let deed asset stake : DeedType := {carrier := .bool, asset, stake}
  let step := Stmt.deedStep
  let prime value (proof : LT) asset name := step (.create .bool value proof asset name)
  let createsProof := [.validate, .wrongProof, .missingProof, .malformedDomain].contains which
  let wrong := which == .wrongAsset
  let make : FnDecl := {
    name := "make"
    permissionStep := true
    deedContract := some {
      domains := [deedBool, boolEqual (.bound 0) (.bound 0)]
      needs := []
      results := [loc]
      gives := [deed (.bound 0) (.bound 2)] }
    body := some (blk ([prime (.bound 1) (.bound 0) "asset" "deed"] ++
      (if wrong then [prime (.bound 2) (.bound 1) "other asset" "other deed"] else []) ++
      [step (.return_ [.bound 0] ["deed"])])) }
  let validate : FnDecl := {
    name := "validate"
    permissionStep := true
    deedContract := some {
      domains := [loc, deedBool]
      needs := [{name := "borrowed", mode := .shr, ty := deed (.bound 1) (.bound 0)}]
      results := [deedBool, if which == .malformedDomain then .bound 100 else boolEqual (.bound 0) (.bound 0)]
      gives := [] }
    body := some (blk [step (.validate "borrowed" "valid"),
      if which == .missingProof then .ret .unit []
      else step (.return_ [if which == .wrongProof then deedFalse else .bound 1, .bound 0] [])]) }
  let makeFirst := step (.call "make" [deedTrue, boolRefl deedTrue] []
    ["first asset", if which == .reusedName then "first asset" else "first"])
  let run := if which == .untypedReturn then [step (.return_ [] [])]
    else if createsProof then [makeFirst,
      step (.call "validate" [.bound 0, deedTrue] [.shr "first"] ["value", "its proof"]),
      prime (.bound 1) (.bound 0) "second asset" "second",
      step (.validate "first" "still live")]
    else if which == .separateAssets then [makeFirst,
      step (.call "make" [deedTrue, boolRefl deedTrue] [] ["second asset", "second"]),
      step (.join "first" "second" "merged")]
    else [makeFirst, step (.validate "first" "valid")]
  let main : FnDecl := {name := "main", ret := u32, body := some (blk (run ++ [.ret (.nat 42) []]))}
  return {base with fns := [main, make] ++ if createsProof then [validate] else []}

private def deedResultCases : List Test :=
  let test which name accept : Test := {
    name, rule := "core.check.step", prog := deedResultProgram which, accept,
    run := if accept then some (.returned "42") else none }
  [test .create "typed permission step call returns an asset with its deed" true,
    test .validate "typed permission step call returns a value and its validity proof" true,
    test .wrongAsset "typed charter return must pair its deed with the actual asset" false,
    test .separateAssets "fresh assets from two permission step calls cannot be joined" false,
    test .wrongProof "typed charter return checks the proof against its returned value" false,
    test .missingProof "ordinary charter return cannot omit a typed proof result" false,
    test .reusedName "typed permission step call cannot give the same name to a value and deed" false,
    test .malformedDomain "typed charter signature validates each logical result type" false,
    test .untypedReturn "typed deed return needs a typed signature" false]

inductive RuntimeDeedResultCase where
  | correct | wrongProof | missingProof | wrongData
  deriving BEq, Inhabited

def runtimeDeedResultProgram (which : RuntimeDeedResultCase) (numberValue : Nat := 42)
    (contributes : Bool := true) : Program := Id.run do
  let base := deedResultProgram .validate
  let [main,make,validator] := base.fns | panic! "expected charter result fixtures"
  let some contract := validator.deedContract | panic! "expected a deed contract"
  let [required] := contract.needs | panic! "expected a single input deed"
  let contract := {contract with
    needs := [{required with mode := .val}]
    gives := [{carrier := .bool, asset := .bound 3, stake := .bound 1}]}
  let number := Place.loc "number"
  let data := if which == .wrongData then Operand.bool true else .copy number
  let stake := if contributes then deedTrue else deedFalse
  let opposite := if contributes then deedFalse else deedTrue
  let proof := if which == .wrongProof then boolRefl opposite else .bound 0
  let result := if which == .missingProof then Stmt.ret data ["borrowed"]
    else .deedStep (.runtimeReturn data [.bound 1,proof] ["borrowed"])
  let forward := {validator with
    name := "forward"
    permissionStep := false
    params := [{name := "number", mode := .val, ty := u32}]
    ret := u32
    deedContract := some contract
    body := some (blk [.deedStep (.validate "borrowed" "valid"), result])}
  let answer := Place.loc "answer"
  let body := blk [
    .deedStep (.call make.name [stake,boolRefl stake] [] ["loc","first"]),
    .var "answer" u32,
    .deedStep (.runtimeCall answer forward.name [.val (.nat numberValue)] [.bound 0,stake]
      [.own "first"] ["value","valid","returned"]),
    .deedStep (.create .bool (.bound 1) (.term (.bound 0)) "next loc" "next"),
    .deedStep (.validate "returned" "still valid"),
    .ret (.copy answer) []]
  return {base with fns := [{main with body := some body},make,forward]}

private def runtimeDeedResultCases : List Test :=
  let test which name accept : Test := {
    name, rule := "core.check.call", prog := runtimeDeedResultProgram which, accept,
    run := if accept then some (.returned "42") else none }
  [test .correct "a runtime deed call returns a value and its typed proof" true,
    test .wrongProof "a runtime deed return checks the proof against its value" false,
    test .missingProof "a runtime deed return cannot omit a typed proof" false,
    test .wrongData "a runtime deed return needs the declared data type" false]

def generatedRuntimeDeedResultChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let selected := sample % 4
    let which := ([.correct, .wrongProof, .missingProof, .wrongData] : List RuntimeDeedResultCase)[selected]!
    let program := runtimeDeedResultProgram which sample (sample / 4 % 2 == 0)
    let accept := which == .correct
    (checkProgram program (some env)).isOk == accept &&
      (!accept || runMain program == .returned (toString sample))

inductive DeedTransferCase where
  | correct | missingAssetEquality | wrongStakeProof | borrowed | moved
  deriving BEq, Inhabited

def deedTransferProgram (which : DeedTransferCase) (piece := true) (viaRecord := false) : Program := Id.run do
  let base := deedPairProgram .pair
  let carrier := Ty.bool
  let loc := ProofKernel.Term.app (.constant assetModel.name []) deedBool
  let sameAsset a b := proofApps "Eq" [1] [loc,a,b]
  let borrowed := which == .borrowed
  let original : DeedType := {carrier, asset := .bound 5, stake := .bound 2}
  let target : DeedType := {carrier, asset := .bound 4, stake := .bound 1}
  let asset : DeedIndex := {
    value := target.asset
    equality := if which == .missingAssetEquality then none else some (.bound 3) }
  let stake : DeedIndex := {
    value := target.stake
    equality := some (.bound (if which == .wrongStakeProof then 3 else 0)) }
  let transition := if viaRecord then [
      DeedRecordStep.declare "holder" [("owned",target)],
      .put "holder" "owned" "input",
      .pack "holder" [("owned", {asset := asset.equality, stake := stake.equality})],
      .unpack "holder", .take "holder" "owned" "moved"] |>.map (Stmt.deedStep ∘ DeedStep.record)
    else [.deedStep (.transfer "input" (some (asset,stake)) "moved")]
  let helper : FnDecl := {
    name := "transfer", permissionStep := true,
    deedContract := some {
      domains := [loc,loc,sameAsset (.bound 1) (.bound 0),deedBool,deedBool,
        boolEqual (.bound 1) (.bound 0)],
      needs := [{name := "input", mode := if borrowed then .shr else .val, ty := original}],
      gives := [target]},
    body := some (blk (transition ++
      (if which == .moved then [.deedStep (.validate "input" "stale")] else []) ++
      [.ret .unit ["moved"]]))}
  let value := if piece then deedTrue else deedFalse
  let main : FnDecl := {
    name := "main", ret := u32, body := some (blk [
    .deedStep (.create carrier value (boolRefl value) "asset" "deed"),
    .deedStep (.call helper.name [.bound 0,.bound 0,proofApps "Eq.refl" [1] [loc,.bound 0],
      value,value,boolRefl value] [if borrowed then .shr "deed" else .own "deed"] ["output"]),
    .deedStep (.transfer "output" none "renamed"),
    .deedStep (.validate "renamed" "valid"),
    .ret (.nat 42) []])}
  return {base with fns := [main,helper]}

private def deedTransferCases : List Test :=
  let test which name : Test := {
    name, rule := "perm.index-eq", prog := deedTransferProgram which,
    accept := which == .correct,
    run := if which == .correct then some (.returned "42") else none }
  [test .correct "deed transfer checks proofs of both index equalities",
    test .missingAssetEquality "deed transfer needs a proof for a different asset",
    test .wrongStakeProof "deed transfer needs equality at the stake type",
    test .borrowed "deed transfer cannot move a borrowed deed",
    test .moved "deed transfer consumes its original binding"]

def generatedDeedTransferChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let which := ([.correct, .missingAssetEquality, .wrongStakeProof, .borrowed, .moved]
      : List DeedTransferCase)[sample % 5]!
    let program := deedTransferProgram which (sample / 5 % 2 == 0)
    (checkProgram program (some env)).isOk == (which == .correct)

inductive DeedRecordCase where
  | correct | stale | empty | filled | alreadyTaken | packed | localArms | escaped
  | moved | reusedAfterMove | movedWhileOpen | moveIntoUsedBinding
  deriving BEq

def deedRecordProgram (which : DeedRecordCase) : Program := Id.run do
  let base := deedPairProgram .pair
  let holder (operation : DeedRecordStep) := Stmt.deedStep (.record operation)
  let declared : DeedType := {carrier := .bool, asset := .bound 1, stake := deedTrue}
  let setup := [
    Stmt.deedStep (.create .bool deedTrue (boolRefl deedTrue) "first" "original"),
    .deedStep (.create .bool deedFalse (boolRefl deedFalse) "second" "different"),
    holder (.declare "holder" [("owned",declared)])]
  let put deed := holder (.put "holder" "owned" deed)
  let take deed := holder (.take "holder" "owned" deed)
  let pack := holder (.pack "holder" [])
  let operations := match which with
    | .stale => [put "different", pack]
    | .empty => [pack]
    | .filled => [put "different",put "original"]
    | .alreadyTaken => [put "original",take "first take",take "second take"]
    | .packed => [put "original", pack,take "first take"]
    | .moved => [put "original", pack, holder (.move "holder" "forwarded"),
        holder (.unpack "forwarded"), holder (.take "forwarded" "owned" "restored"),
        .deedStep (.validate "restored" "valid"),
        .deedStep (.create .bool deedTrue (.term (.bound 0)) "third" "third deed")]
    | .reusedAfterMove => [put "original", pack, holder (.move "holder" "forwarded"),
        holder (.unpack "holder")]
    | .movedWhileOpen => [put "original", holder (.move "holder" "forwarded")]
    | .moveIntoUsedBinding => [put "original", pack, holder (.move "holder" "different")]
    | .localArms | .escaped => []
    | .correct => [put "different", take "actual", .deedStep (.validate "actual" "valid"),
        .deedStep (.create .bool deedFalse (.term (.bound 0)) "third" "third deed"),
        put "original", pack,holder (.unpack "holder"),take "restored"]
  let body := if which == .localArms || which == .escaped then
      let arm := blk (setup ++ [put "original",pack])
      blk ([.caseE (.bool true) (.cons "true" [] arm (.cons "false" [] arm .nil))] ++
        (if which == .escaped then [holder (.unpack "holder")] else []) ++ [.ret (.nat 42) []])
    else blk (setup ++ operations ++ [.ret (.nat 42) []])
  let main : FnDecl := {
    name := "main", ret := u32
    body := some body }
  return {base with fns := [main]}

def exclusiveRecordFieldCases : List Test := Id.run do
  let base := deedPairProgram .pair
  let field (op : DeedRecordStep) := Stmt.deedStep (.record op)
  let first : DeedType := {carrier := .bool, asset := .bound 1, stake := deedTrue}
  let second := {first with asset := .bound 0}
  let create loc deed := Stmt.deedStep (.create .bool deedTrue (boolRefl deedTrue) loc deed)
  let setup := [create "first" "left", create "second" "right",
    field (.declare "record" [("left",first),("right",second)]),
    field (.put "record" "left" "left"), field (.put "record" "right" "right"),
    field (.pack "record" [])]
  let left := field (.borrowMut "record" "left" "exclusive left")
  let right := field (.borrowMut "record" "right" "exclusive right")
  let shared := field (.borrow "record" "left" "shared left")
  let closeLeft := field (.release "exclusive left")
  let closeShared := field (.release "shared left")
  let test name accepted rest : Test :=
    let body := blk (setup ++ rest ++ [.ret (.nat 42) []])
    let main : FnDecl := {name := "main", ret := u32, body := some body}
    { name, rule := "values.alias.exclusive", accept := accepted,
      run := if accepted then some (.returned "42") else none,
      prog := {base with fns := [main]} }
  return [
    test "disjoint deed record fields retain their permissions through exclusive loans" true
      [left, right, closeLeft, shared, closeShared,
        field (.release "exclusive right"), field (.unpack "record"),
        field (.take "record" "left" "returned"), .deedStep (.validate "returned" "valid")],
    test "a shared field loan prevents an exclusive loan of the same deed" false
      [shared,left,closeLeft,closeShared],
    test "an exclusive field loan prevents a shared loan of the same deed" false
      [left,shared,closeShared,closeLeft],
    test "two exclusive loans cannot overlap the same deed field" false
      [left,field (.borrowMut "record" "left" "overlapping"),field (.release "overlapping"),closeLeft],
    test "a packed deed record cannot open before its exclusive field loan ends" false
      [left,field (.unpack "record"),closeLeft],
    test "an exclusive deed record field loan cannot escape" false [left]]

private def deedRecordCases : List Test :=
  let test which name : Test := let accepted := which == .correct || which == .localArms || which == .moved; {
    name, prog := deedRecordProgram which,
    rule := match which with
      | .correct | .alreadyTaken | .packed => "core.check.take"
      | .filled => "core.check.put"
      | .localArms | .escaped => "core.check.join"
      | .moved | .reusedAfterMove | .movedWhileOpen | .moveIntoUsedBinding => "core.check.move"
      | .stale | .empty => "core.check.pack",
    accept := accepted,
    run := if accepted then some (.returned "42") else none }
  [test .correct "taking an open deed field recovers its actual type",
    test .stale "packing a deed field checks the declared indices",
    test .empty "packing a deed record requires an occupied field",
    test .filled "put requires an empty deed field",
    test .alreadyTaken "a deed field can be taken only once",
    test .packed "a packed deed field must be opened before taking",
    test .localArms "deed records declared in separate arms are independent",
    test .escaped "a deed record declared in an arm cannot escape the join",
    test .moved "moving a packed deed record keeps its stored permission",
    test .reusedAfterMove "the original deed record is unavailable after moving it",
    test .movedWhileOpen "moving a deed record requires packing it first",
    test .moveIntoUsedBinding "a moved deed record needs a fresh destination",
    {name := "packing a deed field can use proved index equalities", rule := "core.check.pack",
      prog := deedTransferProgram .correct true true, accept := true, run := some (.returned "42")},
    {name := "packing a deed field rejects an unrelated proof", rule := "core.check.pack",
      prog := deedTransferProgram .wrongStakeProof true true, accept := false}]

def generatedDeedRecordChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let which := ([.correct, .missingAssetEquality, .wrongStakeProof, .borrowed, .moved]
      : List DeedTransferCase)[sample % 5]!
    let program := deedTransferProgram which (sample / 5 % 2 == 0) true
    (checkProgram program (some env)).isOk == (which == .correct)

inductive RecordCallCase where
  | correct | omittedDeed | wrongStake | wrongPayload
  deriving BEq

def recordCallProgram (which : RecordCallCase) (genericPayload : Bool := false) : Program := Id.run do
  let base := runtimeDeedResultProgram .correct
  let [main,make,forward] := base.fns | panic! "expected runtime deed fixtures"
  let some contract := forward.deedContract | panic! "expected a deed signature"
  let [asset, _] := contract.domains | panic! "expected an asset and a stake"
  let payload := Ty.param "T"
  let shape : StructDecl := {name := "Wrapped", fields := [("number",if genericPayload then payload else u32)], linear := true}
  let wrapped (element : Ty) := if genericPayload then Ty.apply shape.name [element] [] else Ty.named shape.name
  let contract := {contract with
    results := [asset]
    gives := [{carrier := .bool, asset := .bound 0, stake := .bound 1}]}
  let forward := {forward with
    params := [{name := "value", mode := .val, ty := wrapped payload}]
    ret := wrapped payload
    deedContract := some contract
    body := some (blk [.deedStep (.runtimeReturn (.move (.loc "value")) [.bound 1] ["borrowed"])])}
  let field (operation : DeedRecordStep) := Stmt.deedStep (.record operation)
  let initial : DeedType := {carrier := .bool, asset := .bound 0, stake := deedTrue}
  let result := {initial with stake := if which == .wrongStake then deedFalse else deedTrue}
  let deedArguments := if which == .omittedDeed then [] else [LArg.own "passed"]
  let argument := [Arg.val (.move (.loc "initial"))]
  let returned := ["result asset","returned"]
  let call := if genericPayload then
    DeedStep.runtimeCallInstance (.loc "result") (.function forward.name [u32] []) argument
      [.bound 0,deedTrue] deedArguments returned
    else DeedStep.runtimeCall (.loc "result") forward.name argument [.bound 0,deedTrue] deedArguments returned
  let body := blk [
    .deedStep (.call make.name [deedTrue,boolRefl deedTrue] [] ["asset","first"]),
    .var "initial" (wrapped u32), .unpack "initial",
    .assign (.field "initial" "number") (.use (.nat 42)), .pack "initial",
    field (.declare "initial fields" [("permission",initial)]),
    field (.put "initial fields" "permission" "first"), field (.pack "initial fields" []),
    field (.unpack "initial fields"), field (.take "initial fields" "permission" "passed"),
    .var "result" (wrapped (if which == .wrongPayload then .sint 32 else u32)), .deedStep call,
    field (.declare "result fields" [("permission",result)]),
    field (.put "result fields" "permission" "returned"), field (.pack "result fields" []),
    .destruct "result", field (.unpack "result fields"),
    field (.take "result fields" "permission" "recovered"), .deedStep (.validate "recovered" "valid"),
    .ret (if which == .wrongPayload then .nat 42 else .copy (.field "result" "number")) []]
  let main := {main with body := some body}
  if genericPayload then
    let parameters : List TypeParameter := [{name := "T", discard := false}]
    return {base with
      genericStructs := [{parameters, definition := shape}]
      genericFns := [{parameters, definition := forward}]
      fns := [main,make]}
  return {base with structs := [shape], fns := [main,make,forward]}

private def recordCallCases : List Test := [
  {name := "a call moves a record with its permission fields", rule := "core.check.call",
    prog := recordCallProgram .correct, accept := true, run := some (.returned "42")},
  {name := "a call cannot omit a record permission field", rule := "core.check.call",
    prog := recordCallProgram .omittedDeed, accept := false},
  {name := "a returned record cannot pack a different stake", rule := "core.check.pack",
    prog := recordCallProgram .wrongStake, accept := false},
  {name := "a generic record call checks the instantiated payload and deed", rule := "core.check.call",
    prog := recordCallProgram .correct true, accept := true, run := some (.returned "42")},
  {name := "a generic deed record call cannot change the ordinary payload type", rule := "core.check.call",
    prog := recordCallProgram .wrongPayload true, accept := false}]

inductive RecordCarrierCase where
  | correct | missingWitness | wrongAsset | withProof | wrongProof
  deriving BEq

def recordCarrierProgram (test : RecordCarrierCase) : Except String Program := do
  let base ← runtimeDeedInstanceProgram .correct
  let [main] := base.fns | throw "expected the runtime entry"
  let [forward] := base.genericFns | throw "expected the generic relay"
  let some (.seq (.deedStep (.create carrier value validity asset deed)) _) := main.body
    | throw "expected the original deed creation"
  let some contract := forward.definition.deedContract | throw "expected the deed contract"
  let withProof := test == .withProof || test == .wrongProof
  let contract := if withProof then {contract with
    results := [.constant "True" []]
    gives := contract.gives.map fun ty => {ty with
      asset := LogicalWitness.liftTerm 1 ty.asset
      stake := LogicalWitness.liftTerm 1 ty.stake}} else contract
  let shape : StructDecl := {name := "WrappedCarrier", fields := [("value",u32)], linear := true}
  let wrapped (charter : Ty) := Ty.apply shape.name [charter] []
  let forwardType := wrapped (.param "R")
  let resultValue := Operand.move (.loc "record")
  let result := if withProof then
    .deedStep (.runtimeReturn resultValue
      [.constant (if test == .wrongProof then "False" else "True.intro") []] ["owned"])
    else Stmt.ret resultValue ["owned"]
  let forward := {forward with definition := {forward.definition with
    params := [{name := "record", mode := .val, ty := forwardType}]
    ret := forwardType
    deedContract := some contract
    body := some result}}
  let field (op : DeedRecordStep) := Stmt.deedStep (.record op)
  let initial : DeedType := {carrier, asset := .bound 0, stake := value}
  let input (charter : Ty) := [.var "input" (wrapped charter), .unpack "input",
    .assign (.field "input" "value") (.use (.nat 42)), .pack "input"]
  let setup := [Stmt.deedStep (.create carrier value validity asset deed)] ++ input carrier ++ [
    field (.declare "in fields" [("permission",initial)]), field (.put "in fields" "permission" deed),
    field (.pack "in fields" []), field (.unpack "in fields"), field (.take "in fields" "permission" "passed"),
    .var "output" (wrapped carrier),
    .deedStep (.runtimeCallInstance (.loc "output") (.function forward.definition.name [carrier] [])
      [.val (.move (.loc "input"))] [.bound 0,value] [.own "passed"]
      (if withProof then ["proof", "returned"] else ["returned"]))]
  let other := if test == .wrongAsset then
    [Stmt.deedStep (.create carrier value validity "other asset" "other deed")] else []
  let expected := if withProof then {initial with asset := .bound 1} else initial
  let finish := [field (.declare "out fields" [("permission",expected)]),
    field (.put "out fields" "permission" "returned"), field (.pack "out fields" []),
    .destruct "output", field (.unpack "out fields"), field (.take "out fields" "permission" "recovered"),
    .deedStep (.validate "recovered" "valid"), .ret (.copy (.field "output" "value")) []]
  let body := if test == .missingWitness then
    input .bool ++ [.destruct "input", .ret (.copy (.field "input" "value")) []]
    else setup ++ other ++ finish
  return {base with
    genericStructs := [{parameters := forward.parameters, bounds := forward.bounds, definition := shape}]
    genericFns := [forward]
    fns := [{main with body := some (blk body)}]}

private def recordCarrierCases : List Test :=
  let fixture test name rule accept : Test := {
    name, rule, accept,
    prog := match recordCarrierProgram test with
      | .ok program => program
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none }
  [fixture .correct "a deed record carries its selected generic charter" "perm.value" true,
    fixture .missingWitness "a generic deed record requires its declared Charter bound" "core.check.generic-logic" false,
    fixture .wrongAsset "a record with a generic charter rejects a deed from a different asset" "core.check.pack" false,
    fixture .withProof "a runtime call returns a deed record alongside a proof" "core.check.call" true,
    fixture .wrongProof "returning a deed record still checks the accompanying proof" "core.check.call" false]

inductive RecordBorrowCase where
  | straight | badCallee | branch | loop | active | escapeArm | escapeLoop | consumeLoan
  | named | heldMove | earlyRelease | matchedRelease | asymmetricRelease | jumpRelease | abortLoan
  deriving BEq, Inhabited

def sharedRecordProgram (test : RecordBorrowCase) (number := 42) (takeArm := true) : Except String Program := do
  let base ← recordCarrierProgram .correct
  let original ← runtimeDeedInstanceProgram .correct
  let [main] := original.fns | throw "expected the runtime entry"
  let [inspect] := base.genericFns | throw "expected a generic function"
  let [shape] := base.genericStructs | throw "expected a generic record"
  let some (.seq (.deedStep (.create carrier value validity asset deed)) _) := main.body
    | throw "expected the original deed creation"
  let some contract := inspect.definition.deedContract | throw "expected a deed contract"
  let borrowed := {contract with needs := contract.needs.map fun p => {p with mode := .shr}, gives := []}
  let read := if test == .badCallee then DeedStep.transfer "owned" none "stolen" else .validate "owned" "valid"
  let inspect := {inspect with definition := {inspect.definition with
    name := "inspect", params := inspect.definition.params.map fun p => {p with mode := .shr},
    ret := u32, deedContract := some borrowed,
    body := some (blk [.deedStep read, .ret (.copy (.field "record" "value")) []])}}
  let field (step : DeedRecordStep) := Stmt.deedStep (.record step)
  let ty : DeedType := {carrier, asset := .bound 0, stake := value}
  let start := [
    .deedStep (.create carrier value validity asset deed),
    .var "input" (.apply shape.definition.name [carrier] []),
    .unpack "input", .assign (.field "input" "value") (.use (.nat number)), .pack "input",
    field (.declare "fields" [("permission",ty)]), field (.put "fields" "permission" deed),
    field (.pack "fields" [])]
  let read (loan : String) (record := "input") := Stmt.deedStep (.runtimeCallInstance (.loc "output")
    (.function inspect.definition.name [carrier] []) [.shr (.loc record)] [.bound 0,value] [.shr loan] [])
  let borrow (loan : String) := field (.borrow "fields" "permission" loan)
  let release (loan : String) := field (.release loan)
  let validate (loan : String) := Stmt.deedStep (.validate loan (loan ++ " validity"))
  let choose (condition : Bool) (yes no : Stmt) :=
    Stmt.caseE (.bool condition) (.cons "true" [] yes (.cons "false" [] no .nil))
  let readRecord := match test with
    | .straight | .badCallee => [field (.unpack "fields"), field (.take "fields" "permission" "loan"),
      .var "output" u32, read "loan", field (.put "fields" "permission" "loan"), field (.pack "fields" [])]
    | .branch | .escapeArm => [.var "output" u32,
      choose takeArm (blk ([borrow "loan", read "loan"] ++ (if test == .branch then [release "loan"] else [])))
        (.assign (.loc "output") (.use (.nat number)))]
    | .loop | .escapeLoop => [.var "output" u32,
      .loop "again" (choose true (blk [borrow "exit", validate "exit", release "exit", .brk "again"])
        (blk ([borrow "next", validate "next"] ++ (if test == .loop then [release "next"] else []) ++ [.cont "again"]))),
      .assign (.loc "output") (.use (.nat number))]
    | .active => [.var "output" u32, borrow "first", borrow "second", read "first", release "first",
      field (.unpack "fields"), field (.pack "fields" []), release "second"]
    | .consumeLoan => [.var "output" u32, borrow "loan", read "loan",
      .deedStep (.transfer "loan" none "stolen"), release "loan"]
    | .named | .heldMove =>
      let moveOwner := if test == .heldMove then [.destruct "input"] else []
      [.var "output" u32, choose true
        (blk ([.hold "view" .shr (.loc "input"), borrow "loan", read "loan" "view", release "loan"] ++
          moveOwner ++ [.release "view"]))
        (blk ([.assign (.loc "output") (.use (.nat number))] ++ moveOwner))]
    | .earlyRelease => [.var "output" u32, borrow "loan",
      choose takeArm (blk [validate "loan", release "loan", .destruct "input", .ret (.nat number) []])
        (blk [validate "loan", .assign (.loc "output") (.use (.nat number))]),
      release "loan"]
    | .abortLoan => [.var "output" u32, borrow "loan",
      choose takeArm .abort
        (blk [validate "loan", .assign (.loc "output") (.use (.nat number))]),
      release "loan"]
    | .matchedRelease | .asymmetricRelease => [.var "output" u32, borrow "loan",
      choose takeArm (release "loan") (if test == .matchedRelease then release "loan" else .skip),
      .assign (.loc "output") (.use (.nat number))]
    | .jumpRelease => [.var "output" u32,
      .loop "again" (blk [borrow "loan", choose true
        (blk [release "loan", .brk "again"])
        (blk [release "loan", .cont "again"])]),
      .assign (.loc "output") (.use (.nat number))]
  let finish := (if test == .heldMove then [] else [.destruct "input"]) ++ [
    field (.unpack "fields"), field (.take "fields" "permission" "recovered"),
    .deedStep (.validate "recovered" "still valid"), .ret (.copy (.loc "output")) []]
  return {base with genericFns := [inspect], fns := [{main with body := some (blk (start ++ readRecord ++ finish))}]}

private def sharedRecordCases : List Test :=
  let fixture test name rule accept : Test := {
    name, rule, accept,
    prog := match sharedRecordProgram test with
      | .ok program => program
      | .error message => panic! message,
    run := if test == .abortLoan then some .aborted else if accept then some (.returned "42") else none }
  [fixture .straight "a shared call returns a record's deed to the owner" "perm.value" true,
   fixture .badCallee "a shared record parameter cannot consume its deed" "perm.value" false,
   fixture .branch "a branch may borrow a deed field of an outer record" "values.alias" true,
   fixture .loop "a loop may release an outer record loan on every edge" "values.alias" true,
   fixture .active "releasing one shared field loan leaves the other in force" "values.alias.exclusive" false,
   fixture .escapeArm "a record loan cannot escape its case arm" "values.alias.extent" false,
   fixture .escapeLoop "a record loan cannot escape through a loop backedge" "values.alias.extent" false,
   fixture .consumeLoan "a shared record loan cannot be consumed" "perm.value" false,
   fixture .named "a named shared record alias can be passed with its deed field" "values.alias" true,
   fixture .heldMove "a named shared record alias prevents moving the owner" "values.alias.exclusive" false,
   fixture .earlyRelease "an early return may release an enclosing deed field loan" "values.alias.extent" true,
   fixture .matchedRelease "both continuing arms may end the same inherited deed field loan" "core.check.join" true,
   fixture .asymmetricRelease "continuing arms must agree on an inherited deed field loan" "core.check.join" false,
   fixture .jumpRelease "a nested jump may release an enclosing deed field loan" "values.alias.extent" true,
   fixture .abortLoan "process abort needs no deed field loan cleanup" "ops.abort" true]

private def erasedRecordBorrow (consume : Bool) : Except String Program := do
  let base ← sharedRecordProgram .straight
  let [main] := base.fns | throw "expected the runtime entry"
  let [inspect] := base.genericFns | throw "expected a record reader"
  let some (.seq (.deedStep (.create carrier value validity asset deed)) _) := main.body
    | throw "expected deed creation"
  let read := if consume then DeedStep.transfer "owned" none "stolen" else .validate "owned" "valid"
  let inspect := {inspect with definition := {inspect.definition with
    params := [], ret := .unit, permissionStep := true,
    body := some (blk [.deedStep read, .ret .unit []])}}
  let field (step : DeedRecordStep) := Stmt.deedStep (.record step)
  let ty : DeedType := {carrier, asset := .bound 0, stake := value}
  let body := blk [
    .deedStep (.create carrier value validity asset deed),
    field (.declare "fields" [("permission", ty)]),
    field (.put "fields" "permission" deed),
    field (.pack "fields" []),
    field (.borrow "fields" "permission" "loan"),
    .deedStep (.callInstance (.function inspect.definition.name [carrier] [])
      [.bound 0, value] [.shr "loan"] []),
    field (.release "loan"),
    field (.unpack "fields"),
    field (.take "fields" "permission" "recovered"),
    .deedStep (.validate "recovered" "still valid"),
    .ret (.nat 42) []]
  return {base with genericFns := [inspect], fns := [{main with body := some body}]}

def erasedRecordBorrowCases : List Test :=
  [(false, "an erased permission step can borrow a logical record's deed"),
    (true, "an erased permission step cannot consume a shared record's deed")].map fun (consume, name) => {
      name, rule := "logic.fn.kinds", accept := !consume,
      prog := match erasedRecordBorrow consume with
        | .ok prog => prog
        | .error message => panic! message,
      run := if consume then none else some (.returned "42") }

private def erasedRecordRoundTrip (reuse : Bool) : Except String Program := do
  let base ← erasedRecordBorrow false
  let [main] := base.fns | throw "expected the runtime entry"
  let [inspect] := base.genericFns | throw "expected a typed record helper"
  let some signature := inspect.definition.deedContract | throw "expected a typed signature"
  let some input := signature.needs.head? | throw "expected a deed input"
  let some (.seq (.deedStep (.create carrier value validity asset deed)) _) := main.body
    | throw "expected deed creation"
  let contract : DeedContract := {signature with
    needs := signature.needs.map fun input => {input with mode := .val}
    gives := [{input.ty with asset := .bound 1, stake := .bound 0}]
    results := signature.domains.map (ProofLoop.shift signature.domains.length ·)}
  let inspect := {inspect with definition := {inspect.definition with
    deedContract := some contract,
    body := some (.deedStep (.return_ [.bound 1, .bound 0] ["owned"]))}}
  let field (step : DeedRecordStep) := Stmt.deedStep (.record step)
  let ty : DeedType := {carrier, asset := .bound 0, stake := value}
  let steps := [
    .deedStep (.create carrier value validity asset deed),
    field (.declareLinear "owned record" [("permission", ty)]),
    field (.put "owned record" "permission" deed),
    field (.pack "owned record" []),
    field (.unpack "owned record"),
    field (.take "owned record" "permission" "moved"),
    .deedStep (.callInstance (.function inspect.definition.name [carrier] [])
      [.bound 0, value] [.own "moved"] ["loc", "value", "returned"]),
    field (.declareLinear "result record" [("permission", {carrier, asset := .bound 1, stake := .bound 0})]),
    field (.put "result record" "permission" "returned"),
    field (.pack "result record" []),
    field (.unpack "result record"),
    field (.take "result record" "permission" "recovered"),
    .deedStep (.validate "recovered" "valid")]
  let steps := steps ++ (if reuse then [.deedStep (.validate "moved" "invalid")] else [])
  return {base with genericFns := [inspect], fns := [{main with body := some (blk (steps ++ [.ret (.nat 42) []]))}]}

def erasedRecordRoundTripCases : List Test :=
  [(false, "an erased step can return a record's owned deed with its indices"),
    (true, "an erased record return does not restore the consumed input")].map fun (reuse, name) => {
      name, rule := "logic.fn.kinds", accept := !reuse,
      prog := match erasedRecordRoundTrip reuse with
        | .ok prog => prog
        | .error message => panic! message,
      run := if reuse then none else some (.returned "42") }

private def erasedRecordState (wrongCount : Bool) : Except String Program := do
  let base ← erasedRecordBorrow false
  let [entry] := base.fns | throw "expected the caller"
  let [inspect] := base.genericFns | throw "expected the record reader"
  let some signature := inspect.definition.deedContract | throw "expected typed record inputs"
  let some (.seq (.deedStep (.create carrier value validity asset deed)) _) := entry.body
    | throw "expected deed creation"
  let natType : LT := .constant "Nat" []
  let number : LT := .nat "42"
  let equality (a b : LT) : LT := .app (.app (.app (.constant "Eq" [1]) natType) a) b
  let reflexivity (a : LT) : LT := .app (.app (.constant "Eq.refl" [1]) natType) a
  let needs := signature.needs.map fun input =>
    let ty := {input.ty with
      asset := ProofLoop.shift 2 input.ty.asset
      stake := ProofLoop.shift 2 input.ty.stake}
    {input with ty}
  let contract : DeedContract := {signature with
    domains := signature.domains ++ [natType, equality (.bound 0) number]
    needs
    results := [natType, equality (.bound 0) (.bound 2)]}
  let inspect := {inspect with definition := {inspect.definition with
    deedContract := some contract
    body := some (.deedStep (.return_ [.bound 1, reflexivity (.bound 1)] []))}}
  let field (step : DeedRecordStep) := Stmt.deedStep (.record step)
  let ty : DeedType := {carrier, asset := .bound 0, stake := value}
  let count : LT := if wrongCount then .nat "41" else number
  let body := blk [
    .deedStep (.create carrier value validity asset deed),
    field (.declare "fields" [("permission", ty)]),
    field (.put "fields" "permission" deed),
    field (.pack "fields" []),
    field (.borrow "fields" "permission" "loan"),
    .deedStep (.callInstance (.function inspect.definition.name [carrier] [])
      [.bound 0, value, count, reflexivity number] [.shr "loan"] ["count", "equal"]),
    field (.release "loan"),
    field (.unpack "fields"),
    field (.take "fields" "permission" "recovered"),
    .deedStep (.validate "recovered" "still valid"),
    .ret (.nat 42) []]
  return {base with genericFns := [inspect], fns := [{entry with body := some body}]}

def erasedRecordStateCases : List Test :=
  [(false, "an erased record call checks a contract over its borrowed state"),
    (true, "a borrowed record requirement must prove the supplied state")].map fun (wrong, name) => {
      name, rule := "perm.state", accept := !wrong,
      prog := match erasedRecordState wrong with
        | .ok prog => prog
        | .error message => panic! message,
      run := if wrong then none else some (.returned "42") }

private def erasedRecordSnapshot (changed : Bool) : Except String Program := do
  let base ← erasedRecordState false
  let [inspect] := base.genericFns | throw "expected the record reader"
  let some contract := inspect.definition.deedContract | throw "expected a typed signature"
  let con (name : String) (levels : List ProofKernel.Univ) : LT := .constant name levels
  let apps (f : LT) (args : List LT) := args.foldl ProofKernel.Term.app f
  let natType := con "Nat" []
  let unitType := con "PUnit" [1]
  let unitValue := con "PUnit.unit" [1]
  let eq (ty x y : LT) := apps (con "Eq" [1]) [ty,x,y]
  let refl (ty x : LT) := apps (con "Eq.refl" [1]) [ty,x]
  let second (number : LT) :=
    let evidence := eq natType number number
    apps (con "PSigma" [0,1]) [evidence, .lam evidence unitType]
  let fields := ProofKernel.Term.lam natType (second (.bound 0))
  let payload := apps (con "PSigma" [1,1]) [natType, fields]
  let snapshot (number : LT) :=
    let evidence := eq natType number number
    let tail := apps (con "PSigma.mk" [0,1])
      [evidence, .lam evidence unitType, refl natType number, unitValue]
    apps (con "PSigma.mk" [1,1]) [natType, fields, number, tail]
  let expected := snapshot (if changed then .nat "41" else .bound 2)
  let result := eq payload (snapshot (.bound 0)) expected
  let contract := {contract with results := [natType, result]}
  let body := Stmt.deedStep (.return_ [.bound 1, refl payload (snapshot (.bound 1))] [])
  return {base with genericFns := [{inspect with definition := {inspect.definition with
    deedContract := some contract, body := some body}}]}

def erasedRecordSnapshotCases : List Test :=
  [(false, "a borrowed permission snapshot preserves its dependent logical fields"),
    (true, "an erased snapshot proof cannot change the captured logical state")].map fun (changed, name) => {
      name, rule := "types.logical.snapshot.perm", accept := !changed,
      prog := match erasedRecordSnapshot changed with
        | .ok prog => prog
        | .error message => panic! message,
      run := if changed then none else some (.returned "42") }

private inductive PermissionLawCase where
  | checked | wrongAsset | forgedProof
  deriving BEq, Inhabited

private def permissionLaw (which : PermissionLawCase) (count := 42) : Except String Program := do
  let base ← erasedRecordState false
  let [entry] := base.fns | throw "expected the permission law caller"
  let [declaration] := base.genericFns | throw "expected the borrowed record helper"
  let some contract := declaration.definition.deedContract | throw "expected typed inputs"
  let [locType, stakeType, _, _] := contract.domains | throw "expected record binders"
  let [deedPort] := contract.needs | throw "expected a deed field"
  let some (.seq (.deedStep (.create carrier value validity asset deed)) _) := entry.body
    | throw "expected deed creation"
  let nat : LT := .constant "Nat" []
  let number : LT := .nat (toString count)
  let apps name args := args.foldl ProofKernel.Term.app (.constant name [1])
  let equal a b := apps "Eq" [nat,a,b]
  let refl a := apps "Eq.refl" [nat,a]
  let firstCount : LT := .bound 3
  let secondCount : LT := .bound 1
  let motive : LT := .lam nat (.lam (equal (.bound 2) (.bound 0))
    (.pi (equal (.bound 5) (.bound 1)) (equal (.bound 6) (.bound 4))))
  let agrees := if which == .forgedProof then refl firstCount else
    .app (proofApps "Eq.rec" [0,1] [nat,secondCount,motive,
      .lam (equal firstCount secondCount) (.bound 0),number,.bound 0]) (.bound 2)
  let signature : DeedContract := {contract with
    domains := [locType,stakeType,nat,equal (.bound 0) number,nat,equal (.bound 0) number]
    needs := ["first","second"].map fun name => {deedPort with name, ty := {
      deedPort.ty with asset := .bound 5, stake := .bound 4}}
    results := [equal firstCount secondCount]}
  let name := "compare borrowed permission state"
  let law := {declaration with definition := {declaration.definition with
    name, deedContract := some signature,
    body := some (.deedStep (.return_ [agrees] []))}}
  let (acquire, first, key) : List Stmt × String × LT := if which == .wrongAsset then
    ([.deedStep (.create carrier value validity "other asset" "second")],deed,.bound 1)
    else ([.deedStep (.split deed value value "first" "second")],"first",.bound 0)
  let steps := [Stmt.deedStep (.create carrier value validity asset deed)] ++ acquire ++ [
    .deedStep (.callInstance (.function name [carrier] []) [key,value,number,refl number,number,refl number]
      [.shr first,.shr "second"] ["state agrees"]),
    .deedStep (.validate first "first is still live"),
    .deedStep (.validate "second" "second is still live"),
    .ret (.nat 42) []]
  return {base with genericFns := [law], fns := [{entry with body := some (blk steps)}]}

def permissionLawCases : List Test :=
  let test which name accept : Test := {
    name, rule := "perm.fungible", accept,
    prog := match permissionLaw which with
      | .ok prog => prog
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none}
  [test .checked "a permission law proves equality of two independently borrowed states" true,
   test .wrongAsset "a permission law cannot borrow one deed at a different index" false,
   test .forgedProof "a permission law cannot replace a two-borrow proof with reflexivity" false]

def generatedPermissionLawChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let which := #[PermissionLawCase.checked,.wrongAsset,.forgedProof][sample % 3]!
    match permissionLaw which sample with
    | .error _ => false
    | .ok program =>
      let accept := which == .checked
      (checkProgram program (some env)).isOk == accept &&
        (!accept || runMain program == .returned "42")

private inductive PackedPermissionCase where
  | checked | wrongKey | wrongType | wrongField | wrongValue | repacked | abandoned
  | invalidLayout | missingCharter
  deriving BEq, Inhabited

private def packedPermissionProgram (which : PackedPermissionCase) (number := 42) : Except String Program := do
  let base ← erasedRecordState false
  let [entry] := base.fns | throw "expected a record caller"
  let some (.seq (.deedStep (.create carrier value validity asset deed)) _) := entry.body
    | throw "expected a deed creation"
  let (_,_,assetType) ← LogicalWitness.deedDomains base {} [] carrier
  let nat : LT := .constant "Nat" []
  let schema : DeedType := {carrier,asset := .bound 1,stake := value}
  let layout : PermissionRecordLayout := {
    indices := [assetType],values := [("count",nat)]
    fields := [("held",if which == .invalidLayout then {schema with asset := .nat "0"} else schema)]}
  let declaration : GenericPermissionDecl := {name := "Right",indices := ["key"],layout := some layout}
  let applied ty key := Ty.apply ty [] [.var key]
  let creates := [Stmt.deedStep (.create carrier value validity asset deed)]
  let creates := creates ++ (if which == .wrongKey then
    [.deedStep (.create carrier value validity "other key" "other deed")] else [])
  let depth := if which == .wrongKey then 1 else 0
  let field := if which == .wrongField then "other field" else "held"
  let count : LT := if which == .wrongValue then .constant "Bool.true" [] else .nat (toString number)
  let borrowType := if which == .wrongType then "AnotherRight" else declaration.name
  let borrowKey := if which == .wrongKey then "other key" else asset
  let write (s : DeedRecordStep) := Stmt.deedStep (.record s)
  let steps := creates ++ [
    write (.declare "right" [(field,{schema with asset := .bound depth})]),
    write (.put "right" field deed),
    write (.packAs "right" (applied declaration.name asset) [count] [])]
  let steps := steps ++ (if which == .repacked then [write (.unpack "right"),write (.pack "right" [])] else [])
  let steps := steps ++ [
    write (.borrowAs "right" (applied borrowType borrowKey) field "loan" .shr),
    .deedStep (.validate "loan" "proof"),
    write (.release "loan")]
  let steps := steps ++ (if which == .abandoned then [] else
    [write (.unpack "right"),write (.take "right" field "recovered")])
  let body := if which == .invalidLayout || which == .missingCharter then .ret (.nat 42) []
    else blk (steps ++ [.ret (.nat number) []])
  let base := if which == .missingCharter then {base with traits := [],impls := []} else base
  return {base with
    genericFns := []
    genericPermissions := [declaration,{declaration with name := "AnotherRight"}]
    fns := [{entry with body := some body}]}

private def packedPermissionCases : List Test :=
  let test which name accept : Test := {
    name,rule := "perm.fields",accept,
    prog := match packedPermissionProgram which with
      | .ok prog => prog
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none}
  [test .checked "a packed nominal permission lends its checked field at the declared key" true,
   test .wrongKey "a packed nominal permission cannot be borrowed at a different live key" false,
   test .wrongType "a packed nominal permission retains its declaration through a field loan" false,
   test .wrongField "packing a nominal permission checks the declared deed fields" false,
   test .wrongValue "packing a nominal permission checks the pure logical fields" false,
   test .repacked "ordinary packing cannot restore a nominal permission type" false,
   test .abandoned "a packed nominal permission retains its linear obligation" false,
   test .invalidLayout "an unused permission layout cannot claim an ill-typed key" false,
   test .missingCharter "an unused permission layout requires the checked Charter interface" false]

def generatedPackedPermissionChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let which := #[PackedPermissionCase.checked,.wrongKey,.wrongType,.wrongValue,.repacked][sample % 5]!
    match packedPermissionProgram which sample with
    | .error _ => false
    | .ok program =>
      let accept := which == .checked
      (checkProgram program (some env)).isOk == accept &&
        (!accept || runMain program == .returned (toString sample))

private inductive SharedPermissionPortCase where
  | checked | wrongType | wrongMode | wrongValue | exclusiveField | unpackCallee | moveCallee
  | checkedIndex | wrongIndex | exclusiveCallee
  | dependentInput | mismatchedInput | missingInput
  | certifiedRuntime | badRuntimeCertificate
  deriving BEq, Inhabited

private def sharedPermissionPortProgram (which : SharedPermissionPortCase)
    (number := 42) (runtime := false) : Except String Program := do
  let base ← erasedRecordState false
  let [entry] := base.fns | throw "expected a record caller"
  let some (.seq (.deedStep (.create carrier value validity asset deed)) _) := entry.body
    | throw "expected a deed creation"
  let (_,_,assetType) ← LogicalWitness.deedDomains base {} [] carrier
  let nat : LT := .constant "Nat" []
  let eq (n : LT) : LT := [nat,n,n].foldl ProofKernel.Term.app (.constant "Eq" [1])
  let refl (n : LT) : LT := [nat,n].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
  let takesProof := which == .dependentInput || which == .mismatchedInput || which == .missingInput
  let certified := which == .certifiedRuntime || which == .badRuntimeCertificate
  let indexed := which == .checkedIndex || which == .wrongIndex || certified
  let keys := if indexed then ["index"] else []
  let schema : DeedType := {carrier,asset := .bound 2,stake := value}
  let layout : PermissionRecordLayout := {
    indices := if indexed then [assetType] else []
    values := (if indexed then [] else [("key",assetType)]) ++ [("count",nat),("checked",eq (.bound 0))]
    fields := [("held",schema)]}
  let declaration : GenericPermissionDecl := {name := "Right",indices := keys,layout := some layout}
  let applied := Ty.apply declaration.name [] (keys.map Term.var)
  let record (s : DeedRecordStep) := Stmt.deedStep (.record s)
  let runtimeValue := if which == .badRuntimeCertificate then Operand.nat (number + 1)
    else .copy (.loc "number")
  let readResult := if runtime then DeedStep.runtimeReturn runtimeValue [.bound 1] []
    else DeedStep.return_ [.bound 1] []
  let guarantee := [nat,.bound 0,.bound 1].foldl ProofKernel.Term.app (.constant "Eq" [1])
  let read : FnDecl := {
    name := "read permission",ret := if runtime then u32 else .unit,permissionStep := !runtime,lparams := keys,
    params := if runtime then [{name := "number",mode := .val,ty := u32}] else [],
    typedPostcondition := if certified then some {
      condition := .lam nat (.lam nat guarantee), proof := .lam nat (refl (.bound 0))} else none,
    deedContract := some {
      domains := if indexed then [assetType] else []
      indexInputs := keys, needs := [], sharedRecords := [("view",applied)]
      postRecordDomains := if takesProof then [eq (.bound 1)] else []
      results := [eq (.bound (if takesProof then 2 else 1))], gives := []},
    body := some <| blk <| (if which == .unpackCallee then [record (.unpack "view")]
      else if which == .moveCallee then [record (.move "view" "stolen")] else []) ++ [
      record (.borrowAs "view" applied "held" "loan" (if which == .exclusiveCallee then .mut else .shr)),
      .deedStep (.validate "loan" "valid"),record (.release "loan"),
      .deedStep readResult]}
  let expected : FnDecl := {
    name := "expect forty-two",ret := .unit,permissionStep := true,
    deedContract := some {
      domains := [eq (.nat (toString number))], needs := []
      results := [.constant "True" []], gives := []},
    body := some (.deedStep (.return_ [.constant "True.intro" []] []))}
  let actual := Ty.apply (if which == .wrongType then "OtherRight" else declaration.name) []
    (if indexed then [.var asset] else [])
  let count : LT := .nat (toString (if which == .wrongValue then number - 1 else number))
  let borrow := if which == .wrongMode then LArg.mut "right" else LArg.shr "right"
  let steps := [Stmt.deedStep (.create carrier value validity asset deed)] ++
    (if which == .wrongIndex then [.deedStep (.create carrier value validity "other" "other deed")] else [])
  let packedValues := (if indexed then [] else [.bound 0]) ++ [count,refl count]
  let steps := steps ++ [record (.declare "right" [("held",{schema with
      asset := .bound (if which == .wrongIndex then 1 else 0)})]),
    record (.put "right" "held" deed),record (.packAs "right" actual packedValues [])]
  let steps := steps ++ (if which == .exclusiveField then
    [record (.borrowMut "right" "held" "exclusive")] else [])
  let proof := if takesProof && which != .missingInput then
    [refl (.nat (toString (if which == .mismatchedInput then number + 1 else number)))] else []
  let answer := Place.loc "answer"
  let target := CallTarget.function read.name [] [.var (if which == .wrongIndex then "other" else asset)]
  let arguments := [Arg.val (.nat number)]
  let ask := match runtime,indexed with
    | true,true => DeedStep.runtimeCallInstance answer target arguments proof [borrow] ["from the record"]
    | true,false => DeedStep.runtimeCall answer read.name arguments proof [borrow] ["from the record"]
    | false,true => DeedStep.callInstance target proof [borrow] ["from the record"]
    | false,false => DeedStep.call read.name proof [borrow] ["from the record"]
  let steps := steps ++ (if runtime then [Stmt.var "answer" u32] else []) ++ [Stmt.deedStep ask,
    .deedStep (.call expected.name [.bound 0] [] ["proved"])]
  let steps := steps ++ (if which == .exclusiveField then [record (.release "exclusive")] else [])
  let body := blk (steps ++ [record (.unpack "right"),record (.take "right" "held" "recovered"),
    .ret (if runtime then .copy answer else .nat number) []])
  return {base with
    genericFns := if indexed then [{definition := read}] else []
    genericPermissions := [declaration,{declaration with name := "OtherRight"}]
    fns := [{entry with body := some body},expected] ++ (if indexed then [] else [read])}

private def sharedPermissionPortCases : List Test :=
  let test which name accept : Test := {
    name,rule := "fn.contract",accept,
    prog := match sharedPermissionPortProgram which with
      | .ok program => program
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none}
  [test .checked "a shared permission port carries one record and its dependent proof" true,
   test .wrongType "a shared permission port rejects a different nominal record" false,
   test .wrongMode "a shared permission port rejects an exclusive argument" false,
   test .wrongValue "a shared permission port preserves the actual logical fields" false,
   test .exclusiveField "a whole permission borrow conflicts with an exclusive field loan" false,
   test .unpackCallee "a shared permission input cannot be unpacked" false,
   test .moveCallee "a shared permission input cannot be moved" false,
   test .checkedIndex "a grouped permission input keeps its checked logical index" true,
   test .wrongIndex "a grouped permission input rejects a different live index" false,
   test .exclusiveCallee "a shared permission input cannot lend an exclusive field" false,
   test .dependentInput "a proof argument can depend on the logical fields of a shared input" true,
   test .mismatchedInput "a proof for a different logical field value fails the shared input contract" false,
   test .missingInput "a caller cannot omit a proof that depends on a shared permission" false]

private def runtimeSharedPermissionPortCases : List Test :=
  let test which name accept : Test := {
    name,rule := "fn.contract",accept,
    prog := match sharedPermissionPortProgram which 42 true with
      | .ok program => program
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none}
  [test .checked "a runtime permission contract borrows a shared record without consuming it" true,
   test .checkedIndex "a runtime permission contract preserves the declared logical key" true,
   test .wrongIndex "a runtime permission contract rejects a different live key" false,
   test .exclusiveField "a runtime permission contract rejects an exclusive field loan" false,
   test .dependentInput "a runtime permission contract checks a proof using a shared record field" true,
   test .mismatchedInput "a runtime permission contract rejects a proof for a different field value" false,
   test .certifiedRuntime "a typed runtime guarantee can hold alongside an indexed shared requirement" true,
   test .badRuntimeCertificate "a shared permission requirement cannot certify a changed runtime return" false]

private inductive OwnedPermissionPortCase where
  | checked | wrongMode | fieldLoan | useAfterTransfer | wrongKey | abandoned
  deriving BEq, Inhabited

private def ownedPermissionPortProgram (which : OwnedPermissionPortCase)
    (number := 42) : Except String Program := do
  let base ← sharedPermissionPortProgram (if which == .wrongKey then .wrongIndex else .checkedIndex) number
  let [entry,_] := base.fns | throw "expected the record caller"
  let [take] := base.genericFns | throw "expected the record callee"
  let some contract := take.definition.deedContract | throw "expected a record contract"
  let [permission] := base.genericPermissions.filter (·.name == "Right")
    | throw "expected the nominal permission layout"
  let some layout := permission.layout | throw "expected a checked layout"
  let [(_,held)] := layout.fields | throw "expected a deed field"
  let record (s : DeedRecordStep) := Stmt.deedStep (.record s)
  let abandoned := which == .abandoned
  let body := if abandoned then .deedStep (.return_ [] []) else blk [
    record (.unpack "view"),record (.take "view" "held" "owned field"),
    .deedStep (.return_ [] ["owned field"])]
  let take := {take with definition := {take.definition with
    deedContract := some {contract with
      sharedRecords := [], ownedRecords := contract.sharedRecords,
      results := [], gives := if abandoned then [] else [held]},
    body := some body}}
  let rec rewrite : Stmt → Stmt
    | .seq a b => .seq (rewrite a) (rewrite b)
    | .deedStep (.callInstance target args _ _) =>
      let argument := if which == .wrongMode then LArg.shr "right" else LArg.own "right"
      let call := Stmt.deedStep (.callInstance target args [argument]
        (if abandoned then [] else ["recovered"]))
      let before := if which == .fieldLoan then [record (.borrow "right" "held" "still borrowed")] else []
      let after := if which == .useAfterTransfer then [record (.unpack "right"),
        record (.take "right" "held" "duplicate deed")]
        else if abandoned then [] else [.deedStep (.validate "recovered" "recovered proof")]
      blk (before ++ [call] ++ after)
    | .deedStep (.call ..) | .deedStep (.record (.unpack ..)) | .deedStep (.record (.take ..)) => .skip
    | stmt => stmt
  return {base with
    fns := [{entry with body := entry.body.map rewrite}]
    genericFns := [take]
    genericPermissions := base.genericPermissions.map fun p => {p with discard := false}}

private def ownedPermissionPortCases : List Test :=
  let test which name accept : Test := {
    name,rule := "fn.contract",accept,
    prog := match ownedPermissionPortProgram which with
      | .ok program => program
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none}
  [test .checked "an owned record requirement transfers custody and the callee recovers its deed" true,
   test .wrongMode "a shared record argument cannot satisfy an owned requirement" false,
   test .fieldLoan "an active field loan bars transfer of the whole permission record" false,
   test .useAfterTransfer "a caller cannot unpack a permission record once custody has transferred" false,
   test .wrongKey "an owned record requirement keeps the exact live key" false,
   test .abandoned "an owned requirement cannot silently discard a linear permission record" false]

def generatedOwnedRecordChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let which := #[OwnedPermissionPortCase.checked,.wrongMode,.fieldLoan,.useAfterTransfer,
      .wrongKey,.abandoned][sample % 6]!
    match ownedPermissionPortProgram which sample with
    | .error _ => false
    | .ok program =>
      let accept := which == .checked
      (checkProgram program (some env)).isOk == accept &&
        (!accept || runMain program == .returned (toString sample))

private inductive MutablePermissionPortCase where
  | checked | wrongMode | activeLoan | takesOwned | overlap | reborrow | sharedReborrow
  deriving BEq, Inhabited

private def mutablePermissionPortProgram (which : MutablePermissionPortCase)
    (number := 42) : Except String Program := do
  let base ← sharedPermissionPortProgram .checkedIndex number
  let [entry,_] := base.fns | throw "expected the record caller"
  let [inspect] := base.genericFns | throw "expected the record callee"
  let some contract := inspect.definition.deedContract | throw "expected a record contract"
  let [(_,ty)] := contract.sharedRecords | throw "expected one shared permission"
  let record (s : DeedRecordStep) := Stmt.deedStep (.record s)
  let finish := Stmt.deedStep (.return_ [] [])
  let body := if which == .takesOwned then blk [record (.unpack "view"),
    record (.take "view" "held" "stolen"),finish] else blk [
    record (.borrowAs "view" ty "held" "exclusive field" .mut),
    .deedStep (.validate "exclusive field" "valid"),
    record (.release "exclusive field"),finish]
  let inspect := {inspect with definition := {inspect.definition with
    deedContract := some {contract with
      sharedRecords := if which == .overlap then [("also",ty)] else [],
      mutableRecords := contract.sharedRecords, results := []},
    body := some body}}
  let forward := which == .reborrow || which == .sharedReborrow
  let relay := {inspect with definition := {inspect.definition with
    name := "forward permission",
    deedContract := some {contract with
      sharedRecords := if which == .sharedReborrow then contract.sharedRecords else [],
      mutableRecords := if which == .reborrow then contract.sharedRecords else [], results := []},
    body := some (blk [
      .deedStep (.callInstance (.function inspect.definition.name [] [.var "index"]) []
        [.mut "view"] []), finish])}}
  let rec rewrite : Stmt → Stmt
    | .seq a b => .seq (rewrite a) (rewrite b)
    | .deedStep (.callInstance (.function name types keys) args _ _) =>
      let name := if forward then relay.definition.name else name
      let arguments := if which == .overlap then [LArg.shr "right",.mut "right"]
        else if which == .wrongMode || which == .sharedReborrow then [LArg.shr "right"]
        else [LArg.mut "right"]
      let call := Stmt.deedStep (.callInstance (.function name types keys) args arguments [])
      if which == .activeLoan then blk [record (.borrow "right" "held" "active"),call,
        record (.release "active")] else call
    | .deedStep (.call ..) => .skip
    | stmt => stmt
  return {base with
    fns := [{entry with body := entry.body.map rewrite}]
    genericFns := if forward then [inspect,relay] else [inspect]}

private def mutablePermissionPortCases : List Test :=
  let test which name accept : Test := {
    name,rule := "fn.contract",accept,
    prog := match mutablePermissionPortProgram which with
      | .ok program => program
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none}
  [test .checked "an exclusive record requirement lends fields and preserves caller custody" true,
   test .wrongMode "a shared argument cannot satisfy an exclusive record requirement" false,
   test .activeLoan "an exclusive whole record borrow conflicts with an active shared field loan" false,
   test .takesOwned "an exclusive whole record borrower cannot open the record by value" false,
   test .overlap "the same record cannot be borrowed both exclusively and by shared loan in a call" false,
   test .reborrow "an exclusively borrowed permission record can be reborrowed exclusively" true,
   test .sharedReborrow "a shared permission record cannot be reborrowed exclusively" false]

def generatedMutableRecordChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let which := #[MutablePermissionPortCase.checked,.wrongMode,.activeLoan,.takesOwned,
      .overlap,.reborrow,.sharedReborrow][sample % 7]!
    match mutablePermissionPortProgram which sample with
    | .error _ => false
    | .ok program =>
      let accept := which == .checked || which == .reborrow
      (checkProgram program (some env)).isOk == accept &&
        (!accept || runMain program == .returned (toString sample))

private inductive RecordOutputCase where
  | checked | borrowed | stale | repeated | wrongType
  deriving BEq, Inhabited

private def recordOutputProgram (which : RecordOutputCase)
    (number := 42) : Except String Program := do
  let base ← sharedPermissionPortProgram .checkedIndex number
  let [entry,_] := base.fns | throw "expected the record caller"
  let [carry] := base.genericFns | throw "expected the record callee"
  let some contract := carry.definition.deedContract | throw "expected a record contract"
  let [(_,ty)] := contract.sharedRecords | throw "expected one permission port"
  let borrowed := which == .borrowed
  let repeated := which == .repeated
  let falseType := Ty.apply "OtherRight" [] [.var "index"]
  let record (s : DeedRecordStep) := Stmt.deedStep (.record s)
  let result := if which == .wrongType then falseType else ty
  let carry := {carry with definition := {carry.definition with
    deedContract := some {contract with
      sharedRecords := if borrowed then contract.sharedRecords else [],
      ownedRecords := if borrowed then [] else contract.sharedRecords,
      results := [], recordGives := if repeated then [result,result] else [result]},
    body := some (.deedStep (.return_ [] (if repeated then ["view","view"] else ["view"]))) }}
  let recovered := if which == .stale then "right" else "restored"
  let rec rewrite : Stmt → Stmt
    | .seq a b => .seq (rewrite a) (rewrite b)
    | .deedStep (.callInstance target args _ _) =>
      let argument := if borrowed then LArg.shr "right" else LArg.own "right"
      let names := if repeated then ["restored","extra"] else ["restored"]
      .deedStep (.callInstance target args [argument] names)
    | .deedStep (.call ..) => .skip
    | .deedStep (.record (.unpack "right")) =>
      let original := if borrowed then [record (.unpack "right"),
        record (.take "right" "held" "original stake")] else []
      let extra := if repeated then [record (.unpack "extra"),
        record (.take "extra" "held" "extra stake")] else []
      blk (original ++ extra ++ [record (.unpack recovered)])
    | .deedStep (.record (.take "right" field destination)) => record (.take recovered field destination)
    | stmt => stmt
  return {base with
    fns := [{entry with body := entry.body.map rewrite}]
    genericFns := [carry]
    genericPermissions := base.genericPermissions.map fun p => {p with discard := false}}

private def recordOutputCases : List Test :=
  let test which name accept : Test := {
    name,rule := "fn.contract",accept,
    prog := match recordOutputProgram which with
      | .ok program => program
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none}
  [test .checked "a whole permission record can return to its caller under its original key" true,
   test .borrowed "a shared permission record cannot be returned as owned" false,
   test .stale "a caller cannot use the input binding after receiving the returned permission record" false,
   test .repeated "a return cannot repeat the same owned permission record" false,
   test .wrongType "a whole permission result retains its nominal identity" false]

def generatedRecordOutputChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let which := #[RecordOutputCase.checked,.borrowed,.stale,.repeated,.wrongType][sample % 5]!
    match recordOutputProgram which sample with
    | .error _ => false
    | .ok program =>
      let accept := which == .checked
      (checkProgram program (some env)).isOk == accept &&
        (!accept || runMain program == .returned (toString sample))

private inductive RecordResultIndexCase where
  | checked | differentReturn | differentRead | absentIndex | badPosition
  deriving BEq, Inhabited

private def resultIndexedRecordProgram (which : RecordResultIndexCase)
    (number := 42) : Except String Program := do
  let base ← packedPermissionProgram .checked number
  let [entry] := base.fns | throw "expected the record example entry"
  let some (.seq (.deedStep (.create carrier value validity _ _)) _) := entry.body
    | throw "expected a deed creation"
  let [permission] := base.genericPermissions.filter (·.name == "Right")
    | throw "expected a nominal permission"
  let some layout := permission.layout | throw "expected a checked permission layout"
  let [assetType] := layout.indices | throw "expected one opaque asset type"
  let permissionAt := fun key => Ty.apply permission.name [] [.var key]
  let record := fun r => Stmt.deedStep (.record r)
  let create := fun key deed => Stmt.deedStep (.create carrier value validity key deed)
  let body := blk <| [
    create "made key" "made deed",
    record (.declare "ready" [("held",{carrier,asset := .bound 0,stake := value})]),
    record (.put "ready" "held" "made deed"),
    record (.packAs "ready" (permissionAt "made key") [.nat (toString number)] [])] ++
    (if which == .differentReturn then [create "other key" "other stake"] else []) ++
    [.deedStep (.return_ [.bound 0] ["ready"])]
  let make : FnDecl := {
    name := "make indexed record", ret := .unit, permissionStep := true
    deedContract := some {
      domains := [], needs := [], results := [assetType], gives := []
      recordGives := [permissionAt "result key"]
      recordResultIndices := if which == .absentIndex then [] else
        [("result key", if which == .badPosition then 1 else 0)]}
    body := some body}
  let caller := blk <|
    [.deedStep (.call make.name [] [] ["received key","received record"])] ++
    (if which == .differentRead then [create "unrelated key" "unrelated deed"] else []) ++ [
      record (.borrowAs "received record"
        (permissionAt (if which == .differentRead then "unrelated key" else "received key"))
        "held" "loan" .shr),
      .deedStep (.validate "loan" "valid"),
      record (.release "loan"),
      record (.unpack "received record"),
      record (.take "received record" "held" "recovered"),
      .ret (.nat number) []]
  return {base with
    fns := [{entry with body := some caller},make],
    genericPermissions := base.genericPermissions.map fun p => {p with discard := false}}

private def recordResultIndexCases : List Test :=
  let test which name accept : Test := {
    name,rule := "fn.contract",accept,
    prog := match resultIndexedRecordProgram which with
      | .ok program => program
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none}
  [test .checked "a new permission record is indexed by the actual logical result" true,
   test .differentReturn "a permission result cannot accompany a different returned key" false,
   test .differentRead "a caller cannot borrow a returned record under an unrelated key" false,
   test .absentIndex "a result port cannot refer to an undeclared logical result index" false,
   test .badPosition "a result index cannot select a nonexistent logical result" false]

def generatedRecordResultIndexChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let which := #[RecordResultIndexCase.checked,.differentReturn,.differentRead,.absentIndex,.badPosition][sample % 5]!
    match resultIndexedRecordProgram which sample with
    | .error _ => false
    | .ok program =>
      let accept := which == .checked
      (checkProgram program (some env)).isOk == accept &&
        (!accept || runMain program == .returned (toString sample))

private inductive RecordEdgeCase where
  | bothArms | oneArm | loopExit | backedge | staleAfterJoin
  deriving BEq, Inhabited

private def recordEdgeProgram (which : RecordEdgeCase) (number := 42) : Except String Program := do
  let base ← ownedPermissionPortProgram .checked number
  let [entry] := base.fns | throw "expected the record caller"
  let branch yes no := Stmt.caseE (.bool true) (.cons "true" [] yes (.cons "false" [] no .nil))
  let rec rewrite : Stmt → Stmt
    | .seq a b => .seq (rewrite a) (rewrite b)
    | stmt@(.deedStep (.callInstance ..)) =>
      if which == .loopExit then .loop "done" (blk [stmt,.brk "done"])
      else if which == .backedge then .loop "again" (blk [stmt,.cont "again"])
      else branch stmt (if which == .oneArm then .skip else stmt)
    | .deedStep (.validate "recovered" _) =>
      if which == .staleAfterJoin then blk [
        .deedStep (.record (.unpack "right")),
        .deedStep (.record (.take "right" "held" "duplicate"))] else .skip
    | stmt => stmt
  return {base with fns := [{entry with body := entry.body.map rewrite}]}

private def recordEdgeCases : List Test :=
  let test which name accept : Test := {
    name,rule := "fn.contract",accept,
    prog := match recordEdgeProgram which with
      | .ok program => program
      | .error message => panic! message,
    run := if accept then some (.returned "42") else none}
  [test .bothArms "matching branches may transfer the same inherited permission record" true,
   test .oneArm "branches cannot disagree about transferring an inherited permission record" false,
   test .loopExit "a loop exit carries the transfer of an inherited permission record" true,
   test .backedge "a loop backedge cannot consume an inherited permission record" false,
   test .staleAfterJoin "a record transferred in both arms is unavailable after their join" false]

def generatedRecordEdgeChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let which := #[RecordEdgeCase.bothArms,.oneArm,.loopExit,.backedge,.staleAfterJoin][sample % 5]!
    match recordEdgeProgram which sample with
    | .error _ => false
    | .ok program =>
      let accept := which == .bothArms || which == .loopExit
      (checkProgram program (some env)).isOk == accept &&
        (!accept || runMain program == .returned (toString sample))

def generatedSharedRecordInputChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let which := #[SharedPermissionPortCase.dependentInput,.mismatchedInput,.missingInput][sample % 3]!
    match sharedPermissionPortProgram which sample with
    | .error _ => false
    | .ok program =>
      let accept := which == .dependentInput
      (checkProgram program (some env)).isOk == accept &&
        (!accept || runMain program == .returned (toString sample))

private inductive GenericSharedPermissionPortCase where
  | checked | missingWitness | wrongCarrier | indexed | wrongKey
  deriving BEq

private def genericSharedPermissionPort (which : GenericSharedPermissionPortCase) : Except String Program := do
  let base ← erasedRecordBorrow false
  let [charter] := base.traits | throw "expected the Charter interface"
  let [entry] := base.fns | throw "expected a record caller"
  let [inspect] := base.genericFns | throw "expected a generic charter signature"
  let some contract := inspect.definition.deedContract | throw "expected a typed signature"
  let [keyType,valueType] := contract.domains | throw "expected an asset and stake"
  let [input] := contract.needs | throw "expected a typed deed input"
  let some (.seq (.deedStep (.create carrier value validity asset deed)) _) := entry.body
    | throw "expected a deed creation"
  let indexed := which == .indexed || which == .wrongKey
  let domain := if indexed then [keyType] else []
  let keys := if indexed then ["key"] else []
  let declaration : GenericPermissionDecl := {
    name := "GenericRight", parameters := inspect.parameters, bounds := inspect.bounds
    indices := keys
    layout := some {
      indices := domain
      values := (if indexed then [] else [("key",keyType)]) ++ [("part",valueType)]
      fields := [("held",input.ty)]}}
  let applied ty key := Ty.apply declaration.name [ty] (if indexed then [.var key] else [])
  let record (s : DeedRecordStep) := Stmt.deedStep (.record s)
  let generic := applied input.ty.carrier "key"
  let read := {inspect with
    bounds := if which == .missingWitness then [] else inspect.bounds
    definition := {inspect.definition with
      lparams := keys
      deedContract := some {
        domains := domain, indexInputs := keys, needs := [], sharedRecords := [("view",generic)], gives := []}
      body := some (blk [record (.borrowAs "view" generic "held" "loan" .shr),
        .deedStep (.validate "loan" "valid"),record (.release "loan"),.deedStep (.return_ [] [])])}}
  let chosen := if which == .wrongCarrier then Ty.bool else carrier
  let actual := if which == .wrongKey then "other key" else asset
  let extra := if which == .wrongKey then [.deedStep (.create carrier value validity actual "other deed")] else []
  let logical := (if indexed then [] else [.bound 0]) ++ [value]
  let body := blk ([
    .deedStep (.create carrier value validity asset deed),
    record (.declare "right" [("held",{carrier,asset := .bound 0,stake := value})]),
    record (.put "right" "held" deed),record (.packAs "right" (applied carrier asset) logical [])] ++ extra ++ [
    .deedStep (.callInstance (.function read.definition.name [chosen] (if indexed then [.var actual] else []))
      [] [.shr "right"] []),
    record (.unpack "right"),record (.take "right" "held" "recovered"),
    .ret (.nat 42) []])
  let extraImpls ← if which == .wrongCarrier then do
      let witness ← boolCharterWitness
      pure [{
        name := "boolean charter for grouped input"
        application := {name := charter.name, receiver := .bool}
        logicalWitness := some witness}]
    else pure []
  return {base with
    genericPermissions := [declaration], genericFns := [read], fns := [{entry with body := some body}]
    impls := base.impls ++ extraImpls}

private def genericSharedPermissionPortCases : List Test :=
  let check which name accept : Test := {
      name, rule := "core.check.generic-logic", accept,
      prog := match genericSharedPermissionPort which with
        | .ok program => program
        | .error message => panic! message,
      run := if accept then some (.returned "42") else none}
  [check .checked "a shared generic permission port retains its checked Charter witness" true,
   check .missingWitness "a shared generic permission port needs the declared Charter witness" false,
   check .wrongCarrier "a shared generic permission port rejects another lawful Charter carrier" false,
   check .indexed "a shared indexed generic permission port carries its carrier and key" true,
   check .wrongKey "a shared indexed generic permission port rejects another live key" false]

private def erasedLogicalBinding (forged : Bool) : Except String Program := do
  let base ← erasedRecordState false
  let [inspect] := base.genericFns | throw "expected the record reader"
  let some body := inspect.definition.body | throw "expected the record reader body"
  let scope ← LogicalWitness.scope base inspect.parameters inspect.bounds
  let predicate := scope.domains.foldr ProofKernel.Term.lam (.constant "True" [])
  let claimed := ProofKernel.Term.constant "Nat" []
  let value : LT := if forged then .constant "Bool.true" [] else .bound 1
  let checked := ProofKernel.Term.letE claimed value (.constant "True.intro" [])
  let step := Stmt.deedStep (.exportProof "checked local" checked ⟨predicate,[]⟩)
  return {base with genericFns := [{inspect with definition := {inspect.definition with
    body := some (.seq step body)}}]}

def erasedLogicalBindingCases : List Test :=
  [(false, "an erased charter body checks an unused local logical binding"),
    (true, "an unused logical binding in an erased helper cannot forge its type")].map fun (forged, name) => {
      name, rule := "logic.fn.step.calls", accept := !forged,
      prog := match erasedLogicalBinding forged with
        | .ok prog => prog
        | .error message => panic! message,
      run := if forged then none else some (.returned "42") }

private def associatedPermissionStepCall (other : Bool) : Except String Program := do
  let base ← erasedRecordState false
  let [entry] := base.fns | throw "expected the caller"
  let [inspect] := base.genericFns | throw "expected a checked charter declaration"
  let some contract := inspect.definition.deedContract | throw "expected typed charter ports"
  let first := {inspect with definition := {inspect.definition with name := "Reader::inspect"}}
  let domain := ProofKernel.Term.app
    (.app (.app (.constant "Eq" [1]) (.constant "Nat" [])) (.bound 0)) (.nat "41")
  let alternative := {contract with domains := contract.domains.dropLast ++ [domain]}
  let second := {inspect with definition := {inspect.definition with
    name := "OtherReader::inspect", deedContract := some alternative}}
  let target := if other then second.definition.name else first.definition.name
  let rec route : Stmt → Stmt
    | .seq left right => .seq (route left) (route right)
    | .deedStep (.callInstance (.function _ types indices) args deeds results) =>
        .deedStep (.callInstance (.function target types indices) args deeds results)
    | statement => statement
  return {base with genericFns := [first, second], fns := [{entry with body := entry.body.map route}]}

def associatedPermissionStepCallCases : List Test :=
  [(false, "a permission step call uses the selected associated declaration"),
    (true, "an unrelated associated charter declaration cannot supply the same contract")].map fun (other, name) => {
      name, rule := "logic.fn.step.calls", accept := !other,
      prog := match associatedPermissionStepCall other with
        | .ok prog => prog
        | .error message => panic! message,
      run := if other then none else some (.returned "42") }

private inductive LogicalCharterCase
  | checked | wrongArm | wrongCondition | fallThrough | hiddenRuntime
  deriving BEq

private def logicalCharter (test : LogicalCharterCase) : Except String Program := do
  let base ← erasedRecordBorrow false
  let [entry] := base.fns | throw "expected the caller"
  let [inspect] := base.genericFns | throw "expected the checked reader"
  let some signature := inspect.definition.deedContract | throw "expected a typed signature"
  let boolTy := ProofKernel.Term.constant "Bool" []
  let equal := [boolTy,.bound 1,.bound 0].foldl ProofKernel.Term.app (.constant "Eq" [1])
  let needs := signature.needs.map fun parameter =>
    {parameter with ty := {parameter.ty with
      asset := ProofLoop.shift 1 parameter.ty.asset
      stake := ProofLoop.shift 1 parameter.ty.stake}}
  let contract := {signature with
    domains := signature.domains ++ [boolTy]
    needs := needs
    results := [boolTy, equal]}
  let arm (tag : String) := blk [
    .deedStep (.validate "owned" "valid"),
    .deedStep (.return_ [.constant tag [],.bound 1] [])]
  let condition : LT := if test == .wrongCondition then .nat "0" else .bound 0
  let yes := arm "Bool.true"
  let no := match test with
    | .fallThrough => .skip
    | .hiddenRuntime => .seq (.var "runtime" u32) (arm "Bool.false")
    | .wrongArm => arm "Bool.true"
    | _ => arm "Bool.false"
  let inspect := {inspect with definition := {inspect.definition with
    deedContract := some contract, body := some (.logicalIf condition yes no)}}
  let rec finish : Stmt → Stmt
    | .seq a b => .seq (finish a) (finish b)
    | .deedStep (.callInstance target values deeds _) =>
        .deedStep (.callInstance target (values ++ [.constant "Bool.false" []]) deeds ["choice","fact"])
    | s => s
  return {base with genericFns := [inspect], fns := [{entry with body := entry.body.map finish}]}

def logicalCharterCases : List Test :=
  [(LogicalCharterCase.checked, "an erased charter conditional checks both guarded deed actions", true),
    (.wrongArm, "an erased charter conditional cannot reuse a sibling guard", false),
    (.wrongCondition, "an erased charter condition must be Boolean", false),
    (.fallThrough, "a terminal erased charter conditional cannot fall through", false),
    (.hiddenRuntime, "a logical charter branch cannot hide a runtime operation", false)].map fun (test,name,accept) => {
      name, rule := "logic.fn.step.calls", accept,
      prog := match logicalCharter test with
        | .ok prog => prog
        | .error message => panic! message,
      run := if accept then some (.returned "42") else none }

def generatedSharedRecordChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let sample := ((seed + 1) * 1103515245 + 12345) % 2^31
    let test := ([.branch, .loop, .active, .escapeArm, .escapeLoop, .consumeLoan, .named, .heldMove,
      .earlyRelease, .matchedRelease, .asymmetricRelease, .jumpRelease] : List RecordBorrowCase)[sample % 12]!
    let accept := ([.branch, .loop, .named, .earlyRelease, .matchedRelease, .jumpRelease]
      : List RecordBorrowCase).contains test
    match sharedRecordProgram test sample (sample / 12 % 2 == 0) with
    | .error _ => false
    | .ok program => (checkProgram program (some env)).isOk == accept &&
        (!accept || runMain program == .returned (toString sample))

inductive GenericDeedCallCase where
  | create | forward | missingCharter | incorrectProof | wrongArity | untypedCall | cycle
  deriving BEq, Inhabited

def genericDeedCallProgram (which : GenericDeedCallCase) : Program := Id.run do
  let base := deedPairProgram .pair
  let carrier := Ty.param "R"
  let parameters : List TypeParameter := [{name := "R"}]
  let bounds : List TraitApplication := [{name := charterDecl.name, receiver := carrier}]
  let scope : Generics.Scope := {parameters, bounds}
  let model := ProofKernel.Term.bound 1
  let .ok (_,valid) := LogicalWitness.createRequirement base scope [model] carrier (.bound 0)
    | panic! "missing Charter validity in the generic call fixture"
  let .ok (_,_,asset) := LogicalWitness.deedDomains base scope [model,valid] carrier
    | panic! "missing Resource location in the generic call fixture"
  let contract : DeedContract := {
    domains := [model,valid]
    needs := []
    results := [asset]
    gives := [{carrier, asset := .bound 0, stake := .bound 2}] }
  let returnDeed := Stmt.deedStep (.return_ [.bound 0] ["deed"])
  let factory : GenericFnDecl := {parameters, bounds, definition := {
    name := "make generic deed"
    permissionStep := true
    deedContract := some contract
    body := some (blk [.deedStep (.create carrier (.bound 1) (.term (.bound 0)) "asset" "deed"), returnDeed]) }}
  let useRelay := which == .forward || which == .cycle
  let relay : GenericFnDecl := {factory with definition := {factory.definition with
    name := "relay generic deed"
    body := some (blk [.deedStep (.callInstance
      (.function (if which == .cycle then "relay generic deed" else factory.definition.name) [carrier] [])
      [.bound 1,.bound 0] [] ["asset","deed"]), returnDeed]) }}
  let name := if useRelay then relay.definition.name else factory.definition.name
  let target := CallTarget.function name
    (if which == .wrongArity then [] else if which == .missingCharter then [.unit] else [.bool]) []
  let proof := if which == .incorrectProof then .constant "True.intro" [] else boolRefl deedTrue
  let call := if which == .untypedCall then Stmt.stepInstance target [] []
    else .deedStep (.callInstance target [deedTrue,proof] [] ["asset","deed"])
  let validate := if which == .untypedCall then [] else [Stmt.deedStep (.validate "deed" "valid")]
  let main : FnDecl := {
    name := "main"
    ret := u32
    body := some (blk ([call] ++ validate ++ [.ret (.nat 42) []])) }
  return {base with fns := [main], genericFns := [factory] ++ if useRelay then [relay] else []}

private def genericDeedRecordFactory (wrongAsset : Bool) : Except String Program := do
  let base := genericDeedCallProgram .create
  let [factory] := base.genericFns | throw "expected a generic factory"
  let carrier : Ty := .param "R"
  let field (step : DeedRecordStep) := Stmt.deedStep (.record step)
  let ty : DeedType := {carrier, asset := .bound 1, stake := .bound 3}
  let body := blk [
    .deedStep (.create carrier (.bound 1) (.term (.bound 0)) "asset" "deed"),
    .deedStep (.create carrier (.bound 2) (.term (.bound 1)) "other asset" "other deed"),
    field (.declareLinear "result record" [("permission", ty)]),
    field (.put "result record" "permission" (if wrongAsset then "other deed" else "deed")),
    field (.pack "result record" []),
    field (.unpack "result record"),
    field (.take "result record" "permission" "returned"),
    .deedStep (.return_ [.bound 1] ["returned"])]
  return {base with genericFns := [{factory with definition := {factory.definition with body := some body}}]}

def genericDeedRecordFactoryCases : List Test :=
  [(false, "an erased generic factory constructs a record at the issued asset"),
    (true, "an erased generic factory cannot pack a deed from another asset")].map fun (wrong, name) => {
      name, rule := "perm.define", accept := !wrong,
      prog := match genericDeedRecordFactory wrong with
        | .ok prog => prog
        | .error message => panic! message,
      run := if wrong then none else some (.returned "42") }

private def genericDeedCallCases : List Test :=
  let test which name accept : Test := {
    name, rule := "core.check.step", prog := genericDeedCallProgram which, accept,
    run := if accept then some (.returned "42") else none }
  [test .create "generic permission step call instantiates a checked Charter witness" true,
    test .forward "generic permission step caller forwards its abstract checked Charter witness" true,
    test .missingCharter "generic deed call requires evidence of its Charter bound" false,
    test .incorrectProof "generic permission step call checks its proof against the selected Charter" false,
    test .wrongArity "generic deed call supplies all ordinary type arguments" false,
    test .untypedCall "untyped generic permission step call cannot bypass the typed deed signature" false,
    test .cycle "typed generic permission step calls participate in the erased permission step call graph" false]

private def memberExecutionMode (declared provided : Bool) : Program :=
  let member : FnDecl := {name := "finish", permissionStep := declared, ret := .unit}
  let application : TraitApplication := {name := "Finish", receiver := .unit}
  let implementation := {member with permissionStep := provided, body := some retU}
  let main := if !declared && !provided then
    mainReturning .unit (.instance (.member application "finish" [] []) [] [] [])
  else mainFn .unit [retU]
  {
    traits := [{name := "Finish", members := [{definition := member}]}],
    impls := [{name := "finish_unit", application, members := [{definition := implementation}]}],
    fns := [main] }

private def memberSignaturesAgree (declared provided : Bool) : Bool :=
  let p := memberExecutionMode declared provided
  match p.traits, p.impls with
  | [traitDecl], [implementation] =>
    match traitDecl.members, implementation.members with
    | [expected], [actual] => (Generics.exactSignature p {} expected actual).isOk
    | _, _ => false
  | _, _ => false

example : memberSignaturesAgree false true = false := by decide
example : memberSignaturesAgree true false = false := by decide

private def indexedRuntimeRequirementCases : List Test := Id.run do
  let nat : LT := .constant "Nat" []
  let equal key := proofApps "Eq" [1] [nat,key,.nat "42"]
  let reflexive := proofApps "Eq.refl" [1] [nat,.nat "42"]
  let parcel key := Ty.apply "Parcel" [] [.var key]
  let wrap : GenericStructDecl := {
    indices := ["key"]
    definition := {name := "Parcel",fields := [("backing",u32)],plain := true}}
  let issue : FnDecl := {
    name := "issue", permissionStep := true
    deedContract := some {domains := [], needs := [], results := [nat,equal (.bound 0)], gives := []}
    body := some (.deedStep (.return_ [.nat "42",reflexive] []))}
  let take : GenericFnDecl := {definition := {
    name := "take", lparams := ["key"], ret := u32
    params := [{name := "parcel",ty := parcel "key",mode := .val}]
    deedContract := some {
      domains := [nat,equal (.bound 0)]
      indexInputs := ["key"], needs := [], gives := []}
    body := some (.deedStep (.runtimeReturn (.copy (.field "parcel" "backing")) [] []))}}
  let test name accept target proof bypass : Test := Id.run do
    let call := CallTarget.function "take" [] [.var target]
    let args := [Arg.val (mv "parcel")]
    let call := if bypass then .assign (.loc "answer") (.instance call args [] [])
      else Stmt.deedStep (.runtimeCallInstance (.loc "answer") call args [proof] [] [])
    let main : FnDecl := {name := "main",ret := u32,body := some (blk [
      .deedStep (.call "issue" [] [] ["key","evidence"]),
      .deedStep (.call "issue" [] [] ["other","other_evidence"]),
      letv "parcel" (parcel "key") (.construct (parcel "key") [("backing",.nat 42)]),
      .var "answer" u32, call, .ret (mv "answer") []])}
    return {
      name,rule := "core.check.call",accept
      prog := {traits := [charterDecl],genericStructs := [wrap],genericFns := [take],fns := [issue,main]},
      run := if accept then some (.returned "42") else none}
  return [
    test "a runtime call takes evidence for its exact logical index" true "key" (.bound 2) false,
    test "a runtime call cannot take evidence for a different logical index" false "key" (.bound 0) false,
    test "a runtime call cannot pass backing from a different logical index" false "other" (.bound 0) false,
    test "an ordinary runtime call cannot omit an indexed proof requirement" false "key" (.bound 2) true]

def tests : List Test := scopeExitCases ++ indexedRuntimeRequirementCases ++ charterInterfaceCases ++ deedStepCases ++ runtimeDeedCases ++ runtimeExclusiveDeedCases ++ deedContractOutputCases ++ erasedDeedContractCases ++ primitivePermissionSnapshotCases ++ trustedDeedDeclarationCases ++ erasedProofRequirementCases ++ erasedContractProofResultCases ++ pureSharedViewCases ++ erasedDeedWrapperCases ++ indexedWrapperTests ++ separateIndexEvidenceTests ++ runtimeDeedInstanceCases ++ runtimeDeedCertificateCases ++ mixedDeedContractCases ++ deedPairCases ++ deedSnapshotCases ++ deedProofCases ++ runtimeDeedProofExportCases ++ runtimeDeedValueExportCases ++ runtimeDeedProofImportCases ++ deedCapturedProofCases ++ deedRequiredProofCases ++ deedLoopProofCases ++ deedPairProofCases ++ deedFlowCases ++ deedAssetCases ++ deedCallCases ++ typedDeedMemberCases ++ indexedCharterRelayCases ++ nominalPermissionCases ++ boundedPermissionCases ++ permissionStepCallChainCases ++ runtimeTypedMemberCases ++ exclusiveDeedCases ++ deedResultCases ++ runtimeDeedResultCases ++ deedTransferCases ++ deedRecordCases ++ exclusiveRecordFieldCases ++ recordCallCases ++ recordCarrierCases ++ sharedRecordCases ++ erasedRecordBorrowCases ++ erasedRecordRoundTripCases ++ erasedRecordStateCases ++ erasedRecordSnapshotCases ++ permissionLawCases ++ packedPermissionCases ++ sharedPermissionPortCases ++ runtimeSharedPermissionPortCases ++ ownedPermissionPortCases ++ mutablePermissionPortCases ++ recordOutputCases ++ recordResultIndexCases ++ recordEdgeCases ++ genericSharedPermissionPortCases ++ erasedLogicalBindingCases ++ associatedPermissionStepCallCases ++ logicalCharterCases ++ genericDeedRecordFactoryCases ++ genericDeedCallCases ++ ([32,64].flatMap fun width => [
  {name := s!"resolved usize {width} dispatch retains source identity",rule := "elab.generic.identity",accept := true,
    prog := targetIdentity width false true,run := some (.returned "42")},
  {name := s!"fixed integer {width} dispatch retains source identity",rule := "elab.generic.identity",accept := true,
    prog := targetIdentity width true true,run := some (.returned "7")},
  {name := s!"usize evidence does not prove a fixed integer {width} bound",rule := "elab.generic.identity",accept := false,
    prog := targetIdentity width true false},
  {name := s!"fixed integer literal cannot inhabit usize {width}",rule := "elab.generic.identity",accept := false,
    prog := {fns := [{name := "main",ret := .targetInt width false,body := some (.ret (.integer width false 1) [])}]}}
]) ++ [
  {name := "an unused ordinary signature rejects invalid resolved pointer width",rule := "elab.generic.identity",accept := false,
    prog := {fns := [{
      name := "identity",params := [{name := "x",mode := .val,ty := .targetInt 8 false}]
      ret := .targetInt 8 false,body := some (.ret (mv "x") [])}]}},
  {name := "an unused local rejects invalid resolved pointer width",rule := "elab.generic.identity",accept := false,
    prog := {fns := [{name := "main",body := some (.seq (.var "bad" (.targetInt 8 false)) retU)}]}},
  {name := "an unused field rejects invalid resolved pointer width",rule := "elab.generic.identity",accept := false,
    prog := {structs := [{name := "Bad",fields := [("x",.array (.targetInt 8 false) 2)]}],fns := [{name := "main",body := some retU}]}},
  {name := "an unused associated bound must name a declared trait",rule := "gen.assoc",
    accept := false,prog := {
      traits := [{name := "Family",associated := [{name := "Out",bounds := [
      {name := "Missing",receiver := .assoc "Family" (.param "Self") [] [] "Out" []}]}]}],
      fns := [{name := "main",body := some retU}]}},
  {name := "an unused associated bound cannot mention an unbound ordinary type",rule := "gen.assoc",
    accept := false,prog := {
      traits := [{name := "Read"},{name := "Family",associated := [{name := "Out",bounds := [
      {name := "Read",receiver := .param "Missing"}]}]}],
      fns := [{name := "main",body := some retU}]}},
  {name := "normalized declared bounds retain their dictionary evidence",rule := "gen.assoc",
    accept := true,prog := normalizedDeclaredBound,run := some (.returned "42")},
  {name := "normalized declared bounds cannot change an argument",rule := "gen.assoc",
    accept := false,prog := normalizedDeclaredBound false},
  {name := "associated output bounds dispatch from abstract to concrete evidence",rule := "gen.assoc",
    accept := true,prog := associatedDispatch,run := some (.returned "42")},
  {name := "associated output calls need a declared bound",rule := "gen.assoc",
    accept := false,prog := associatedDispatch false},
  {name := "associated output bounds must have a concrete implementation",rule := "gen.assoc",
    accept := false,prog := associatedDispatch true false},
  {name := "an unused associated definition must satisfy Copy",rule := "gen.assoc.copy",
    accept := false,prog := {
      structs := [{name := "Linear",fields := [],plain := false}]
      traits := [{name := "Family",associated := [{name := "Out",copy := true}]}]
      impls := [{
        name := "family-u32"
        application := {name := "Family",receiver := u32}
        associated := [{name := "Out",value := .named "Linear"}]}]
      fns := [{name := "main",body := some retU}]}},
  {name := "an ordinary implementation cannot blanket all types",rule := "gen.impl.no-blanket",
    accept := false,prog := {
      traits := [{name := "Marker"}]
      impls := [{
        name := "all",parameters := [{name := "T"}]
        application := {name := "Marker",receiver := .param "T"}}]
      fns := [{name := "main",body := some retU}]}},
  {name := "a checked default supplies its promised generic result",rule := "core.check.trait",
    accept := true,prog := defaultContract,run := some (.returned "42")},
  {name := "generic enum branches retain their payload and fallback",rule := "core.check.case",
    accept := true,prog := enumChoice,run := some (.returned "42")},
  {name := "generic borrowed enum inspection handles distinct payload layouts",rule := "core.check.case",
    accept := true,prog := borrowedTag,run := some (.returned "42")},
  {name := "a generic shared accessor returns its selected payload",rule := "core.check.accessor-def",
    accept := true,prog := genericPayloadSelector .shr,run := some (.returned "42")},
  {name := "a generic accessor cannot return a payload of its owned input",rule := "core.check.accessor-def",
    accept := false,prog := genericPayloadSelector .val},
  {name := "a concrete generic function address uses one callable entry",rule := "core.check.fn-address",
    accept := true,prog := genericAddress,run := some (.returned "42")},
  {name := "function and implementation member retain distinct declaration identities",rule := "core.check.instance",
    accept := true,prog := declarationNamespaces,run := some (.returned "43")},
  {name := "generic entry identity retains the Scope enter restriction",rule := "core.check.enter",
    accept := false,prog := scopeIdentity true false false},
  {name := "generic entry identity retains the Scope exit restriction",rule := "core.check.enter.pinned",
    accept := false,prog := scopeIdentity true false true},
  {name := "generic Scope entries cannot become unrestricted pointers",rule := "core.check.fn-address",
    accept := false,prog := scopeIdentity true true false},
  {name := "a generic function named scope enter remains ordinary",rule := "mod.std.trusted",
    accept := true,prog := scopeIdentity false false false},
  {name := "concrete cached shapes do not grant abstract Copy evidence",rule := "types.param.copy",
    accept := false,prog := shapeEvidence false},
  {name := "associated Copy evidence permits the abstract aggregate copy",rule := "types.param.copy",
    accept := true,prog := shapeEvidence true},
  {name := "unchanged ordinary type recursion is allowed",rule := "gen.recursion",
    accept := true,prog := recursiveCall false},
  {name := "recursive calls cannot grow ordinary types",rule := "gen.recursion",
    accept := false,prog := recursiveCall true},
  {name := "generic function addresses count as instantiations",rule := "gen.recursion",
    accept := false,prog := recursiveCall true true},
  {name := "trait arguments cannot hide recursive type growth",rule := "gen.recursion",
    accept := false,prog := memberGrowth true},
  {name := "member arguments cannot hide recursive type growth",rule := "gen.recursion",
    accept := false,prog := memberGrowth false},
  {name := "declaration types cannot grow recursive instances",rule := "gen.recursion",
    accept := false,prog := recursiveLayout},
  {name := "freshening does not capture a caller logical name",rule := "core.check.instance",
    accept := false,prog := logicalBinder false},
  {name := "explicit evidence discharges an indexed member contract",rule := "core.check.instance",
    accept := true,prog := logicalBinder true},
  {name := "outer and member type binders do not capture each other",rule := "gen.trait.contract",
    accept := false,prog := binderCapture},
  {name := "distinct outer and member names may be independently renamed",rule := "gen.trait.contract",
    accept := true,prog := memberRenamed},
  {name := "a logical generic cannot be called as a runtime function",rule := "core.check.generic-logic",
    accept := false,prog := {identityProgram with genericFns := [{identity with logical := true}]}},
  {name := "generic identity preserves its checked contract",rule := "core.check.generic",accept := true,
    prog := identityProgram,run := some (.returned "37")},
  {name := "abstract Copy evidence permits copying",rule := "types.param.copy",accept := true,
    prog := abstractCopy true},
  {name := "unused generic body cannot assume Copy",rule := "types.param.copy",accept := false,
    prog := abstractCopy false},
  {name := "abstract Discard evidence permits explicit drop",rule := "core.check.generic",accept := true,
    prog := discardParam true},
  {name := "potentially linear parameter cannot be dropped",rule := "core.check.generic",accept := false,
    prog := discardParam false},
  {name := "generic struct fields substitute their ordinary parameter",rule := "core.check.instance",accept := true,
    prog := unwrapProgram,run := some (.returned "42")},
  {name := "an indexed struct crosses a call with its key intact",rule := "core.check.call",
    accept := true,prog := indexedRead true,run := some (.returned "42")},
  {name := "a matching layout cannot substitute for the wrong key",rule := "core.check.call",
    accept := false,prog := indexedRead false},
  {name := "an indexed enum retains its ordinary payload",rule := "core.check.instance",
    accept := true,prog := indexedEnum,run := some (.returned "42")},
  {name := "a runtime generic function keeps its index at a call",rule := "core.check.instance",
    accept := true,prog := indexedFunction true,run := some (.returned "42")},
  {name := "an explicit runtime generic index rejects a different argument",rule := "core.check.instance",
    accept := false,prog := indexedFunction false},
  {name := "a validated shared reference binding reads the held place",rule := "life.alive-explicit",
    accept := true,prog := sharedLifetime false,run := some (.returned "42")},
  {name := "a validated shared reference binding rejects another lifetime",rule := "life.alive-explicit",
    accept := false,prog := sharedLifetime true},
  {name := "a shared reference cannot outlast its unnamed scope key",rule := "ops.using.key",
    accept := false,prog := sharedLifetime false true},
  {name := "a shared reference read proves the model captured by lending",rule := "life.alive-explicit",
    accept := true,prog := sharedLifetime false false (some "x"),run := some (.returned "42")},
  {name := "a shared reference read cannot prove a different referent model",rule := "life.alive-explicit",
    accept := false,prog := sharedLifetime false false (some "y")},
  {name := "a shared reference read binding cannot promise an arbitrary result",rule := "life.alive-explicit",
    accept := false,prog := sharedLifetime false false none true},
  {name := "a generic lending scope checks and runs under its own key",rule := "life.lend",
    accept := true,prog := genericSharedLifetime false,run := some (.returned "42")},
  {name := "generic lending cannot borrow a sibling scope deed",rule := "life.alive-explicit",
    accept := false,prog := genericSharedLifetime true},
  { name := "an erased permission step may borrow a permission", rule := "core.check.step",
    accept := true, prog := permissionStepProgram false false, run := some (.returned "42") },
  { name := "a permission step cannot call an ordinary function", rule := "core.check.step",
    accept := false, prog := permissionStepProgram true true },
  { name := "a runtime effect cannot be hidden in a permission step", rule := "core.check.step",
    accept := false, prog := permissionStepProgram false true },
  { name := "an erased permission step cannot call itself", rule := "logic.fn.total",
    accept := false, prog := {
      permissionStepProgram false false with
      fns := (permissionStepProgram false false).fns.map fun f =>
        if f.name == "check" then { f with body := some (blk [.step f.name [.shr "p"] [], retU]) } else f } },
  { name := "an erased permission step returns a transferred permission", rule := "core.check.step",
    accept := true, prog := permissionTransfer .roundTrip, run := some (.returned "42") },
  { name := "a runtime function returns a permission transferred by an erased step", rule := "core.check.return",
    accept := true, prog := permissionTransfer .runtimeRoundTrip, run := some (.returned "42") },
  { name := "an erased permission step cannot return a borrowed permission", rule := "core.check.return",
    accept := false, prog := permissionTransfer .returnBorrowed },
  { name := "an erased permission step cannot reuse a consumed input", rule := "core.check.step",
    accept := false, prog := permissionTransfer .reuseConsumed },
  { name := "an erased permission step cannot return a different permission index", rule := "core.check.return",
    accept := false, prog := permissionTransfer .wrongIndex },
  { name := "an erased permission step cannot abandon a returned linear permission", rule := "core.check.return",
    accept := false, prog := permissionTransfer .leaveOwned },
  { name := "both terminal arms can return the same owned input", rule := "core.check.return",
    accept := true, prog := permissionBranch .terminalArms, run := some (.returned "42") },
  { name := "a terminal arm does not consume the permission on a surviving path", rule := "core.check.join",
    accept := true, prog := permissionBranch .survivingArm, run := some (.returned "42") },
  { name := "continuing arms cannot disagree on the live permission", rule := "core.check.join",
    accept := false, prog := permissionBranch .disagree },
  { name := "a loop can preserve ownership across its backedge and exit", rule := "core.check.loop",
    accept := true, prog := permissionLoop .preserve, run := some (.returned "42") },
  { name := "a loop backedge cannot replace a live permission binding", rule := "core.check.loop",
    accept := false, prog := permissionLoop .differentBackedge },
  { name := "loop exits cannot disagree on the live permission", rule := "core.check.loop",
    accept := false, prog := permissionLoop .differentExits },
  { name := "a terminal enum arm transfers an outer permission independently", rule := "core.check.join",
    accept := true, prog := permissionMatch false, run := some (.returned "42") },
  { name := "continuing enum arms cannot disagree on the live permission", rule := "core.check.join",
    accept := false, prog := permissionMatch true },
  { name := "an erased step can instantiate a generic charter declaration", rule := "core.check.step",
    accept := true, prog := permissionStepInstance .transfer, run := some (.returned "42") },
  { name := "an erased step instance checks the explicit deed index", rule := "core.check.step",
    accept := false, prog := permissionStepInstance .wrongIndex },
  { name := "an erased step instance cannot hide a runtime call", rule := "core.check.step",
    accept := false, prog := permissionStepInstance .runtimeTarget },
  { name := "an erased step instance cannot hide a cyclic call", rule := "logic.fn.total",
    accept := false, prog := permissionStepInstance .cycle },
  { name := "an owned permission crosses a call in an aggregate field", rule := "perm.fields",
    accept := true, prog := permissionFieldRoundTrip false, run := some (.returned "42") },
  { name := "a shared aggregate cannot be consumed to extract its permission", rule := "core.check.take",
    accept := false, prog := permissionFieldRoundTrip true },
  { name := "a scoped mutable reference writes through to its exclusive parent", rule := "life.lend.final",
    accept := true, prog := mutableLifetime .write, run := some (.returned "42") },
  { name := "mutable lending requires an exclusive parent hold", rule := "core.check.enter",
    accept := false, prog := mutableLifetime .sharedParent },
  { name := "a mutable lending anchor is private to cleanup", rule := "core.check.hold",
    accept := false, prog := mutableLifetime .aliasAnchor },
  { name := "mutable lending invalidates the old referent fact", rule := "life.lend.final",
    accept := false, prog := mutableLifetime .staleProof },
  { name := "an exclusive lifetime reference cannot be copied", rule := "life.types",
    accept := false, prog := mutableLifetime .copyReference },
  { name := "freezing consumes the exclusive reference and keeps its lifetime", rule := "life.rules",
    accept := true, prog := mutableLifetime .freeze, run := some (.returned "42") },
  { name := "freezing cannot change a lifetime key", rule := "life.one-lifetime",
    accept := false, prog := mutableLifetime .rekeyFreeze },
  { name := "ending the scope establishes death of its own key", rule := "life.rules",
    accept := true, prog := mutableLifetime .afterDeath, run := some (.returned "42") },
  { name := "a live scope cannot establish death of its key", rule := "life.rules",
    accept := false, prog := mutableLifetime .beforeDeath },
  { name := "ending one scope does not establish death of another key", rule := "life.rules",
    accept := false, prog := mutableLifetime .wrongDeathKey },
  { name := "the End binding cannot claim death of a different key", rule := "life.rules",
    accept := false, prog := mutableLifetime .falseEndContract },
  { name := "a shared accessor reads a field of a non-Copy referent", rule := "life.alive-explicit",
    accept := true, prog := sharedAccessor true, run := some (.returned "42") },
  { name := "an accessor keeps the lifetime capability borrowed", rule := "core.check.hold", accept := false,
    prog := sharedAccessor false },
  { name := "lending a generic slice range keeps the bound read at hold", rule := "life.lend",
    accept := true, prog := sharedRange, run := some (.returned "1") },
  {name := "packing an indexed permission field rejects a different key",rule := "core.check.pack",
    accept := false,prog := indexedPermission false},
  {name := "generic trait call dispatches through declared evidence",rule := "core.check.trait",accept := true,
    prog := dispatchProgram,run := some (.returned "65")},
  {name := "runtime member retains its execution mode",rule := "gen.trait.contract",accept := true,
    prog := memberExecutionMode false false,run := some (.returned "()")},
  {name := "runtime member cannot become an erased permission step",rule := "gen.trait.contract",accept := false,
    prog := memberExecutionMode false true},
  {name := "erased charter member cannot become a runtime call",rule := "gen.trait.contract",accept := false,
    prog := memberExecutionMode true false},
  {name := "erased charter members require a supported declaration path",rule := "core.check.impl",accept := false,
    prog := memberExecutionMode true true},
  {name := "unused implementation has the exact trait contract",rule := "gen.trait.contract",accept := false,
    prog := {dispatchProgram with impls := [{getImpl with members := [{definition := {
      name := "get",params := [{name := "value",mode := .shr,ty := u32}],ret := u32,
      givesP := [eq (tv "result") (tv "value")],body := some (.ret (cp "value") [])}}]}]}},
  {name := "an unused implementation body is checked",rule := "core.check.impl",accept := false,
    prog := {dispatchProgram with impls := [{getImpl with members := [{definition := {
      name := "get",params := [{name := "value",mode := .shr,ty := u32}],ret := u32,
      body := some (.ret .unit [])}}]}]}} ]

end Proverb.GenericLitmus
