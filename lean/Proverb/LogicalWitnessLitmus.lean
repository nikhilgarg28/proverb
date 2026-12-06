import Proverb.Litmus
import Proverb.LogicalWitness

namespace Proverb.LogicalWitnessLitmus
open Litmus
abbrev LTerm := ProofKernel.Term
private def c (n : String) : LTerm := .constant n []
private def app := ProofKernel.Term.app
private def interface : LTerm :=
  app (app (.constant "PSigma" [0,0]) (c "True")) (.lam (c "True") (c "True"))
private def witness : LTerm :=
  [c "True", .lam (c "True") (c "True"), c "True.intro", c "True.intro"].foldl app (.constant "PSigma.mk" [0,0])
private def main : FnDecl := {name := "main",ret := u32,body := some (.ret (.nat 42) [])}
private def snapshotProgram (receiver : Ty) (width : Nat) (signed : Bool) (unbounded : Bool := false) : Program :=
  let carrier := RuntimeModel.integerSnapshot width signed
  let snapshot := [carrier.1,carrier.2].foldl app (.constant "PSigma" [1,0])
  let family : LTerm := .lam (.sort 1) (.lam (.sort 1) (.pi (.bound 0) (.bound 2)))
  let convert := if unbounded then .lam carrier.1 (.bound 0) else
    .lam snapshot ([carrier.1,carrier.2,.bound 0].foldl app (.constant "PSigma.fst" [1,0]))
  { traits := [{name := "SnapshotBridge",logicalModels := ["Self"],logicalSelfSnapshot := true,logicalInterface := some family}]
    impls := [{name := "bridge",application := {name := "SnapshotBridge",receiver},logicalWitness := some convert}]
    fns := [main] }

private def aggregateSnapshot (receiver : Ty) (snapshot : LTerm) : Program :=
  let family : LTerm := .lam (.sort 1) (.pi (.bound 0) (.bound 1))
  {traits := [{name := "Image",logicalSelfSnapshot := true,logicalInterface := some family}]
   impls := [{name := "image",application := {name := "Image",receiver},logicalWitness := some (.lam snapshot (.bound 0))}]
   fns := [main]}

private def unsignedSnapshot (width : Nat) : LTerm :=
  let (domain,range) := RuntimeModel.integerSnapshot width false
  [domain,range].foldl app (.constant "PSigma" [1,0])

private def recordSnapshot (actualWidth writtenWidth : Nat) : Program :=
  let leaf := RuntimeModel.productType [unsignedSnapshot writtenWidth] (RuntimeModel.marker {name := "Leaf"}).1
  let record := RuntimeModel.productType [leaf,c "Bool"] (RuntimeModel.marker {name := "Record"}).1
  {aggregateSnapshot (.named "Record") record with
    structs := [{name := "Leaf",fields := [("value",.int actualWidth)]},
                {name := "Record",fields := [("leaf",.named "Leaf"),("flag",.bool)]}]}

private def enumSnapshot (wrongTag : Bool := false) : Program :=
  let payloads := if wrongTag then [[unsignedSnapshot 8],[]] else [[],[unsignedSnapshot 8]]
  let snapshot := RuntimeModel.productType [EnumModel.payloadType payloads] (RuntimeModel.marker {name := "Choice"}).1
  {aggregateSnapshot (.named "Choice") snapshot with
    enums := [{name := "Choice",variants := [("Empty",[]),("Full",[.int 8])]}]}

private def enumSnapshotObserver (wrongWidth : Bool) : Except String Program := do
  let name := "Reading"
  let receiver := Ty.named name
  let p : Program := {enums := [{name,variants := [("Value",[.int 8])]}],fns := [main]}
  let (shape,variants) ← RuntimeModel.enumSnapshot p receiver
  let [fields] := variants | throw "expected one variant"
  let unit : LTerm := .constant "PUnit" [1]
  let payloadType := EnumModel.payloadType variants
  let tail := (RuntimeModel.marker shape.origin).1
  let snapshot := RuntimeModel.productType [payloadType] tail
  let payload ← RuntimeModel.project [payloadType] tail (.bound 0) 0
  let first := RuntimeModel.productType fields unit
  let family := EnumModel.family first EnumModel.empty
  let output := unsignedSnapshot (if wrongWidth then 16 else 8)
  let motive : LTerm := .lam (c "Bool") (.pi (app family (.bound 0)) output)
  let field ← RuntimeModel.project fields unit (.bound 0) 0
  let impossible := [c "False",.lam (c "False") unit,.bound 0].foldl app (.constant "PSigma.fst" [0,1])
  let impossibleBranch : LTerm := .lam EnumModel.empty
    ([output,impossible].foldl app (.constant "False.elim" [1]))
  let project (fn : String) := [c "Bool",family,payload].foldl app (.constant fn [1,1])
  let body := [motive,.lam first field,impossibleBranch,project "PSigma.fst",project "PSigma.snd"].foldl
    app (.constant "Bool.rec" [1])
  let interface : LTerm := .lam (.sort 1) (.pi (.bound 0) output)
  let trait : TraitDecl := {name := "Observe",logicalSelfSnapshot := true,logicalInterface := some interface}
  let impl : ImplDecl := {
    name := "observe"
    application := {name := "Observe",receiver}
    logicalWitness := some (.lam snapshot body)}
  return {p with traits := [trait],impls := [impl]}

private def capturedEnumSnapshot (changedTag : Bool) : Except String Program := do
  let name := "Packet"
  let receiver := Ty.named name
  let p : Program := {
    enums := [{name,variants := [("Data",[.int 8]),("Control",[.int 8])]}]
    fns := [main]}
  let (shape,variants) ← RuntimeModel.enumSnapshot p receiver
  let (domain,range) := RuntimeModel.integerSnapshot 8 false
  let byte : LTerm := .nat "255"
  let bounded := [domain,range,byte,app (c "Nat.le.refl") byte].foldl app (.constant "PSigma.mk" [1,0])
  let payloadType := EnumModel.payloadType variants
  let (marker,tail) := RuntimeModel.marker shape.origin
  let snapshot := RuntimeModel.productType [payloadType] marker
  let packet (tag : Nat) : Except String LTerm := do
    let payload ← EnumModel.payloadValue variants tag [bounded]
    RuntimeModel.productValue [payloadType] marker [payload] tail
  let data ← packet 0
  let selected ← packet (if changedTag then 1 else 0)
  let result := [snapshot,data,selected].foldl app (.constant "Eq" [1])
  let equality := [snapshot,data].foldl app (.constant "Eq.refl" [1])
  let unit : LTerm := .constant "PUnit" [1]
  let family : LTerm := .lam unit result
  let interface := [unit,family].foldl app (.constant "PSigma" [1,0])
  let witness := [unit,family,.constant "PUnit.unit" [1],equality].foldl app (.constant "PSigma.mk" [1,0])
  return {p with
    traits := [{name := "Capture",logicalSelfSnapshot := true,logicalInterface := some (.lam (.sort 1) interface)}]
    impls := [{name := "captured-data",application := {name := "Capture",receiver},logicalWitness := some witness}]}

private def phantomSnapshot (writtenWidth : Nat) : Program :=
  let snapshot := (RuntimeModel.marker {name := "Packet",arguments := [unsignedSnapshot writtenWidth]}).1
  {aggregateSnapshot (.apply "Packet" [.int 8] []) snapshot with
    genericStructs := [{parameters := [{name := "T"}],definition := {name := "Packet",fields := []}}]}

private def abstractSnapshot (useModel : Bool) : Except String Program := do
  let packet := Ty.apply "SnapshotPacket" [.param "T"] []
  let declarations : Program := {genericEnums := [{
    parameters := [{name := "T"}]
    definition := {name := "SnapshotPacket",variants := [("Read",[.param "T"]),("Empty",[])]}}]}
  -- The earlier binder is the model's carrier and the later one is the
  -- snapshot's carrier. They can be instantiated with different types.
  let model ← RuntimeModel.type declarations [("T",.bound 1)] packet
  let snapshot ← RuntimeModel.snapshotTypeIn declarations [("T",.bound 0)] packet
  let signature : LTerm := .pi (.sort 1) (.pi (.sort 1)
    (.pi snapshot (RuntimeModel.shift 1 snapshot)))
  let implementation : LTerm := .lam (.sort 1) (.lam (.sort 1)
    (.lam (if useModel then model else snapshot) (.bound 0)))
  return {declarations with
    logicalDefinitions := [{name := "keep_snapshot",type := signature,value := implementation}]
    fns := [main]}
private def program : Program := {
  traits := [{name := "Truth",logicalInterface := some interface}]
  impls := [{name := "truth-u32",application := {name := "Truth",receiver := u32},logicalWitness := some witness}]
  fns := [main] }

private def relationFamily : LTerm :=
  let relation : LTerm := .pi (.bound 0) (.pi (.bound 1) (.sort 0))
  let law : LTerm := .lam relation (.pi (.bound 1) (app (app (.bound 1) (.bound 0)) (.bound 0)))
  .lam (.sort 1) ([relation,law].foldl app (.constant "PSigma" [1,0]))
private def reflexiveWitness (carrier : LTerm) (forged : Bool := false) : LTerm :=
  let relation : LTerm := .pi carrier (.pi carrier (.sort 0))
  let law : LTerm := .lam relation (.pi carrier (app (app (.bound 1) (.bound 0)) (.bound 0)))
  let relationBody := if forged then c "False" else
    [carrier,.bound 1,.bound 0].foldl app (.constant "Eq" [1])
  let equality := .lam carrier (.lam carrier relationBody)
  let proof := .lam carrier ([carrier,.bound 0].foldl app (.constant "Eq.refl" [1]))
  [relation,law,equality,proof].foldl app (.constant "PSigma.mk" [1,0])
private def modelProgram : Program := {program with
  traits := [{name := "Relation",logicalModels := ["Self"],logicalInterface := some relationFamily}]
  impls := [{
    name := "u32-relation"
    application := {name := "Relation",receiver := u32}
    logicalWitness := some (reflexiveWitness (c "Nat"))}]}

private def coarseRelation (asIdentity : Bool) : Program :=
  let bool := c "Bool"
  let relation := .lam bool (.lam bool (c "True"))
  let relationType : LTerm := .pi bool (.pi bool (.sort 0))
  let law := .lam relationType (.pi bool (app (app (.bound 1) (.bound 0)) (.bound 0)))
  let witness := [relationType,law,relation,.lam bool (c "True.intro")].foldl app (.constant "PSigma.mk" [1,0])
  let holds := [c "Bool.false",c "Bool.true"].foldl app relation
  let identity := [bool,c "Bool.false",c "Bool.true"].foldl app (.constant "Eq" [1])
  let proof : ProofKernel.Definition := {
    name := "coarse_relation_proof",type := holds,value := c "True.intro",opaqueBody := true}
  let use : ProofKernel.Definition := {
    name := "use_coarse_relation",type := if asIdentity then identity else holds,value := c proof.name}
  {traits := [{name := "Coarse",logicalModels := ["Self"],logicalInterface := some relationFamily}],
    impls := [{name := "bool-coarse",application := {name := "Coarse",receiver := .bool},logicalWitness := some witness}],
    logicalDefinitions := [proof,use],fns := [main]}

private def twoModelProgram : Program :=
  let family : LTerm := .lam (.sort 1) (.lam (.sort 1)
    ([.bound 1,.lam (.bound 1) (.bound 1)].foldl app (.constant "PSigma" [1,1])))
  let pair : LTerm := [c "Bool",.lam (c "Bool") (c "Nat"),c "Bool.true",.nat "42"].foldl app (.constant "PSigma.mk" [1,1])
  {program with
    traits := [{name := "Pair",parameters := [{name := "Argument"}],logicalModels := ["Self","Argument"],logicalInterface := some family}]
    impls := [{name := "bool-nat-pair",application := {name := "Pair",receiver := .bool,types := [u32]},logicalWitness := some pair}]}

private def associatedWitnessProgram : Program := {modelProgram with
  traits := modelProgram.traits.map fun t => {t with associated := [{name := "Out"}]}
  impls := modelProgram.impls.map fun d => {d with associated := [{name := "Out", value := .bool}]}}

/-- The supplied term names the input type under the output-type binder. -/
private def modelArrow (input : LTerm) : LTerm := .lam (.sort 1) (.pi input (.bound 1))
private def carrierInterface : LTerm :=
  .lam (.sort 1) ([.sort 1,modelArrow (.bound 1)].foldl app (.constant "PSigma" [2,1]))
private def carrierWitness (output : LTerm) (convert : LTerm) : LTerm :=
  [.sort 1,modelArrow (c "Nat"),output,.lam (c "Nat") convert].foldl app (.constant "PSigma.mk" [2,1])
private def component (project : String) (model : Nat) (witness : LTerm) : LTerm :=
  [.sort 1,modelArrow (.bound (model + 1)),witness].foldl app (.constant project [2,1])
private def carrier (model : Nat) (witness : LTerm) : LTerm := component "PSigma.fst" model witness
private def converted (model : Nat) (witness arg : LTerm) : LTerm := app (component "PSigma.snd" model witness) arg
private def carrierCondition : LTerm :=
  let w : LTerm := .bound 2
  .lam (.sort 1) (.lam (app carrierInterface (.bound 0))
    (.lam (.bound 1) (.lam (.bound 2) ([carrier 3 w,converted 3 w (.bound 1),converted 3 w (.bound 0)].foldl app (.constant "Eq" [1])))))
private def carrierProof (wrong : Bool) : LTerm :=
  let w : LTerm := .bound 1
  let result := converted 2 w (.bound 0)
  let ty := if wrong then .bound 2 else carrier 2 w
  .lam (.sort 1) (.lam (app carrierInterface (.bound 0))
    (.lam (.bound 1) ([ty,result].foldl app (.constant "Eq.refl" [1]))))
private def modeling (receiver : Ty) : TraitApplication := {name := "Model",receiver}
private def modelClient (wrong : Bool) : GenericFnDecl := {
  parameters := [{name := "T"}]
  bounds := [modeling (.param "T")]
  definition := {
    name := "keep",params := [{name := "x",mode := .val,ty := .param "T"}],ret := .param "T"
    typedPostcondition := some {
      models := [.param "T"],evidence := [modeling (.param "T")],condition := carrierCondition,proof := carrierProof wrong}
    body := some (.ret (mv "x") []) } }
private def carrierProgram (wrong : Bool := false) : Program := {
  traits := [{name := "Model",logicalModels := ["Self"],logicalInterface := some carrierInterface}]
  impls := [
    {name := "model-u32",application := modeling u32,logicalWitness := some (carrierWitness (c "Bool") (c "Bool.true"))},
    {name := "model-u64",application := modeling (.int 64),logicalWitness := some (carrierWitness (c "Nat") (.bound 0))}]
  genericFns := [modelClient wrong]
  fns := [{main with body := some (blk [
    letv "n" (.int 64) (.instance (.function "keep" [.int 64] []) [.val (.integer 64 false 42)] [] []),
    letv "r" u32 (.instance (.function "keep" [u32] []) [.val (.nat 42)] [] []),
    .ret (mv "r") []])}] }


private def truth (receiver : Ty) : TraitApplication := {name := "Truth",receiver}
private def wrapped (t : Ty) : Ty := .apply "Wrap" [t] []
private def genericWitnessProgram : Program := {
  genericStructs := [{parameters := [{name := "T"}],definition := {name := "Wrap",fields := [("value",.param "T")]}}]
  traits := [{name := "Truth",logicalInterface := some interface}]
  impls := [
    {name := "truth-u32",application := truth u32,logicalWitness := some witness},
    {name := "truth-wrap",parameters := [{name := "T"}],bounds := [truth (.param "T")],
      application := truth (wrapped (.param "T")),
      logicalWitness := some (.lam (.sort 1) (.lam interface (.bound 0)))}]
  genericFns := [{
    parameters := [{name := "T"}]
    bounds := [truth (.param "T")]
    definition := {
      name := "read"
      ret := u32
      typedPostcondition := some {
        evidence := [truth (.param "T")]
        condition := .lam interface (.lam (c "Nat") (c "True"))
        proof := .lam interface (c "True.intro") }
      body := some (.ret (.nat 42) []) } }]
  fns := [{
    name := "main"
    ret := u32
    typedPostcondition := some {
      condition := .lam (c "Nat") (c "True")
      proof := .lam (c "Nat") (.lam (c "True") (.bound 0)) }
    body := some (blk [
      letv "r" u32 (.instance (.function "read" [wrapped u32] []) [] [] []),
      .ret (mv "r") []]) }] }


private def doubledWitnessProgram : Program :=
  let pair (a b : Ty) : Ty := .apply "Wrap2" [a,b] []
  let d : ImplDecl := {
    name := "truth-wrap2"
    parameters := [{name := "A"},{name := "B"}]
    bounds := [truth (.param "A"),truth (.param "B")]
    application := truth (pair (.param "A") (.param "B"))
    logicalWitness := some (.lam (.sort 1) (.lam (.sort 1)
      (.lam interface (.lam interface (.bound 1))))) }
  {genericWitnessProgram with
    genericStructs := [{parameters := d.parameters,definition := {name := "Wrap2",fields := [("a",.param "A"),("b",.param "B")]}}]
    impls := [genericWitnessProgram.impls[0]!,d]
    fns := genericWitnessProgram.fns.map fun f => {f with body := some (blk [
      letv "r" u32 (.instance (.function "read" [pair u32 u32] []) [] [] []),.ret (mv "r") []])} }


private def genericReflexive : LTerm :=
  let rel := .pi (.bound 0) (.pi (.bound 1) (.sort 0))
  let law := .lam rel (.pi (.bound 1) (app (app (.bound 1) (.bound 0)) (.bound 0)))
  let op := .lam (.bound 0) (.lam (.bound 1)
    ([.bound 2,.bound 1,.bound 0].foldl app (.constant "Eq" [1])))
  let proof := .lam (.bound 0) ([.bound 1,.bound 0].foldl app (.constant "Eq.refl" [1]))
  .lam (.sort 1) ([rel,law,op,proof].foldl app (.constant "PSigma.mk" [1,0]))
private def genericDependentProgram (wrong : Bool := false) : Program :=
  let relation (receiver argument : Ty) : TraitApplication := {name := "Relation",receiver,types := [argument]}
  let pair (a b : Ty) : Ty := .apply "Wrap2" [a,b] []
  let binder := app relationFamily (.bound 1)
  let witness := .lam (.sort 1) (.lam (.sort 1) (.lam binder (.lam binder (.bound (if wrong then 0 else 1)))))
  let concreteInterface := app relationFamily (c "Nat")
  {
    structs := [{name := "Source",fields := []}]
    genericStructs := [{parameters := [{name := "A"},{name := "B"}],definition := {name := "Wrap2",fields := [("a",.param "A"),("b",.param "B")]}}]
    traits := [{name := "Relation",parameters := [{name := "Argument"}],logicalModels := ["Argument"],logicalInterface := some relationFamily}]
    impls := [
      {name := "source-relation",parameters := [{name := "T"}],application := relation (.named "Source") (.param "T"),logicalWitness := some genericReflexive},
      {name := "wrap-relation",parameters := [{name := "A"},{name := "B"}],
        bounds := [relation (.named "Source") (.param "A"),relation (.named "Source") (.param "B")],
        application := relation (pair (.param "A") (.param "B")) (.param "A"),logicalWitness := some witness}]
    fns := [{main with typedPostcondition := some {
      evidence := [relation (pair u32 .bool) u32]
      condition := .lam concreteInterface (.lam (c "Nat") (c "True"))
      proof := .lam concreteInterface (c "True.intro")}}] }

private def genericWitnessTests : List Test := [
  {name := "generic witness models and dependent bounds retain their order",rule := "core.check.generic-logic",accept := true,
    prog := genericDependentProgram,run := some (.returned "42")},
  {name := "generic witness cannot exchange dependent bound slots",rule := "core.check.generic-logic",accept := false,
    prog := genericDependentProgram true},
  {name := "distinct witness bounds retain slots when their instances coincide",rule := "core.check.generic-logic",accept := true,
    prog := doubledWitnessProgram,run := some (.returned "42")},
  {name := "duplicate declared witness bounds share one slot",rule := "core.check.generic-logic",accept := true,
    prog := {genericWitnessProgram with impls := genericWitnessProgram.impls.map fun d => {d with bounds := d.bounds ++ d.bounds}},run := some (.returned "42")},
  {name := "a generic logical witness passes its checked bound",rule := "core.check.generic-logic",accept := true,
    prog := genericWitnessProgram,run := some (.returned "42")},
  {name := "a generic logical witness cannot omit its model binder",rule := "core.check.generic-logic",accept := false,
    prog := {genericWitnessProgram with impls := genericWitnessProgram.impls.map fun d => if d.name == "truth-wrap" then
      {d with logicalWitness := some (.lam (c "True") (.bound 0))} else d}},
  {name := "a generic logical witness cannot assume a missing bound",rule := "core.check.generic-logic",accept := false,
    prog := {genericWitnessProgram with impls := genericWitnessProgram.impls.map fun d => if d.name == "truth-wrap" then {d with bounds := []} else d}},
  {name := "a generic logical witness requires the instantiated bound",rule := "core.check.instance",accept := false,
    prog := {genericWitnessProgram with impls := genericWitnessProgram.impls.filter (·.name != "truth-u32")}},
  {name := "an unused generic logical witness is still checked",rule := "core.check.generic-logic",accept := false,
    prog := {genericWitnessProgram with fns := [main],genericFns := [],impls := genericWitnessProgram.impls.map fun d => if d.name == "truth-wrap" then
      {d with logicalWitness := some (.lam (.sort 1) (.lam (c "True") (.nat "42")))} else d}},
  {name := "a logical witness cannot hide growing evidence recursion",rule := "core.check.impl.founded",accept := false,
    prog := {genericWitnessProgram with impls := genericWitnessProgram.impls.map fun d => if d.name == "truth-wrap" then
      {d with bounds := [truth (wrapped (wrapped (.param "T")))]} else d}}
]

private def genericReceiverSnapshot (fault : Nat) (reverse : Bool) : Except String Program := do
  let a := Ty.param "A"
  let b := Ty.param "B"
  let parameters : List TypeParameter := [{name := "A"},{name := "B"}]
  let pair (left right : Ty) := Ty.apply "Pair" [left,right] []
  let receiver := if reverse then pair b a else pair a b
  let implementation : TraitApplication := {name := "Image",receiver}
  let family : LTerm := .lam (.sort 1) (.pi (.bound 0) (.bound 1))
  let trait : TraitDecl := {name := "Image",logicalSelfSnapshot := true,logicalInterface := some family}
  let base : Program := {
    traits := [trait],
    genericStructs := [{parameters,definition := {name := "Pair",fields := [("left",a),("right",b)]}}],
    fns := [main]}
  let carriers := [("A",.bound 1),("B",.bound 0)]
  let supplied := if fault == 1 then [("A",.bound 3),("B",.bound 2)]
    else if fault == 2 then carriers.reverse.map Prod.fst |>.zip [.bound 1,.bound 0] else carriers
  let implemented ← RuntimeModel.snapshotTypeIn base supplied receiver
  let witness := (List.replicate 4 (ProofKernel.Term.sort 1)).foldr ProofKernel.Term.lam (.lam implemented (.bound 0))
  let prog := {base with impls := [{name := "generic-image",application := implementation,parameters,logicalWitness := some witness}]}
  if fault != 0 then return prog
  let mut definitions := []
  for (index,left,right) in [(0,.int 8,.sint 16),(1,.sint 8,.int 16)] do
    let receiver := pair left right
    let applied : TraitApplication := {name := "Image",receiver}
    let domain ← RuntimeModel.snapshotType prog receiver
    let value ← LogicalWitness.selected prog {} [] [] applied
    let equal := [domain,.app (RuntimeModel.shift 1 value) (.bound 0),.bound 0].foldl app (.constant "Eq" [1])
    let proof := [domain,.bound 0].foldl app (.constant "Eq.refl" [1])
    definitions := definitions ++ [{name := s!"image_selected_{index}",type := .pi domain equal,value := .lam domain proof}]
  return {prog with logicalDefinitions := definitions}

private def genericReceiverSnapshotTests : List Test :=
  [("a generic receiver snapshot witness checks at distinct widths",true,0),
   ("a generic receiver snapshot witness cannot substitute model carriers",false,1),
   ("a generic receiver snapshot witness cannot swap its snapshot carriers",false,2)].map
    fun (name,accept,fault) =>
      match genericReceiverSnapshot fault false with
      | .ok prog => {name,rule := "types.logical.snapshot",accept,prog,run := if accept then some (.returned "42") else none}
      | .error error => {
          name := s!"{name}: {error}"
          rule := "types.logical.snapshot"
          accept := true
          prog := {}
          run := some (.returned "42")}

def generatedReceiverSnapshot (seed : Nat) : Program × Bool :=
  let fault := seed % 3
  match genericReceiverSnapshot fault (seed / 3 % 2 == 1) with
  | .ok program => (program, fault == 0)
  | .error error => (panic! error, true)

private def conditionalReceiverSnapshot (wrongBound reverse : Bool) : Except String Program := do
  let a := Ty.param "A"
  let b := Ty.param "B"
  let parameters : List TypeParameter := [{name := "A"},{name := "B"}]
  let pair (left right : Ty) := Ty.apply "Pair" [left,right] []
  let receiver := if reverse then pair b a else pair a b
  let family : LTerm := .lam (.sort 1) (.pi (.bound 0) (.bound 1))
  let trait : TraitDecl := {name := "Image",logicalSelfSnapshot := true,logicalInterface := some family}
  let base : Program := {
    traits := [trait],
    genericStructs := [{parameters,definition := {name := "Pair",fields := [("left",a),("right",b)]}}],
    fns := [main]}
  let pairSnapshot ← RuntimeModel.snapshotTypeIn base [("A",.bound 2),("B",.bound 1)] receiver
  let fields : List LTerm := if reverse then [.bound 2,.bound 3] else [.bound 3,.bound 2]
  let tail := (RuntimeModel.marker {name := "Pair",arguments := fields}).1
  let field ← RuntimeModel.project fields tail (.bound 0) (if reverse then 0 else 1)
  let body : LTerm := .letE (.bound 2) (.app (.bound 1) field) (.bound 1)
  let bound : LTerm := if wrongBound then .pi (.bound 1) (.bound 2) else .pi (.bound 0) (.bound 1)
  let witness := (List.replicate 4 (ProofKernel.Term.sort 1) ++ [bound,pairSnapshot]).foldr ProofKernel.Term.lam body
  let mut impls : List ImplDecl := [{
    name := "pair-image",application := {name := "Image",receiver},parameters,
    bounds := [{name := "Image",receiver := b}],logicalWitness := some witness}]
  for (name,ty) in [("bool-image",Ty.bool),("byte-image",.int 8)] do
    let snapshot ← RuntimeModel.snapshotType base ty
    impls := impls ++ [{
      name
      application := {name := "Image",receiver := ty}
      logicalWitness := some (.lam snapshot (.bound 0))}]
  let prog := {base with impls}
  if wrongBound then return prog
  let mut definitions := []
  for (index,other,image) in [(0,.sint 16,.int 8),(1,.int 16,.bool)] do
    let receiver := if reverse then pair image other else pair other image
    let domain ← RuntimeModel.snapshotType prog receiver
    let selected ← LogicalWitness.selected prog {} [] [] {name := "Image",receiver}
    let equality := [domain,.app (RuntimeModel.shift 1 selected) (.bound 0),.bound 0].foldl app (.constant "Eq" [1])
    let proof := [domain,.bound 0].foldl app (.constant "Eq.refl" [1])
    definitions := definitions ++ [{
      name := s!"conditional_image_{index}"
      type := .pi domain equality
      value := .lam domain proof}]
  return {prog with logicalDefinitions := definitions}

def generatedConditionalReceiverSnapshot (seed : Nat) : Program × Bool :=
  let wrongBound := seed % 2 == 1
  match conditionalReceiverSnapshot wrongBound (seed / 2 % 2 == 1) with
  | .ok program => (program,!wrongBound)
  | .error error => (panic! error,true)

private def conditionalReceiverSnapshotTests : List Test :=
  [("a snapshot-bearing bound uses the selected parameter",0),
   ("a snapshot-bearing bound cannot use another parameter",1)].map fun (name,seed) =>
    let (prog,accept) := generatedConditionalReceiverSnapshot seed
    {name,rule := "types.logical.snapshot",accept,prog,run := if accept then some (.returned "42") else none}

private def customCapture (replace : Bool) (fields := ["lit","blink"]) (selected := 0) : Except String Program := do
  let ty := Ty.named "Light"
  let bool := c "Bool"
  let shape : ModelOrigin := {name := "Light"}
  let (tail,_) := RuntimeModel.marker shape
  let types := fields.map fun _ => bool
  let raw := RuntimeModel.productType types tail
  let field ← RuntimeModel.project types tail (.bound 0) selected
  let model : ProofKernel.Definition := {
    name := "light_model",type := .pi raw bool,value := .lam raw field,opaqueBody := true}
  let capture := app (c model.name)
  let condition := [bool,capture (.bound 0),capture (.bound 2)].foldl app (.constant "Eq" [1])
  let proof := [bool,capture (.bound 1)].foldl app (.constant "Eq.refl" [1])
  let (ret,drop) := if replace then ("other","input") else ("input","other")
  let preserve : FnDecl := {
    name := "preserve",ret := ty,params := [⟨"input",.val,ty⟩,⟨"other",.val,ty⟩],
    body := some (blk [.drop (.loc drop),.ret (mv ret) []]),
    typedPostcondition := some {
      condition := .lam raw (.lam raw (.lam raw condition)),
      proof := .lam raw (.lam raw proof)}}
  return {
    structs := [{name := "Light",plain := true,fields := fields.map fun name => (name,.bool)}]
    logicalDefinitions := [model]
    fns := [main,preserve]}

def generatedCustomCapture (seed : Nat) : Program × Bool :=
  let width := seed % 5 + 2
  let fields := (List.range width).map fun i => s!"bit{i}"
  let replace := seed % 2 == 1
  ((customCapture replace fields (seed / 5 % width)).toOption.getD {}, !replace)

private def customCaptureTests : List Test :=
  [("a custom model capture follows the returned value",false),
   ("a custom model capture cannot reuse another value",true)].map fun (name,replace) =>
    let prog := (customCapture replace).toOption.getD {}
    {name,rule := "types.logical.model.replace",accept := !replace,prog,
     run := if replace then none else some (.returned "42")}

private def modelBoundProjection (assumeSnapshot : Bool) (extra := 0) : Program :=
  let snapshot : LTerm := .bound 0
  let witness := app carrierInterface snapshot
  let input : LTerm := .bound (extra + 1)
  let selected : LTerm := .bound (extra + 1)
  let result := if assumeSnapshot then .bound (extra + 2) else carrier (extra + 2) selected
  let body := converted (extra + 2) selected (.bound 0)
  let formals := List.replicate extra (c "Nat")
  let projection : ProofKernel.Definition := {
    name := "observe_model",type := .pi (.sort 1) (.pi witness (formals.foldr .pi (.pi input result))),
    value := .lam (.sort 1) (.lam witness (formals.foldr .lam (.lam input body))),opaqueBody := true}
  {fns := [main], logicalDefinitions := [projection]}

def generatedModelBoundProjection (seed : Nat) : Program × Bool :=
  let assumeSnapshot := seed % 2 == 1
  (modelBoundProjection assumeSnapshot (seed / 2 % 7), !assumeSnapshot)

private def modelBoundTests : List Test := [
  {name := "a model bound exposes its own associated model type", rule := "types.logical.model",
   prog := modelBoundProjection false,accept := true,run := some (.returned "42")},
  {name := "a model bound cannot assume its model is the snapshot type", rule := "types.logical.model",
   prog := modelBoundProjection true,accept := false}]

private def composedRecordModel (rawField : Bool) (leading := 0) : Except String Program := do
  let bool := c "Bool"
  let nat := c "Nat"
  let (lightTail,_) := RuntimeModel.marker {name := "Light"}
  let rawLight := RuntimeModel.productType [bool,bool] lightTail
  let bulb ← RuntimeModel.project [bool,bool] lightTail (.bound 0) 0
  let view : ProofKernel.Definition := {
    name := "light_view",type := .pi rawLight bool,value := .lam rawLight bulb,opaqueBody := true}
  let (tail,mark) := RuntimeModel.marker {name := "Wrap"}
  let preceding := List.replicate leading nat
  let rawFields := preceding ++ [rawLight,nat]
  let publicFields := preceding ++ [bool,nat]
  let raw := RuntimeModel.productType rawFields tail
  let result := RuntimeModel.productType publicFields tail
  let fields ← (List.range rawFields.length).mapM fun index => do
    let value ← RuntimeModel.project rawFields tail (.bound 0) index
    return if index == leading && !rawField then app (c view.name) value else value
  let model ← RuntimeModel.productValue publicFields tail fields mark
  let composed : ProofKernel.Definition := {
    name := "wrap_model",type := .pi raw result,value := .lam raw model,opaqueBody := true}
  return {fns := [main],logicalDefinitions := [view,composed]}

def generatedComposedRecordModel (seed : Nat) : Program × Bool :=
  let rawField := seed % 2 == 1
  match composedRecordModel rawField (seed / 2 % 7) with
  | .ok program => (program, !rawField)
  | .error message => (panic! message, true)

private def composedRecordTests : List Test :=
  [("a structural record composes its field's declared model",false),
   ("a structural record cannot substitute a raw field for its declared model",true)].map fun (name,fault) =>
    let prog := (composedRecordModel fault).toOption.getD {}
    {name,rule := "types.logical.model.structural",prog,accept := !fault,
     run := if fault then none else some (.returned "42")}

private def selectEnumModel (result : LTerm) (variants : List (List LTerm))
    (handlers : List LTerm) (payload : LTerm) : Except String LTerm := do
  match variants,handlers with
  | [],[] =>
    let impossible := [c "False",.lam (c "False") (.constant "PUnit" [1]),payload].foldl app (.constant "PSigma.fst" [0,1])
    return [result,impossible].foldl app (.constant "False.elim" [1])
  | fields::rest,firstHandler::otherHandlers =>
    let unit : LTerm := .constant "PUnit" [1]
    let first := RuntimeModel.productType fields unit
    let tail := EnumModel.payloadType rest
    let family := EnumModel.family first tail
    let motive : LTerm := .lam (c "Bool") (.pi (app (RuntimeModel.shift 1 family) (.bound 0)) (RuntimeModel.shift 2 result))
    let arguments ← (List.range fields.length).mapM (RuntimeModel.project (fields.map (RuntimeModel.shift 1)) unit (.bound 0))
    let firstBranch : LTerm := .lam first (arguments.foldl app (RuntimeModel.shift 1 firstHandler))
    let laterBranch ← selectEnumModel (RuntimeModel.shift 1 result)
      (rest.map (List.map (RuntimeModel.shift 1))) (otherHandlers.map (RuntimeModel.shift 1)) (.bound 0)
    let tag := [c "Bool",family,payload].foldl app (.constant "PSigma.fst" [1,1])
    let data := [c "Bool",family,payload].foldl app (.constant "PSigma.snd" [1,1])
    return [motive,firstBranch,.lam tail laterBranch,tag,data].foldl app (.constant "Bool.rec" [1])
  | _,_ => throw "model conversion needs one branch per variant"
termination_by variants.length
decreasing_by simp

private def composedEnumModel (loseTag : Bool) (reverse := false) : Except String Program := do
  let bool := c "Bool"
  let (lightTail,lightTag) := RuntimeModel.marker {name := "Light"}
  let rawLight := RuntimeModel.productType [bool,bool] lightTail
  let bulb ← RuntimeModel.project [bool,bool] lightTail (.bound 0) 0
  let view : ProofKernel.Definition := {
    name := "light_view",type := .pi rawLight bool,value := .lam rawLight bulb,opaqueBody := true}
  let (origin,mark) := RuntimeModel.marker {name := "MaybeLight"}
  let rawFields := if reverse then [[rawLight],[]] else [[],[rawLight]]
  let publicFields := if reverse then [[bool],[]] else [[],[bool]]
  let rawPayloadType := EnumModel.payloadType rawFields
  let publicPayloadType := EnumModel.payloadType publicFields
  let raw := RuntimeModel.productType [rawPayloadType] origin
  let result := RuntimeModel.productType [publicPayloadType] origin
  let construct := fun fields index values => do
    let payload ← EnumModel.payloadValue fields index values
    RuntimeModel.productValue [EnumModel.payloadType fields] origin [payload] mark
  let missingTag := if reverse then 1 else 0
  let presentTag := if reverse then 0 else 1
  let missing ← if loseTag then construct publicFields presentTag [c "Bool.false"] else construct publicFields missingTag []
  let present ← construct publicFields presentTag [app (c view.name) (.bound 0)]
  let payload ← RuntimeModel.project [rawPayloadType] origin (.bound 0) 0
  let handlers := if reverse then [.lam rawLight present,missing] else [missing,.lam rawLight present]
  let conversion ← selectEnumModel result rawFields handlers payload
  let compose : ProofKernel.Definition := {
    name := "maybe_model",type := .pi raw result,value := .lam raw conversion}
  let light ← RuntimeModel.productValue [bool,bool] lightTail [c "Bool.true",c "Bool.false"] lightTag
  let inputs ← [(missingTag,[],[]),(presentTag,[light],[app (c view.name) light])].mapM fun (tag,rawValues,values) => do
    let input ← construct rawFields tag rawValues
    let expected ← construct publicFields tag values
    let proof : ProofKernel.Definition := {
      name := s!"variant_{tag}"
      type := [result,app (c compose.name) input,expected].foldl app (.constant "Eq" [1])
      value := [result,expected].foldl app (.constant "Eq.refl" [1])}
    return proof
  return {fns := [main],logicalDefinitions := [view,compose] ++ inputs}

def generatedComposedEnumModel (seed : Nat) : Program × Bool :=
  let loseTag := seed % 2 == 1
  match composedEnumModel loseTag (seed / 2 % 2 == 1) with
  | .ok program => (program,!loseTag)
  | .error message => (panic! message,true)

private def composedEnumTests : List Test :=
  [("a structural enum composes the model of its selected payload",false),
   ("a structural enum model must preserve the captured tag",true)].map fun (name,fault) =>
    let prog := (composedEnumModel fault).toOption.getD {}
    {name,rule := "types.logical.model.structural",prog,accept := !fault,
     run := if fault then none else some (.returned "42")}

private def genericRecordModel (rawResult : Bool) (reverse := false) : Except String Program := do
  let witness := app carrierInterface (.bound 0)
  let model := carrier 1 (.bound 0)
  let (tail,_) := RuntimeModel.marker {name := "GenericWrap",arguments := [.bound 2]}
  let fields := if reverse then [c "Bool",model] else [model,c "Bool"]
  let record := RuntimeModel.productType fields tail
  let field ← RuntimeModel.project (fields.map (RuntimeModel.shift 1))
    (RuntimeModel.shift 1 tail) (.bound 0) (if reverse then 1 else 0)
  let result := if rawResult then .bound 3 else RuntimeModel.shift 1 model
  let projection : ProofKernel.Definition := {
    name := "generic_model_field"
    type := .pi (.sort 1) (.pi (.sort 1) (.pi witness (.pi record result)))
    value := .lam (.sort 1) (.lam (.sort 1) (.lam witness (.lam record field)))
    opaqueBody := true}
  return {fns := [main],logicalDefinitions := [projection]}

private def genericRecordModelTests : List Test :=
  [("a structural model can compose an abstract field's associated model",false),
   ("a structural model cannot identify an abstract field's model with its raw carrier",true)].map fun (name,fault) =>
    let prog := (genericRecordModel fault).toOption.getD {}
    {name,rule := "types.logical.model.structural",prog,accept := !fault,
     run := if fault then none else some (.returned "42")}

private def genericEnumModel (rawResult : Bool) (reverse := false) : Except String Program := do
  let witness := app carrierInterface (.bound 0)
  let model := carrier 1 (.bound 0)
  let (tail,_) := RuntimeModel.marker {name := "GenericChoice",arguments := [.bound 2]}
  let fields := if reverse then [[model],[]] else [[],[model]]
  let enum := RuntimeModel.productType [EnumModel.payloadType fields] tail
  let variantTypes := fields.map (List.map (RuntimeModel.shift 2))
  let payloadType := EnumModel.payloadType variantTypes
  let payload ← RuntimeModel.project [payloadType] (RuntimeModel.shift 2 tail) (.bound 1) 0
  let result := RuntimeModel.shift 2 model
  let selected : LTerm := .lam result (.bound 0)
  let handlers := if reverse then [selected,.bound 0] else [.bound 0,selected]
  let value ← selectEnumModel result variantTypes handlers payload
  let declared := if rawResult then .bound 4 else result
  let read : ProofKernel.Definition := {
    name := "generic_model_payload"
    type := .pi (.sort 1) (.pi (.sort 1) (.pi witness (.pi enum (.pi (RuntimeModel.shift 1 model) declared))))
    value := .lam (.sort 1) (.lam (.sort 1) (.lam witness (.lam enum (.lam (RuntimeModel.shift 1 model) value))))
    opaqueBody := true}
  return {fns := [main],logicalDefinitions := [read]}

private def genericEnumModelTests : List Test :=
  [("a structural enum observer returns the associated payload model",false),
   ("a structural enum observer cannot return an abstract raw carrier in place of its model",true)].map fun (name,fault) =>
    let prog := (genericEnumModel fault).toOption.getD {}
    {name,rule := "types.logical.model.structural",prog,accept := !fault,
     run := if fault then none else some (.returned "42")}

def generatedGenericStructuralModel (seed : Nat) : Program × Bool :=
  let rawResult := seed % 2 == 1
  let reverse := seed / 2 % 2 == 1
  let result := if seed / 4 % 2 == 0 then genericRecordModel rawResult reverse else genericEnumModel rawResult reverse
  match result with
  | .ok program => (program,!rawResult)
  | .error message => (panic! message,true)

private def runtimeSnapshotBound (swapSnapshots : Bool) (wrongCall := false)
    (firstWidth := 8) (secondWidth := 16) : Except String Program := do
  let t := Ty.param "T"
  let u := Ty.param "U"
  let parameters : List TypeParameter := [{name := "T"},{name := "U"}]
  let bounds := [modeling t,modeling u]
  let bool := c "Bool"
  let truth := c "Bool.true"
  let eq ty a b := [ty,a,b].foldl app (.constant "Eq" [1])
  let trueWitness (width : Nat) : LTerm :=
    let snapshot := unsignedSnapshot width
    [.sort 1,modelArrow snapshot,bool,.lam snapshot truth].foldl app (.constant "PSigma.mk" [2,1])
  let program : Program := {
    traits := [{name := "Model",logicalSelfSnapshot := true,logicalInterface := some carrierInterface}]
    impls := [firstWidth,secondWidth].map fun width => {
      name := s!"model-u{width}",application := modeling (.int width),logicalWitness := some (trueWitness width)}}
  let scope ← LogicalWitness.scope program parameters bounds parameters
  let some (_,raw) := scope.models.find? (·.1 == "T") | throw "missing raw model"
  let some (_,snapshot) := scope.snapshots.find? (·.1 == "T") | throw "missing snapshot"
  let close (body : LTerm) := scope.domains.foldr ProofKernel.Term.lam (.lam raw body)
  let modeled := converted 5 (.bound 3) (.bound 0)
  let required : LTerm := .pi (RuntimeModel.shift 1 snapshot) (eq (carrier 5 (.bound 3)) modeled modeled)
  let keep : GenericFnDecl := {parameters,bounds,definition := {
    name := "keep",params := [{name := "x",mode := .val,ty := t}],ret := t,
    body := some (.ret (mv "x") []),typedPostcondition := some {
      models := [t,u],snapshots := if swapSnapshots then [u,t] else [t,u],evidence := bounds,
      requirement := some (close required),
      condition := close (.lam (RuntimeModel.shift 1 raw) (c "True")),
      proof := close (.lam required (c "True.intro"))}}}
  let concreteSnapshot := unsignedSnapshot (if wrongCall then secondWidth else firstWidth)
  let premise : LTerm := .pi concreteSnapshot (eq bool truth truth)
  let first : LTerm := .lam concreteSnapshot ([bool,truth].foldl app (.constant "Eq.refl" [1]))
  let continuation : LTerm := .pi (c "Nat") (.pi (c "True") (c "True"))
  let rest : LTerm := .lam (c "Nat") (.lam (c "True") (.bound 0))
  let main := {main with
    body := some (blk [letv "r" (.int firstWidth) (.instance (.function "keep" [.int firstWidth,.int secondWidth] [])
      [.val (.integer firstWidth false 7)] [] []), .ret (.nat 42) []]),
    typedPostcondition := some {
      condition := .lam (c "Nat") (c "True")
      proof := [premise,continuation,first,rest].foldl app (c "And.intro")}}
  return {program with genericFns := [keep],fns := [main]}

def generatedRuntimeSnapshotBound (seed : Nat) : Program × Bool :=
  let mode := seed % 3
  let firstWidth := if seed / 3 % 2 == 0 then 8 else 32
  let secondWidth := if seed / 6 % 2 == 0 then 16 else 64
  match runtimeSnapshotBound (mode == 1) (mode == 2) firstWidth secondWidth with
  | .ok program => (program,mode == 0)
  | .error message => (panic! message,true)

private def runtimeSnapshotBoundTests : List Test :=
  [("a runtime contract uses the snapshot type of its model witness",0),
   ("a runtime contract cannot swap the snapshots of different model witnesses",1),
   ("a runtime call cannot supply a proof for a different snapshot width",2)].map fun (name,mode) =>
    let (prog,accept) := generatedRuntimeSnapshotBound mode
    {name,rule := "core.check.generic-logic",prog,accept,
     run := if accept then some (.returned "42") else none}

def generatedRuntimeSnapshotArgument (seed : Nat) : Program × Bool := Id.run do
  let fault := seed % 3
  let first := if seed / 3 % 2 == 0 then 8 else 32
  let second := if seed / 6 % 2 == 0 then 16 else 64
  let t := Ty.param "T"
  let u := Ty.param "U"
  let parameters : List TypeParameter := [{name := "T"},{name := "U"}]
  let eq ty a b := [ty,a,b].foldl app (.constant "Eq" [1])
  let reflexive ty a := [ty,a].foldl app (.constant "Eq.refl" [1])
  let close body := [.sort 1,.sort 1,.sort 1,.bound 2].foldr ProofKernel.Term.lam body
  let genericRequirement : LTerm := .pi (.bound 1) (eq (.bound 2) (.bound 0) (.bound 0))
  let keep : GenericFnDecl := {parameters,definition := {
    name := "keep",params := [⟨"x",.val,t⟩],ret := t,body := some (.ret (mv "x") []),
    typedPostcondition := some {
      models := [t,u],snapshots := [if fault == 1 then .param "Missing" else t],
      requirement := some (close genericRequirement),
      condition := close (.lam (.bound 3) (c "True")),
      proof := close (.lam genericRequirement (c "True.intro"))}}}
  let snapshot := unsignedSnapshot (if fault == 2 then second else first)
  let premise : LTerm := .pi snapshot (eq (RuntimeModel.shift 1 snapshot) (.bound 0) (.bound 0))
  let witness : LTerm := .lam snapshot (reflexive (RuntimeModel.shift 1 snapshot) (.bound 0))
  let continuation : LTerm := .pi (c "Nat") (.pi (c "True") (c "True"))
  let rest : LTerm := .lam (c "Nat") (.lam (c "True") (.bound 0))
  let call : RVal := .instance (.function "keep" [.int first,.int second] []) [.val (.integer first false 7)] [] []
  let main := {main with
    body := some (blk [letv "r" (.int first) call, .ret (.nat 42) []]),
    typedPostcondition := some {
      condition := .lam (c "Nat") (c "True"),
      proof := [premise,continuation,witness,rest].foldl app (c "And.intro")}}
  return ({genericFns := [keep],fns := [main]},fault == 0)

private def runtimeSnapshotArgumentTests : List Test :=
  [("a runtime contract can quantify over its generic snapshot carrier",0),
   ("a runtime contract cannot request an undeclared snapshot carrier",1),
   ("runtime calls supply the snapshot carrier of the actual type argument",2)].map fun (name,mode) =>
    let (prog,accept) := generatedRuntimeSnapshotArgument mode
    {name,rule := "core.check.generic-logic",prog,accept,
     run := if accept then some (.returned "42") else none}

private def boundEntrySnapshot (fault firstWidth secondWidth : Nat) : Except String Program := do
  let t := Ty.param "T"
  let u := Ty.param "U"
  let parameters : List TypeParameter := [{name := "T"},{name := "U"}]
  let bounds := [modeling t,modeling u]
  let program ← runtimeSnapshotBound false false firstWidth secondWidth
  let scope ← LogicalWitness.scope program parameters bounds parameters
  let entries : List LTerm := [.bound 5,.bound 5]
  let inputSnapshot : LTerm := .bound 5
  let value := converted 6 (.bound 4) (.bound 0)
  let model := carrier 6 (.bound 4)
  let eq := [model,value,value].foldl app (.constant "Eq" [1])
  let reflexive := [model,value].foldl app (.constant "Eq.refl" [1])
  let checked : GenericFnDecl := {parameters,bounds,definition := {
    name := "inspect",params := [⟨"x",.val,t⟩,⟨"y",.val,u⟩],ret := t,
    body := some (blk [.drop (.loc "y"),.ret (mv "x") []]),typedPostcondition := some {
      models := [t,u],snapshots := [t,u],evidence := bounds,
      entrySnapshotGroups := [[⟨if fault == 1 then 1 else 0,[],none⟩]],
      knownSnapshotGroups := if fault == 2 then [0,1] else [0],
      bodyOnly := true,
      condition := (scope.domains ++ entries ++ [ProofKernel.Term.bound 7]).foldr ProofKernel.Term.lam (c "True"),
      proof := (scope.domains ++ entries ++ [inputSnapshot]).foldr ProofKernel.Term.lam
        (.letE eq reflexive (c "True.intro"))}}}
  let main := {main with body := some (blk [
    letv "result" (.int firstWidth) (.instance (.function "inspect" [.int firstWidth,.int secondWidth] [])
      [.val (.integer firstWidth false 42),.val (.integer secondWidth false 0)] [] []),
    .ret (.nat 42) []])}
  return {program with genericFns := [checked],fns := [main]}

def generatedBoundEntrySnapshot (seed : Nat) : Program × Bool :=
  let fault := seed % 3
  let first := if seed / 3 % 2 == 0 then 8 else 32
  let second := if seed / 6 % 2 == 0 then 16 else 64
  match boundEntrySnapshot fault first second with
  | .ok program => (program,fault == 0)
  | .error message => (panic! message,true)

private def boundEntrySnapshotTests : List Test :=
  [("a captured generic snapshot uses its Model receiver's snapshot type",0),
   ("a captured generic snapshot cannot use a different Model receiver's type",1),
   ("a known snapshot group must select a declared group",2)].map fun (name,mode) =>
    let (prog,accept) := generatedBoundEntrySnapshot mode
    {name,rule := "core.check.generic-logic",prog,accept,
      run := if accept then some (.returned "42") else none}

def tests : List Test := boundEntrySnapshotTests ++ runtimeSnapshotBoundTests ++ runtimeSnapshotArgumentTests ++ genericEnumModelTests ++ genericRecordModelTests ++ composedEnumTests ++ composedRecordTests ++ modelBoundTests ++ genericWitnessTests ++ genericReceiverSnapshotTests ++ conditionalReceiverSnapshotTests ++ customCaptureTests ++ [
  {name := "logical equivalence may relate distinct values",rule := "logic.eq.equiv",
    accept := true,prog := coarseRelation false,run := some (.returned "42")},
  {name := "logical equivalence cannot substitute for identity",rule := "logic.eq.equiv",
    accept := false,prog := coarseRelation true},

  {name := "a record snapshot witness preserves nested field ranges",rule := "core.check.generic-logic",accept := true,
    prog := recordSnapshot 8 8,run := some (.returned "42")},
  {name := "a record snapshot cannot substitute a wider nested field",rule := "core.check.generic-logic",accept := false,
    prog := recordSnapshot 8 16},
  {name := "an enum snapshot witness preserves its ordered tags and payloads",rule := "core.check.generic-logic",accept := true,
    prog := enumSnapshot,run := some (.returned "42")},
  {name := "an enum snapshot cannot move a payload to another tag",rule := "core.check.generic-logic",accept := false,
    prog := enumSnapshot true},
  {name := "an enum snapshot match reads a bounded payload",rule := "core.check.generic-logic",accept := true,
    prog := (enumSnapshotObserver false).toOption.get!,run := some (.returned "42")},
  {name := "an enum snapshot match cannot widen a bounded payload",rule := "core.check.generic-logic",accept := false,
    prog := (enumSnapshotObserver true).toOption.get!},
  {name := "a converted enum snapshot retains the constructor tag",rule := "core.check.generic-logic",accept := true,
    prog := (capturedEnumSnapshot false).toOption.get!,run := some (.returned "42")},
  {name := "a converted enum snapshot cannot exchange tags with identical payloads",rule := "core.check.generic-logic",accept := false,
    prog := (capturedEnumSnapshot true).toOption.get!},
  {name := "an applied snapshot witness retains unused type arguments",rule := "core.check.generic-logic",accept := true,
    prog := phantomSnapshot 8,run := some (.returned "42")},
  {name := "a snapshot cannot use an unrelated phantom argument",rule := "core.check.generic-logic",accept := false,
    prog := phantomSnapshot 16},
  {name := "an abstract enum snapshot binds its own payload carrier",rule := "types.logical.snapshot",accept := true,
    prog := (abstractSnapshot false).toOption.get!,run := some (.returned "42")},
  {name := "an abstract enum snapshot cannot take the payload model carrier",rule := "types.logical.snapshot",accept := false,
    prog := (abstractSnapshot true).toOption.get!},
  {name := "a snapshot witness uses the signed range of its receiver",rule := "core.check.generic-logic",accept := true,
    prog := snapshotProgram (.sint 8) 8 true,run := some (.returned "42")},
  {name := "a snapshot witness uses the width of its receiver",rule := "core.check.generic-logic",accept := false,
    prog := snapshotProgram u32 64 false},
  {name := "a snapshot witness uses the signedness of its receiver",rule := "core.check.generic-logic",accept := false,
    prog := snapshotProgram (.sint 32) 32 false},
  {name := "a model cannot substitute for a bounded receiver snapshot",rule := "core.check.generic-logic",accept := false,
    prog := snapshotProgram u32 32 false true},
  {name := "a receiver snapshot binder requires a logical interface",rule := "core.check.generic-logic",accept := false,
    prog := {traits := [{name := "SnapshotBridge",logicalSelfSnapshot := true}],fns := [main]}},
  {name := "logical witnesses carry the type of their converted values",rule := "core.check.generic-logic",accept := true,
    prog := carrierProgram,run := some (.returned "42")},
  {name := "a logical witness method must produce its chosen carrier",rule := "core.check.generic-logic",accept := false,
    prog := {carrierProgram with genericFns := [],fns := [main],impls := carrierProgram.impls.map fun d => if d.name == "model-u32" then
      {d with logicalWitness := some (carrierWitness (c "Bool") (.bound 0))} else d}},
  {name := "an abstract logical carrier cannot be replaced by the input model",rule := "core.check.generic-logic",accept := false,
    prog := carrierProgram true},
  {name := "a type-valued witness family still takes a model type",rule := "core.check.generic-logic",accept := false,
    prog := {carrierProgram with impls := [],genericFns := [],fns := [main],traits := carrierProgram.traits.map fun t =>
      {t with logicalInterface := some (.lam (c "Nat") ([.sort 1,modelArrow (c "Nat")].foldl app (.constant "PSigma" [2,1])))}}},
  {name := "runtime associated types coexist with checked logical witnesses",rule := "core.check.generic-logic",accept := true,
    prog := associatedWitnessProgram,run := some (.returned "42")},
  {name := "a runtime associated definition cannot replace a logical witness",rule := "core.check.generic-logic",accept := false,
    prog := {associatedWitnessProgram with impls := associatedWitnessProgram.impls.map fun d =>
      {d with logicalWitness := some (reflexiveWitness (c "Nat") true)}}},
  {name := "a logical witness cannot replace a required associated definition",rule := "core.ty.assoc",accept := false,
    prog := {associatedWitnessProgram with impls := associatedWitnessProgram.impls.map fun d => {d with associated := []}}},
  {name := "a logical family retains both model arguments in order",rule := "core.check.generic-logic",accept := true,
    prog := twoModelProgram,run := some (.returned "42")},
  {name := "logical family model arguments cannot be swapped",rule := "core.check.instance",accept := false,
    prog := {twoModelProgram with traits := twoModelProgram.traits.map fun t => {t with logicalModels := ["Argument","Self"]}}},
  {name := "a trait law shares its operation and receiver model",rule := "core.check.generic-logic",accept := true,
    prog := modelProgram,run := some (.returned "42")},
  {name := "a dependent trait law must prove the supplied operation",rule := "core.check.generic-logic",accept := false,
    prog := {modelProgram with impls := modelProgram.impls.map fun d => {d with logicalWitness := some (reflexiveWitness (c "Nat") true)}}},
  {name := "a trait witness cannot replace the receiver model",rule := "core.check.instance",accept := false,
    prog := {modelProgram with impls := modelProgram.impls.map fun d => {d with logicalWitness := some (reflexiveWitness (c "Bool"))}}},
  {name := "a trait logical family cannot invent a model parameter",rule := "core.check.generic",accept := false,
    prog := {modelProgram with traits := modelProgram.traits.map fun t => {t with logicalModels := ["Missing"]}}},
  {name := "a trait logical family cannot duplicate a model parameter",rule := "core.check.generic",accept := false,
    prog := {modelProgram with traits := modelProgram.traits.map fun t => {t with logicalModels := ["Self","Self"]}}},
  {name := "model parameters cannot exist without a logical interface",rule := "core.check.generic",accept := false,
    prog := {modelProgram with traits := modelProgram.traits.map fun t => {t with logicalInterface := none},impls := []}},
  {name := "a trait logical witness is independently kernel checked",rule := "core.check.generic-logic",
    accept := true,prog := program,run := some (.returned "42")},
  {name := "an unused logical witness cannot contain a value instead of a proof",rule := "core.check.generic-logic",
    accept := false,prog := {program with impls := program.impls.map fun d => {d with logicalWitness := some (.nat "42")}}},
  {name := "an implementation cannot omit its logical witness",rule := "core.check.trait",
    accept := false,prog := {program with impls := program.impls.map fun d => {d with logicalWitness := none}}},
  {name := "a logical witness requires a declared interface",rule := "core.check.trait",
    accept := false,prog := {program with traits := program.traits.map fun t => {t with logicalInterface := none}}},
  {name := "a logical interface must itself be a type",rule := "logic.theory",
    accept := false,prog := {program with traits := program.traits.map fun t => {t with logicalInterface := some (.nat "42")}}}]

/-- Dependent witnesses with large mathematical values. Mutations alter the
value, the proof, the declared family or the metadata presence independently. -/
private def generatedClosed (seed : Nat) : Program × Bool := Id.run do
  let number := (seed * 1103515245 + 12345) % 2147483648
  let n : LTerm := .nat (toString (2^64 + number))
  let other : LTerm := .nat (toString (2^64 + number + 1))
  let eq (a b : LTerm) := [c "Nat",a,b].foldl app (.constant "Eq" [1])
  let family : LTerm := .lam (c "Nat") (eq (.bound 0) n)
  let pairType := [c "Nat",family].foldl app (.constant "PSigma" [1,0])
  let mode := number % 8
  let value := if mode == 1 then other else n
  let proof := if mode == 2 then c "True.intro" else [c "Nat",n].foldl app (.constant "Eq.refl" [1])
  let pair := [c "Nat",family,value,proof].foldl app (.constant "PSigma.mk" [1,0])
  let declaration := if mode == 3 then some n else if mode == 4 then none else some pairType
  let witness := if mode == 5 then none else if mode == 6 then some (.bound 0) else some pair
  let p := {program with
    traits := [{name := "Truth",logicalInterface := declaration}]
    impls := [{name := "truth-u32",application := {name := "Truth",receiver := u32},logicalWitness := witness}]}
  return (p,mode == 0 || mode == 7)

private def generatedFamily (seed : Nat) : Program × Bool := Id.run do
  let mode := seed % 8
  let boolean := seed / 8 % 2 == 0
  let argument := seed / 16 % 2 == 0
  let carrier := c (if boolean then "Bool" else "Nat")
  let wrong := c (if boolean then "Nat" else "Bool")
  let ty := if boolean then Ty.bool else u32
  let parameter := if argument then "Argument" else "Self"
  let t : TraitDecl := {
    name := "Relation",parameters := if argument then [{name := "Argument"}] else []
    logicalModels := if mode == 3 then ["Missing"] else if mode == 6 then [parameter,parameter] else [parameter]
    logicalInterface := if mode == 4 then none else some relationFamily}
  let d : ImplDecl := {
    name := "relation-instance",application := {name := "Relation",receiver := if argument then u32 else ty,types := if argument then [ty] else []}
    logicalWitness := if mode == 5 then none else some (reflexiveWitness (if mode == 2 then wrong else carrier) (mode == 1))}
  return ({program with traits := [t],impls := [d]},mode == 0 || mode == 7)

def generated (seed : Nat) : Program × Bool :=
  if seed / 32 % 8 == 6 then
    let width := [8,16,32,64,128][seed / 4 % 5]!
    let wrong := seed % 2 == 0
    (recordSnapshot width (if wrong then (if width == 8 then 16 else 8) else width),!wrong)
  else if seed / 32 % 8 == 5 then
    let width := [8,16,32,64,128][seed / 4 % 5]!
    let signed := seed / 4 % 2 == 0
    let mode := seed % 4
    let receiver := if signed then Ty.sint width else Ty.int width
    (snapshotProgram receiver (if mode == 1 then (if width == 8 then 16 else 8) else width)
      (if mode == 2 then !signed else signed) (mode == 3), mode == 0)
  else if seed / 32 % 4 == 3 then
    let mode := seed % 4
    let p := carrierProgram (mode == 3)
    let isBoolean := seed / 4 % 2 == 0
    let output := c (if isBoolean then "Bool" else "Nat")
    let converted := if mode == 2 then
      if isBoolean then .nat (toString seed) else c "Bool.true"
      else if isBoolean then c "Bool.false" else .nat (toString seed)
    let impls := p.impls.map fun d => if d.name == "model-u32" then
      {d with logicalWitness := some (carrierWitness output converted)} else d
    ({p with impls},mode < 2)
  else if seed % 2 == 0 then generatedClosed (seed/2) else
    let (p,ok) := generatedFamily (seed/2)
    if seed / 32 % 2 == 0 then (p,ok) else
      let t := p.traits[0]!
      let d := p.impls[0]!
      let output := if seed / 64 % 2 == 0 then Ty.bool else u32
      let hasOutput := seed / 128 % 3 != 2
      let p := {p with
        traits := [{t with associated := [{name := "Out"}]}]
        impls := [{d with associated := if hasOutput then [{name := "Out", value := output}] else []}]}
      (p,ok && hasOutput)


/-- Generic witnesses exercise declaration arity separately from instantiation.
The old closed/family generator remains unchanged. -/
def generatedGeneric (seed : Nat) : Program × Bool := Id.run do
  let mode := seed % 10
  let base := if seed / 10 % 3 == 0 then genericWitnessProgram else if seed / 10 % 3 == 1 then doubledWitnessProgram else genericDependentProgram
  let mut p := base
  if mode == 1 then
    p := {p with impls := p.impls.map fun d => if d.parameters.isEmpty then d else {d with logicalWitness := some witness}}
  if mode == 2 then p := {p with impls := p.impls.filter (fun d => d.name != "truth-u32" && d.name != "source-relation")}
  if mode == 3 then
    p := {p with impls := p.impls.map fun d => if d.parameters.isEmpty then d else {d with bounds := []}}
  if mode == 4 then
    p := {p with impls := p.impls.map fun d => if d.parameters.isEmpty then d else {d with logicalWitness := none}}
  if mode == 5 then p := {p with impls := p.impls ++ [p.impls[1]!]}
  if mode == 6 then
    p := {p with impls := p.impls.map fun d => if d.parameters.isEmpty then d else
      {d with bounds := [d.application],logicalWitness := some witness}}
  if mode == 7 then
    p := {p with impls := p.impls.map fun d => if d.parameters.isEmpty then d else {d with logicalWitness := some (.bound 0)}}
  if mode == 8 then
    p := {p with impls := p.impls.map fun d => {d with bounds := d.bounds ++ d.bounds}}
  return (p,mode == 0 || mode == 8 || mode == 9)

def generatedGenericChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (p,accept) := generatedGeneric seed
    (checkProgram p (some env)).isOk == accept

def generatedChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (p,accept) := generated seed
    (checkProgram p (some env)).isOk == accept

end Proverb.LogicalWitnessLitmus
