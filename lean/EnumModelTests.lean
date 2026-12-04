import Proverb.RuntimeModel
open Proverb
private def c (name : String) : ProofKernel.Term := .constant name []
private def apps (f : ProofKernel.Term) (xs : List ProofKernel.Term) : ProofKernel.Term := xs.foldl .app f
private def get {α} : Except String α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError e)
private def require (name : String) (value : Bool) : IO Unit :=
  unless value do throw (IO.userError name)

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let variants := [[],[c "Nat"],[c "Nat",c "Bool"]]
  let model := EnumModel.payloadType variants
  require "finite payload model is a type" (ProofKernel.check env {term := model,type := .sort 1}).isOk
  let none ← get (EnumModel.payloadValue variants 0 [])
  let one ← get (EnumModel.payloadValue variants 1 [.nat "7"])
  let same ← get (EnumModel.payloadValue variants 1 [.nat "7"])
  let other ← get (EnumModel.payloadValue variants 1 [.nat "8"])
  let many ← get (EnumModel.payloadValue variants 2 [.nat "7",c "Bool.true"])
  for value in [none,one,many] do
    require "each variant constructor checks" (ProofKernel.check env {term := value,type := model}).isOk
  for (value,accepted) in [(same,true),(none,false),(other,false),(many,false)] do
    require "tag and payload are both retained" ((ProofKernel.check env {
      term := apps (.constant "Eq.refl" [1]) [model,one]
      type := apps (.constant "Eq" [1]) [model,one,value]}).isOk == accepted)
  require "empty enum has a model type" (ProofKernel.check env {term := EnumModel.payloadType [],type := .sort 1}).isOk
  require "empty enum has no constructor" (!(EnumModel.payloadValue [] 0 []).isOk)
  require "variant index must be in the declaration" (!(EnumModel.payloadValue variants 3 []).isOk)
  require "constructor arity must match" (!(EnumModel.payloadValue variants 1 []).isOk)
  let malformed ← get (EnumModel.payloadValue variants 1 [c "Bool.true"])
  require "constructor fields require their actual model type" (!(ProofKernel.check env {term := malformed,type := model}).isOk)
  let abstract := EnumModel.payloadType [[.bound 0],[]]
  require "abstract payload types keep binder scope" (ProofKernel.check env {
    term := .lam (.sort 1) abstract,type := .pi (.sort 1) (.sort 1)}).isOk
  let declaration : EnumDecl := {name := "Choice",variants := [("Empty",[]),("One",[.int 32]),("Other",[.int 32])]}
  let p : Program := {
    enums := [declaration]
    structs := [{name := "Record",fields := [("n",.int 32)]}]
    genericEnums := [{parameters := [{name := "T"}],definition := {name := "Box",variants := [("Value",[.param "T"])]}}]}
  let nominal ← get (RuntimeModel.type p [] (.named "Choice"))
  let one ← get (RuntimeModel.variantValue p [] (.named "Choice") "One" [.nat "7"])
  let other ← get (RuntimeModel.variantValue p [] (.named "Choice") "Other" [.nat "7"])
  require "actual enum declarations determine constructor models" (ProofKernel.check env {term := one,type := nominal}).isOk
  require "equal payload types and values do not identify variants" (!(ProofKernel.check env {
    term := apps (.constant "Eq.refl" [1]) [nominal,one]
    type := apps (.constant "Eq" [1]) [nominal,one,other]}).isOk)
  let renamed := {p with enums := [{declaration with name := "Different"}]}
  let different ← get (RuntimeModel.type renamed [] (.named "Different"))
  require "equal enum layouts do not identify declarations" (!(ProofKernel.check env {term := one,type := different}).isOk)
  let phantom : Program := {genericEnums := [{
    parameters := [{name := "T"}]
    definition := {name := "Phantom",variants := [("Only",[])]}}]}
  let phantomNat ← get (RuntimeModel.type phantom [] (.apply "Phantom" [.int 32] []))
  let phantomBool ← get (RuntimeModel.type phantom [] (.apply "Phantom" [.bool] []))
  let phantomValue ← get (RuntimeModel.variantValue phantom [] (.apply "Phantom" [.int 32] []) "Only" [])
  require "phantom enum constructor has its instantiated model" (ProofKernel.check env {term := phantomValue,type := phantomNat}).isOk
  require "phantom model arguments remain distinct" (!(ProofKernel.check env {term := phantomValue,type := phantomBool}).isOk)
  let nested ← get (RuntimeModel.type p [] (.apply "Box" [.apply "Box" [.named "Record"] []] []))
  require "finite nesting through enum and struct models" (ProofKernel.check env {term := nested,type := .sort 1}).isOk
  let genericModel ← get (RuntimeModel.type p [("T",.bound 1)] (.apply "Box" [.param "T"] []))
  let genericValue ← get (RuntimeModel.variantValue p [("T",.bound 1)] (.apply "Box" [.param "T"] []) "Value" [.bound 0])
  require "abstract enum payload values retain model binder scope" (ProofKernel.check env {
    term := .lam (.sort 1) (.lam (.bound 0) genericValue)
    type := .pi (.sort 1) (.pi (.bound 0) genericModel)}).isOk
  let lowered : EnumDecl := {name := "$layout",modelOrigin := some {name := "Box",arguments := [c "Int"]},variants := [("Value",[.sint 128])]}
  let physical := {p with enums := lowered::p.enums}
  let original ← get (RuntimeModel.variantValue p [] (.apply "Box" [.sint 128] []) "Value" [.app (c "Int.ofNat") (.nat "7")])
  let layoutModel ← get (RuntimeModel.type physical [] (.named "$layout"))
  require "enum physical renaming retains the original model" (ProofKernel.check env {term := original,type := layoutModel}).isOk
  require "retained enum model metadata is checked" (RuntimeModel.validate env physical).isOk
  for argument in [ProofKernel.Term.nat "0",.bound 0,c "False"] do
    let malformed := {physical with enums := [{lowered with modelOrigin := some {name := "Box",arguments := [argument]}}]}
    require "unused enum model arguments must be closed types" (!(RuntimeModel.validate env malformed).isOk)
  let recursive : Program := {enums := [{name := "Loop",variants := [("Next",[.named "Loop"])]}]}
  require "recursive payloads fail closed without a depth limit" (!(RuntimeModel.type recursive [] (.named "Loop")).isOk)
  IO.println "enum payload models: variants, fields, empty and generic types passed"
