import Proverb.RuntimeModel
open Proverb
private def c (name : String) : ProofKernel.Term := .constant name []
private def apps (f : ProofKernel.Term) (xs : List ProofKernel.Term) : ProofKernel.Term :=
  xs.foldl ProofKernel.Term.app f
private def require (name : String) (test : Bool) : IO Unit :=
  unless test do throw (IO.userError name)
private def get {α} : Except String α → IO α
  | .ok a => pure a
  | .error error => throw (IO.userError error)
private def equalTypes (env : Lean.Environment) (a b : ProofKernel.Term) : Bool :=
  (ProofKernel.check env {
    term := apps (.constant "Eq.refl" [2]) [.sort 1,a]
    type := apps (.constant "Eq" [2]) [.sort 1,a,b]}).isOk
private def program : Program := {
  structs := [
    {name := "Pair",fields := [("left",.int 32),("right",.bool)]},
    {name := "Other",fields := [("left",.int 32),("right",.bool)]},
    {name := "Empty",fields := []}]
  genericStructs := [
    {parameters := [{name := "T"}],definition := {name := "Wrap",fields := [("value",.param "T")]}},
    {parameters := [{name := "T"}],definition := {name := "Phantom",fields := []}}]}

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let pair ← get (RuntimeModel.type program [] (.named "Pair"))
  require "aggregate model stays in Type" (ProofKernel.check env {term := pair,type := .sort 1}).isOk
  let (shape,fields) ← get (RuntimeModel.structModel program [] (.named "Pair"))
  let (tail,marker) := RuntimeModel.marker shape.origin
  let value ← get (RuntimeModel.productValue fields tail [.nat "7",c "Bool.true"] marker)
  require "constructor checks against the derived model" (ProofKernel.check env {term := value,type := pair}).isOk
  let field ← get (RuntimeModel.project fields tail value 0)
  require "projection retains the actual field value" (ProofKernel.check env {
    term := apps (.constant "Eq.refl" [1]) [c "Nat",.nat "7"]
    type := apps (.constant "Eq" [1]) [c "Nat",field,.nat "7"]}).isOk
  let observed ← get (RuntimeModel.project fields tail (.bound 0) 0)
  let observer := ProofKernel.Term.lam pair observed
  require "an explicit model parameter supports a checked field observer" (ProofKernel.check env {
    term := observer,type := .pi pair (c "Nat")}).isOk
  for (expected,verdict) in [("7",true),("8",false)] do
    require "observer application preserves the selected field" ((ProofKernel.check env {
      term := apps (.constant "Eq.refl" [1]) [c "Nat",.nat expected]
      type := apps (.constant "Eq" [1]) [c "Nat",.app observer value,.nat expected]}).isOk == verdict)
  let (outer,outerFields) ← get (RuntimeModel.structModel program [] (.apply "Wrap" [.named "Pair"] []))
  let (outerTail,outerMarker) := RuntimeModel.marker outer.origin
  let outerValue ← get (RuntimeModel.productValue outerFields outerTail [value] outerMarker)
  let inner ← get (RuntimeModel.project outerFields outerTail outerValue 0)
  let nestedField ← get (RuntimeModel.project fields tail inner 0)
  require "nested field observations use the declared model at each level" (ProofKernel.check env {
    term := apps (.constant "Eq.refl" [1]) [c "Nat",.nat "7"]
    type := apps (.constant "Eq" [1]) [c "Nat",nestedField,.nat "7"]}).isOk
  let inferred ← get (RuntimeModel.captured env [] [pair] [] (.named "Pair") (some (.bound 0)))
  require "source-point inference preserves the actual aggregate model" (equalTypes env inferred pair)
  require "source-point inference checks the supplied value and telescope"
    (!(RuntimeModel.captured env [] [pair] [] (.named "Pair") (some (.bound 1))).isOk)
  require "source-point inference cannot turn a proof into an aggregate"
    (!(RuntimeModel.captured env [] [] [] (.named "Pair") (some (c "True.intro"))).isOk)
  let other ← get (RuntimeModel.type program [] (.named "Other"))
  require "equal field layouts do not identify declarations" (!equalTypes env pair other)
  require "constructor cannot change nominal model" (!(ProofKernel.check env {term := value,type := other}).isOk)
  let nested := Ty.apply "Wrap" [.apply "Wrap" [.sint 128] []] []
  let nestedModel ← get (RuntimeModel.type program [] nested)
  require "finite nested instantiations are allowed" (ProofKernel.check env {term := nestedModel,type := .sort 1}).isOk
  let phantomNat ← get (RuntimeModel.type program [] (.apply "Phantom" [.int 32] []))
  let phantomBool ← get (RuntimeModel.type program [] (.apply "Phantom" [.bool] []))
  require "unused model arguments retain their types" (!equalTypes env phantomNat phantomBool)
  let (abstractShape,abstractFields) ← get (RuntimeModel.structModel program [("T",.bound 1)] (.apply "Wrap" [.param "T"] []))
  let (abstractTail,abstractMarker) := RuntimeModel.marker abstractShape.origin
  let abstractValue ← get (RuntimeModel.productValue abstractFields abstractTail [.bound 0] abstractMarker)
  let abstractModel ← get (RuntimeModel.type program [("T",.bound 1)] (.apply "Wrap" [.param "T"] []))
  require "model binders shift through fields and phantom marker domains" (ProofKernel.check env {
    term := .lam (.sort 1) (.lam (.bound 0) abstractValue)
    type := .pi (.sort 1) (.pi (.bound 0) abstractModel)}).isOk
  let wrap ← get (RuntimeModel.type program [] (.apply "Wrap" [.sint 128] []))
  let lowered : StructDecl := {
    name := "$layout",modelOrigin := some {name := "Wrap",arguments := [c "Int"]}
    fields := [("value",.sint 128)]}
  let loweredProgram := {program with structs := lowered :: program.structs}
  require "retained origin metadata checks" (RuntimeModel.validate env loweredProgram).isOk
  let loweredModel ← get (RuntimeModel.type loweredProgram [] (.named "$layout"))
  require "physical renaming preserves the logical model" (equalTypes env wrap loweredModel)
  let forgotten := {loweredProgram with structs := [{lowered with modelOrigin := none}]}
  require "dropping origin metadata changes the model"
    (!equalTypes env wrap (← get (RuntimeModel.type forgotten [] (.named "$layout"))))
  let wrong := {loweredProgram with structs := [{lowered with fields := [("value",.bool)]}]}
  require "origin metadata cannot hide a different physical field model"
    (!equalTypes env wrap (← get (RuntimeModel.type wrong [] (.named "$layout"))))
  for argument in [ProofKernel.Term.nat "0",.bound 0,c "False"] do
    let invalid := {program with structs := [{lowered with
      modelOrigin := some {name := "Wrap",arguments := [argument]}}]}
    require "even unused model arguments must be closed types" (!(RuntimeModel.validate env invalid).isOk)
  let growing : Program := {genericStructs := [{parameters := [{name := "T"}],definition := {
    name := "Grow",fields := [("child",.apply "Grow" [.apply "Wrap" [.param "T"] []] [])]}}]}
  require "type-growing aggregate recursion fails closed without a depth limit"
    (!(RuntimeModel.type growing [] (.apply "Grow" [.int 32] [])).isOk)
  IO.println "runtime models: nominal products, projections, retained origins, nested/phantom arguments and malformed controls passed"
