import Proverb.Check
open Proverb
private def c (s : String) : ProofKernel.Term := .constant s []
private def apps (f : ProofKernel.Term) (xs : List ProofKernel.Term) : ProofKernel.Term :=
  xs.foldl ProofKernel.Term.app f
private def require (name : String) (test : Bool) : IO Unit :=
  unless test do throw (IO.userError name)
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let p : Program := {structs := [{name := "Pair",fields := [("n",.int 32),("b",.bool)],copy := true,plain := true}]}
  let .ok model := RuntimeModel.type p [] (.named "Pair") | throw (IO.userError "missing Pair model")
  let f : FnDecl := {
    name := "same",params := [{name := "x",ty := .named "Pair",mode := .val}],ret := .named "Pair"
    body := some (.ret (.move (.loc "x")) [])
    typedPostcondition := some {
      condition := .lam model (.lam model (apps (.constant "Eq" [1]) [model,.bound 0,.bound 1]))
      proof := .lam model (apps (.constant "Eq.refl" [1]) [model,.bound 0])}}
  require "aggregate identity checks against its actual runtime declaration" (checkProgram {p with fns := [f]} (some env)).isOk
  let .ok (shape,fields) := RuntimeModel.structModel p [] (.named "Pair")
    | throw (IO.userError "missing Pair shape")
  let (tail,marker) := RuntimeModel.marker shape.origin
  let .ok wanted := RuntimeModel.project fields tail (.bound 1) 0 | throw (IO.userError "missing field")
  let .ok actualField := RuntimeModel.project fields tail (.bound 0) 0 | throw (IO.userError "missing field")
  let readField : FnDecl := {
    name := "readField", params := [{name := "x", ty := .named "Pair", mode := .shr}], ret := .int 32
    body := some (blk [.hold "view" .shr (.field "x" "n"), .var "v" (.int 32),
      .assign (.loc "v") (.use (.copy (.loc "view"))), .release "view", .ret (.move (.loc "v")) []])
    typedPostcondition := some {
      condition := .lam model (.lam (c "Nat") (apps (.constant "Eq" [1]) [c "Nat",.bound 0,wanted]))
      proof := .lam model (apps (.constant "Eq.refl" [1]) [c "Nat",actualField])}}
  require "a shared hold reads its declared field projection" (checkProgram {p with fns := [readField]} (some env)).isOk
  let writeBody (replacement : Operand) := blk [
    .unpack "x", .hold "view" .mut (.field "x" "n"), .var "old" (.int 32),
    .assign (.loc "old") (.use (.move (.loc "view"))),
    .assign (.loc "view") (.use replacement), .release "view", .pack "x",
    .ret (.copy (.field "x" "n")) []]
  let writeField : FnDecl := {
    name := "writeField", params := [{name := "x", ty := .named "Pair", mode := .mut},
      {name := "v", ty := .int 32, mode := .val}], ret := .int 32
    body := some (writeBody (.copy (.loc "v")))
    typedPostcondition := some {
      condition := .lam model (.lam (c "Nat") (.lam model (.lam (c "Nat")
        (apps (.constant "Eq" [1]) [c "Nat",.bound 0,.bound 2]))))
      proof := .lam model (.lam (c "Nat") (apps (.constant "Eq.refl" [1]) [c "Nat",.bound 0]))}}
  let written := checkProgram {p with fns := [writeField]} (some env)
  require s!"release restores the latest field value: {repr written}" written.isOk
  let staleWrite := {writeField with body := some (writeBody (.copy (.loc "old")))}
  require "a restored old field cannot prove the newly claimed value"
    (!(checkProgram {p with fns := [staleWrite]} (some env)).isOk)
  let constructor (n : ProofKernel.Term) := RuntimeModel.productValue fields tail [n,c "Bool.true"] marker
  let .ok predicted := constructor (.bound 1) | throw (IO.userError "missing predicted constructor")
  let .ok actual := constructor (.bound 0) | throw (IO.userError "missing actual constructor")
  let maker : FnDecl := {
    name := "make",params := [{name := "n",ty := .int 32,mode := .val}],ret := .named "Pair"
    body := some (blk [.var "result" (.named "Pair"),
      .assign (.loc "result") (.struct "Pair" [("n",.copy (.loc "n")),("b",.bool true)]),
      .ret (.move (.loc "result")) []])
    typedPostcondition := some {
      condition := .lam (c "Nat") (.lam model (apps (.constant "Eq" [1]) [model,.bound 0,predicted]))
      proof := .lam (c "Nat") (apps (.constant "Eq.refl" [1]) [model,actual])}}
  let makerResult := checkProgram {p with fns := [maker]} (some env)
  require s!"constructor facts use actual declared fields: {repr makerResult}" makerResult.isOk
  let changed := {maker with body := some (blk [.var "result" (.named "Pair"),
    .assign (.loc "result") (.struct "Pair" [("n",.nat 0),("b",.bool true)]),
    .ret (.move (.loc "result")) []])}
  require "a constructed value cannot hide a changed field" (!(checkProgram {p with fns := [changed]} (some env)).isOk)
  let .ok predictedField := RuntimeModel.project fields tail (.bound 1) 0 | throw (IO.userError "missing predicted projection")
  let .ok actualField := RuntimeModel.project fields tail (.bound 0) 0 | throw (IO.userError "missing actual projection")
  let getter : FnDecl := {
    name := "get",params := [{name := "x",ty := .named "Pair",mode := .val}],ret := .int 32
    body := some (.ret (.copy (.field "x" "n")) [])
    typedPostcondition := some {
      condition := .lam model (.lam (c "Nat") (apps (.constant "Eq" [1]) [c "Nat",.bound 0,predictedField]))
      proof := .lam model (apps (.constant "Eq.refl" [1]) [c "Nat",actualField])}}
  require "field returns use the actual parent model" (checkProgram {p with fns := [getter]} (some env)).isOk
  let stale := {p with structs := [{name := "Pair",fields := [("n",.bool),("b",.bool)],copy := true,plain := true}],fns := [f]}
  require "a certificate cannot hide a changed physical field model" (!(checkProgram stale (some env)).isOk)
  let wrongName := {p with structs := [{name := "Pair",modelOrigin := some {name := "Different"},fields := [("n",.int 32),("b",.bool)],copy := true,plain := true}],fns := [f]}
  require "a certificate cannot retarget its nominal identity" (!(checkProgram wrongName (some env)).isOk)
  let malformed := {p with structs := [{name := "Pair",modelOrigin := some {name := "Pair",arguments := [c "True"]},fields := []}]}
  require "unused model metadata still checks" (!(checkProgram malformed (some env)).isOk)
  IO.println "runtime core models: actual aggregate identity, changed fields/names and unused malformed metadata passed"
