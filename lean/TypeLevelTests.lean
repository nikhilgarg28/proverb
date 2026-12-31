import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Exact

/- RFC 0159. Exercise the kernel independently of elaboration, including
closed uses of one declaration at several levels and uses under binders. -/
open Proverb.ProofKernel

private def requireOk (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private def kernelTests (env : Lean.Environment) : IO Unit := do
  let u := Univ.param 0
  let d : Definition := {
    name := "id", levelParams? := some 1
    type := .pi (.sort u) (.pi (.bound 0) (.bound 1))
    value := .lam (.sort u) (.lam (.bound 0) (.bound 0)) }
  let use (us : List Univ) := infer env [d] (.constant "id" us)
  for n in [1:10] do
    requireOk "id at a positive level" ((use [n]).toOption ==
      some (.pi (.sort n) (.pi (.bound 0) (.bound 1))))
  for us in [[], [1, 1], [0], [u]] do
    requireOk s!"bad application {us}" (use us).toOption.isNone
  requireOk "undeclared parameter" (admits env [] [{ d with levelParams? := none }]).toOption.isNone
  requireOk "max and successor" (check env {
    levelParams? := some 2, definitions := [d]
    term := .constant "id" [.max (.param 1) (.succ u)]
    type := .pi (.sort (.max (.succ u) (.param 1))) (.pi (.bound 0) (.bound 1)) }).toOption.isSome
  -- Generate equivalent open levels, then raise only the claimed level.
  let mut seed := 159
  for _ in [:24] do
    seed := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    let a := Univ.param (seed % 4)
    let b := Univ.param ((seed / 256) % 4)
    let l := Univ.max (.succ a) (.succ b)
    let r := Univ.succ (.max b a)
    let atLevel (v : Univ) : Request := {
      levelParams? := some 4, definitions := [d]
      term := .constant "id" [l]
      type := .pi (.sort v) (.pi (.bound 0) (.bound 1)) }
    requireOk s!"equivalent levels {seed}" (check env (atLevel r)).toOption.isSome
    requireOk s!"raised level {seed}" (check env (atLevel (.succ r))).toOption.isNone
    let .ok copy := Lean.fromJson? (α := Request) (Lean.toJson (atLevel r))
      | throw (IO.userError "symbolic level JSON")
    requireOk "round trip" (check env copy).toOption.isSome
  let box : Inductive := {
    name := "Box", params := 1, levelParams? := some 1
    type := .pi (.sort u) (.sort u), ctors := [{
      name := "Box.mk"
      type := .pi (.sort u) (.pi (.bound 0) (.app (.constant "Box" [u]) (.bound 1))) }] }
  requireOk "field above its type"
    (admits env [{ box with type := .pi (.sort u) (.sort 1) }] []).toOption.isNone
  requireOk "Prop motive" (infer env [] (.constant "Box.rec" [2, 0]) [box]).toOption.isSome
  requireOk "Prop parameter" (infer env [] (.constant "Box.rec" [0, 2]) [box]).toOption.isNone

open Proverb.CoreSpec.Kernel

private def coreTests (env : Lean.Environment) : IO Unit := do
  let recTy : Inductive := {
    name := "Rec", params := 0, type := .sort 2
    ctors := [{ name := "Rec.mk", type := .pi (.sort 1) (.constant "Rec" []) }] }
  let record : Ty := .logical (.ty (c "Rec")) .plain
  let p : Program := Proverb.CoreSpec.Kernel.Exact.withExactTypes { env, inductives := [recTy] }
  let q : TyParam := { name := "T", anyLevel := true }
  let small := { q with anyLevel := false }
  -- A parameter also brings a Layout at the target maximum size.
  let layout : Definition := {
    name := "Layout", type := .pi (.constant "Nat" []) (.sort 1)
    value := .lam (.constant "Nat" []) (.constant "Nat" []) }
  let underT := { p with scope := [q], definitions := [layout] }
  requireOk "independent levels" (underT.levelVars.length == 2)
  requireOk "open parameter" (levelsOk underT [] [q] [.param "T"])
  requireOk "open parameter used as ordinary" (!levelsOk underT [] [small] [.param "T"])
  let trait : TraitDecl := {
    name := "Corp", assocs := ["Stake"], markedAssocs := ["Stake"]
    markedParams := ["Self"], interface := c "True" }
  let family := { trait with params := ["Index"], interface := c "Family" [.param 0, .param 1] }
  let atRec := let own (T : KTm) := InterfaceArg.type T T T
    p.interfaceAt family (own (c "Rec")) [own (c "Nat")] [own (c "Nat")] []
  requireOk "interface receives marked models in order"
    (atRec == apps (c "Family" [2,1]) [c "Rec", c "Nat", c "Nat"])
  let vars (fixed : Bool) : List String :=
    let b : Bound := { trait := "Corp", bindings := if fixed then [("Stake", .bool)] else [] }
    { p with traits := [trait], scope := [{ q with bounds := [b] }, { q with name := "U" }] }.levelVars
  let direct := ["T", modelName "T", "U", modelName "U"]
  let stake := assocName "T" "Corp" "Stake"
  requireOk "type parameters before associated types" (vars false == direct ++ [stake, modelName stake])
  requireOk "fixed associated type" (vars true == direct)
  let wrap : StructDecl := { name := "Wrap", typeParams := [small], fields := [] }
  let arg : Ty := .named "Wrap" [record] [] []
  requireOk "unused field parameter" (!typeLevelsOk { p with structs := [wrap] } [] arg)
  requireOk "marked field parameter"
    (typeLevelsOk { p with structs := [{ wrap with typeParams := [q] }] } [] arg)
  let caller : Proverb.CoreSpec.FnSig KTm KTy := { params := [], ret := .owned .bool }
  let call : Proverb.CoreSpec.Stmt KTm KTy :=
    .var "r" .bool (.assign (.loc "r")
      (.call { callee := .fn "ignore", types := [record] } [] [] [] [])
      (.ret (.copy (.loc "r")) []))
  for (param, expected) in [(q, true), (small, false)] do
    let program := { p with
                     fns := [("ignore", { caller with typeParams := [param] }), ("caller", caller)]
                     bodies := [("caller", call)] }
    let .ok read := program.reread {} | throw (IO.userError "core JSON")
    match read.check with
    | .ok _ => requireOk "unused record argument accepted" expected
    | .error e => requireOk s!"unexpected rejection: {e}" (!expected && e.rule == "core.level.check")

def main : IO Unit := do
  let env ← initial
  kernelTests env
  coreTests env
