import Proverb.LogicalEnumElimination
open Proverb
private def c (n : String) : ProofKernel.Term := .constant n []
private def apps (f : ProofKernel.Term) (xs : List ProofKernel.Term) := xs.foldl .app f
private def get {α} : Except String α → IO α
  | .ok value => pure value
  | .error e => throw (IO.userError e)
private def eq (ty x y : ProofKernel.Term) := apps (.constant "Eq" [1]) [ty,x,y]
private def refl (ty x : ProofKernel.Term) := apps (.constant "Eq.refl" [1]) [ty,x]
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let variants := [[],[c "Nat"],[c "Nat",c "Bool"]]
  let model := EnumModel.payloadType variants
  let motive := ProofKernel.Term.lam model (c "Nat")
  let handlers : List ProofKernel.Term := [
    .nat "0", .lam (c "Nat") (.bound 0),
    .lam (c "Nat") (.lam (c "Bool") (.bound 1))]
  let branches := [([],.nat "0"),([.nat "7"],.nat "7"),([.nat "9",c "Bool.true"],.nat "9")]
  for ((values,expected),index) in branches.zipIdx do
    let payload ← get (EnumModel.payloadValue variants index values)
    let result ← get (LogicalEnumElimination.eliminate 1 variants motive handlers payload)
    let checked := ProofKernel.check env {term := refl (c "Nat") expected,type := eq (c "Nat") result expected}
    unless checked.isOk do throw (IO.userError s!"selected payload {index}: {repr checked}")
  let shifted := variants.map (·.map (RuntimeModel.shift 1))
  let abstractResult ← get (LogicalEnumElimination.eliminate 1 shifted (RuntimeModel.shift 1 motive)
    (handlers.map (RuntimeModel.shift 1)) (.bound 0))
  unless (ProofKernel.check env {term := .lam model abstractResult,type := .pi model (c "Nat")}).isOk do
    throw (IO.userError "arbitrary enum model must admit total elimination")
  unless !(LogicalEnumElimination.eliminate 1 variants motive handlers.tail (.nat "0")).isOk do
    throw (IO.userError "missing branch was accepted")
  let bad ← get (LogicalEnumElimination.eliminate 1 shifted (RuntimeModel.shift 1 motive)
    [c "Bool.true",handlers[1]!,handlers[2]!] (.bound 0))
  unless !(ProofKernel.check env {term := .lam model bad,type := .pi model (c "Nat")}).isOk do
    throw (IO.userError "wrong result model was accepted")
  let proofMotive := ProofKernel.Term.lam model
    (eq (RuntimeModel.shift 1 model) (.bound 0) (.bound 0))
  let proofHandlers ← variants.zipIdx |>.mapM fun (fields,index) => do
    let count := fields.length
    let scopedVariants := variants.map (·.map (RuntimeModel.shift count))
    let values := (List.range count).map fun i => ProofKernel.Term.bound (count-1-i)
    let value ← get (EnumModel.payloadValue scopedVariants index values)
    let domains := fields.zipIdx.map fun (field,i) => RuntimeModel.shift i field
    return domains.foldr ProofKernel.Term.lam
      (refl (RuntimeModel.shift count model) value)
  let proof ← get (LogicalEnumElimination.eliminate 0 shifted (RuntimeModel.shift 1 proofMotive)
    (proofHandlers.map (RuntimeModel.shift 1)) (.bound 0))
  unless (ProofKernel.check env {
    term := .lam model proof
    type := .pi model (eq (RuntimeModel.shift 1 model) (.bound 0) (.bound 0))}).isOk do
    throw (IO.userError "dependent proof motive lost its actual enum argument")
  -- Under A : Type and fallback : A, model arguments retain their binders.
  let genericVariants : List (List ProofKernel.Term) := [[],[.bound 1]]
  let genericModel := EnumModel.payloadType genericVariants
  let genericMotive := ProofKernel.Term.lam genericModel (.bound 2)
  let genericHandlers : List ProofKernel.Term := [.bound 0,.lam (.bound 1) (.bound 0)]
  let genericBody ← get (LogicalEnumElimination.eliminate 1
    (genericVariants.map (·.map (RuntimeModel.shift 1))) (RuntimeModel.shift 1 genericMotive)
    (genericHandlers.map (RuntimeModel.shift 1)) (.bound 0))
  let generic := ProofKernel.Term.lam (.sort 1) (.lam (.bound 0) (.lam genericModel genericBody))
  let genericType := ProofKernel.Term.pi (.sort 1) (.pi (.bound 0) (.pi genericModel (.bound 2)))
  unless (ProofKernel.check env {term := generic,type := genericType}).isOk do
    throw (IO.userError "generic logical payload elimination lost its type parameter")
  let p : Program := {enums := [{name := "Choice",variants := [("Empty",[]),("One",[.int 32]),("Many",[.int 32,.bool])]}]}
  let rootModel ← get (RuntimeModel.type p [] (.named "Choice"))
  let (tail,marker) := RuntimeModel.marker {name := "Choice"}
  let payload ← get (RuntimeModel.project [model] tail (.bound 0) 0)
  let rebuilt ← get (RuntimeModel.productValue [model] tail [payload] marker)
  unless (ProofKernel.check env {
    term := .lam rootModel (refl rootModel (.bound 0))
    type := .pi rootModel (eq rootModel (.bound 0) rebuilt)}).isOk do
    throw (IO.userError "nominal enum wrapper reconstruction lost the original value")
  -- Deterministic generated finite declarations vary arity, tags and payloads.
  -- These are candidate terms rechecked by Lean, not an elaboration theorem.
  for seed in List.range 32 do
    let count := seed % 5 + 1
    let generated := (List.range count).map fun i =>
      (List.range ((seed + i) % 4)).map fun j => if (i+j)%2 == 0 then c "Nat" else c "Bool"
    let generatedModel := EnumModel.payloadType generated
    let generatedMotive := ProofKernel.Term.lam generatedModel (c "Nat")
    let generatedHandlers := generated.zipIdx.map fun (fields,i) =>
      fields.foldr ProofKernel.Term.lam (.nat (toString (i+11)))
    for (fields,index) in generated.zipIdx do
      let values := fields.map fun ty => if ty == c "Nat" then ProofKernel.Term.nat (toString seed) else c "Bool.true"
      let selected ← get (EnumModel.payloadValue generated index values)
      let result ← get (LogicalEnumElimination.eliminate 1 generated generatedMotive generatedHandlers selected)
      let expected := ProofKernel.Term.nat (toString (index+11))
      unless (ProofKernel.check env {term := refl (c "Nat") expected,type := eq (c "Nat") result expected}).isOk do
        throw (IO.userError s!"generated enum case {seed}/{index} lost its tag")
      unless !(ProofKernel.check env {term := refl (c "Nat") expected,type := eq (c "Nat") result (.nat "0")}).isOk do
        throw (IO.userError "generated enum accepted a wrong result")
  IO.println "Logical enum elimination uses actual variants and payloads"
