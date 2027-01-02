import Proverb.CoreSpec.KernelLitmus
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Instances
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
def T : KTm := c "Bool.true"
def nat : KTy := .ty (c "Nat")
def tag (k : KTm) : Ty := .named "Tag" [] [k] []
def yes : S := .ret (.const (.bool true)) []
def plain (name : String) (f : TraitCase → TraitCase) : TraitCase := f { name, sig := { ret := .owned .bool }, body := yes, expect := "?" }
def hold (f : StructDecl → StructDecl) : TraitCase → TraitCase := fun t => { t with structs := [f { name := "Hold", fields := [("b", .bool)] }] }
def loose : TraitDecl := { name := "Loose", interface := .lam (.sort 1) boolTy }
def li : Impl := { name := "loose_bool", ty := .bool, trait := "Loose", witness := T }
def fnCase (sig : Sig) (body : S) : TraitCase → TraitCase := fun t =>
  { t with fns := [("pair_get", pairGetSig), ("f", sig)], bodies := [("pair_get", pairGetBody), ("f", body)] }
def cases' : List TraitCase :=
  [ plain "struct: type parameter twice" (hold fun d => { d with typeParams := [{ name := "A" }, { name := "A" }] }),
    plain "struct: index twice" (hold fun d => { d with indices := [("n", nat), ("n", nat)] }),
    plain "struct: index named as the type parameter" (hold fun d => { d with typeParams := [{ name := "A" }], indices := [("A", nat)] }),
    plain "struct: field twice" (hold fun d => { d with fields := [("b", .bool), ("b", .bool)] }),
    plain "struct: field named as an index" (hold fun d => { d with indices := [("b", nat)] }),
    plain "struct: model names an undeclared variable" (hold fun d => { d with model := some (v "Z") }),
    plain "struct: proofs names no field" (hold fun d => { d with proofs := ["zz"] }),
    plain "enum: variant twice" fun t => { t with enums := [{ name := "Hold", variants := [("A", []), ("A", [.bool])] }] },
    plain "enum: type parameter twice" fun t => { t with enums := [{ name := "Hold", typeParams := [{ name := "A" }, { name := "A" }], variants := [("A", [])] }] },
    plain "enum: model names an undeclared variable" fun t => { t with enums := [{ name := "Hold", variants := [("A", [])], model := some (v "Z") }] },
    plain "trait: interface names an undeclared variable" fun t => { t with traits := [{ loose with interface := .lam (.sort 1) (v "Z") }] },
    plain "trait twice" fun t => { t with traits := [loose, loose] },
    plain "trait: associated type twice" fun t => { t with traits := [{ loose with interface := .lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) boolTy)), assocs := ["A", "A"] }] },
    plain "trait: parameter named Self" fun t => { t with traits := [{ loose with interface := .lam (.sort 1) (.lam (.sort 1) boolTy), params := ["Self"] }] },
    plain "trait: index twice" fun t => { t with traits := [{ loose with indices := [("n", nat), ("n", nat)] }] },
    plain "trait: member twice" fun t => { t with traits := [{ loose with members := [("m", { ret := .owned .bool }), ("m", { ret := .owned .bool })] }] },
    plain "impl name twice" fun t => { t with traits := [loose], impls := [flagImpl, li, { li with ty := pair }] },
    plain "impl: type parameter twice" fun t => { t with traits := [loose], impls := [flagImpl, { li with ty := .tuple [.param "A", .param "A"], typeParams := [{ name := "A" }, { name := "A" }] }] },
    plain "impl: index named as the type parameter" fun t => { t with traits := [loose], impls := [flagImpl, { li with ty := .tuple [.param "k", tag (v "k")], typeParams := [{ name := "k" }], indices := [("k", nat)] }] },
    plain "impl: associated type given twice" fun t => { t with impls := [{ flagImpl with assocTys := [("Out", .bool), ("Out", u8)] }] },
    plain "impl: witness names an undeclared variable" fun t => { t with traits := [loose], impls := [flagImpl, { li with witness := v "Z" }] },
    plain "signature: closed names nothing" (fnCase { closed := ["z"], ret := .owned .bool } (.letE "z" (.ty boolTy) T yes)),
    plain "signature: closed names a parameter" (fnCase { closed := ["x"], params := [("x", .val, .bool)], ret := .owned .bool } yes),
    plain "body: a local has a static's name" fun t => { t with statics := [{ name := "ST", ty := .bool, init := .const (.bool true) }], sig := { ret := .owned .bool }, body := .letE "ST" (.ty boolTy) T yes },
    plain "body: a name used again after its end" (fnCase { ret := .owned .bool } (.var "x" .bool (.assign (loc "x") (.use (.const (.bool true))) (.endE "x" (.var "x" .bool (.assign (loc "x") (.use (.const (.bool false))) (.ret (.copy (loc "x")) []))))))),
    plain "body: a join named as the one around it" (fnCase { ret := .owned .bool } (.join "j" [] [] (.join "j" [] [] (.jump "j" []) yes) yes)) ]
def main : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let P := withDecls base
  for t in cases' do
    let Q := traitProgram P t
    IO.println (match Q.check with
      | .ok _ => s!"PROBE {t.name}: ok"
      | .error e => s!"PROBE {t.name}: {e}")
