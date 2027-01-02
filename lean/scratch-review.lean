import Proverb.CoreSpec.KernelLitmus
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Instances
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
def T : KTm := c "Bool.true"
def F : KTm := c "Bool.false"
def b : KTy := .ty boolTy
def yes : S := .ret (.const (.bool true)) []
def ty1 : KTy := .ty (.sort 1)
/-- `x` read as a `Nat`'s model. With no `A::model_of` it is `x`. -/
def sh (A : KTm) : KTy := .ty (.shapeTy (.scalar A))
def rd (x : KTm) : KTm := .model x (c "Nat")
def badSig : Sig := { generic := [("A", ty1), ("x", sh (v "A")), ("y", .ty (v "A"))], ret := .owned .bool, gives := [("pf", .ty (eq (v "A") (rd (v "x")) (v "y")))] }
def badBody (n : String) : S := .letE n (.ty (.pi (v "A") (v "A"))) (.lam (v "A") (v "y")) (.ret (.const (.bool false)) [.term (refl (v "A") (v "y"))])
def mainBody (X : KTm := F) : S := .letE "k0" (sh boolTy) X (.var "r" .bool (.assign (loc "r") (.call { callee := .fn "bad", indices := [boolTy, v "k0", T] } [] [] ["q"] []) (.ret (.copy (loc "r")) [.term (v "q")])))
def claimFT : KTy := .ty (eq boolTy F T)
def attack (name n : String) : TraitCase :=
  { name, expect := "?", impls := [flagImpl], fns := [("pair_get", pairGetSig), ("bad", badSig)], bodies := [("pair_get", pairGetBody), ("bad", badBody n)]
    sig := { ret := .owned .bool, gives := [("pf", claimFT)] }, body := mainBody }

def attackAt (name : String) : TraitCase :=
  let t := attack name "A::model_of"
  { t with body := .letE "A" ty1 boolTy (.letE "A::model_of" (.ty (.pi boolTy boolTy)) (.lam boolTy F) mainBody) }
/-- One body: a local type `A`, and a struct built before the reader and opened after it. -/
def pfS (i : KTm) : Ty := .named "Pf" [] [i] []
def pfD : StructDecl := { name := "Pf", indices := [("i", .ty boolTy)], fields := [("b", .bool), ("pf", .logical (.ty (eq boolTy (v "i") F)) .plain)], proofs := ["pf"] }
def one (name n : String) : TraitCase :=
  { name, expect := "?", impls := [flagImpl], structs := [pfD], fns := [("pair_get", pairGetSig)], bodies := [("pair_get", pairGetBody)]
    sig := { ret := .owned .bool, gives := [("pf", .ty (eq boolTy T F))] }
    body := .letE "A" ty1 boolTy (.letE "x" (sh (v "A")) F
      (.var "s" (pfS (rd (v "x"))) (.assign (loc "s") (.struct (pfS (rd (v "x"))) [("b", .const (.bool true))] [("pf", refl boolTy F)])
      (.letE n (.ty (.pi boolTy boolTy)) (.lam boolTy T)
        (.unpack (loc "s") (.bind "q" (.field (loc "s") "pf") (.ret (.const (.bool false)) [.term (v "q")]))))))) }
/-- The same, but the struct comes from a call, so its value is not known. -/
def mkSig : Sig := { generic := [("i", .ty boolTy), ("h", .ty (eq boolTy (v "i") F))], ret := .owned (pfS (v "i")) }
def mkBody : S := .var "s" (pfS (v "i")) (.assign (loc "s") (.struct (pfS (v "i")) [("b", .const (.bool true))] [("pf", v "h")]) (.ret (.move (loc "s")) []))
def oneCall (name n : String) : TraitCase :=
  { one name n with
    fns := [("pair_get", pairGetSig), ("mk", mkSig)], bodies := [("pair_get", pairGetBody), ("mk", mkBody)]
    body := .letE "A" ty1 boolTy (.letE "x" (sh (v "A")) F
      (.var "s" (pfS (rd (v "x"))) (.assign (loc "s") (.call { callee := .fn "mk", indices := [rd (v "x"), refl boolTy F] } [] [] [] [])
      (.letE n (.ty (.pi boolTy boolTy)) (.lam boolTy T)
        (.unpack (loc "s") (.bind "q" (.field (loc "s") "pf") (.ret (.const (.bool false)) [.term (v "q")]))))))) }
/-- A caller's value named as what belongs to a member's own type parameter. -/
def pfT (i : KTm) : Ty := .named "Pt" [] [i] []
def ptD : StructDecl := { name := "Pt", indices := [("i", .ty boolTy)], fields := [("b", .bool), ("pf", .logical (.ty (eq boolTy (v "i") T)) .plain)], proofs := ["pf"] }
def claimT (k : KTm) : KTy := .ty (eq boolTy k T)
def proveSig (x : Ty) (k : KTm) (g : List (String × KTy)) : Sig := { typeParams := [{ name := "U", bounds := ["Flag"] }], generic := g, params := [("x", .val, x)], ret := .owned .bool, gives := [("pf", claimT k)] }
def taggedT : TraitDecl := { name := "Tagged", interface := .lam (.sort 1) boolTy, indices := [("k", .ty boolTy)], members := [("prove", proveSig (.param "Self") (v "k") [])] }
def finish (x : String) : S := .unpack (loc x) (.bind "q" (.field (loc x) "pf") (.ret (.const (.bool false)) [.term (v "q")]))
def member (name n : String) (claim : KTm) : TraitCase :=
  { name, expect := "?", traits := [taggedT], structs := [ptD]
    impls := [{ flagImpl with witness := F }, { name := "tagged_pt", ty := pfT (v "k"), trait := "Tagged", indices := [("k", .ty boolTy)], witness := T, traitIndices := [v "k"], members := [("prove", "pt_prove")] }]
    fns := [("pair_get", pairGetSig), ("pt_prove", proveSig (pfT (v "k")) (v "k") [("k", .ty boolTy)])]
    bodies := [("pair_get", pairGetBody), ("pt_prove", finish "x")]
    sig := { ret := .owned .bool, gives := [("pf", .ty (eq boolTy claim T))] }
    body := .letE n (.ty boolTy) T (.var "x" (pfT (v n)) (.assign (loc "x") (.struct (pfT (v n)) [("b", .const (.bool true))] [("pf", refl boolTy T)])
      (.var "r" .bool (.assign (loc "r") (.call { callee := .member "Tagged" [pfT (v n)] "prove" [v n], types := [pair], evidence := [.impl "tagged_pt" [] [v n] [], flagEv pair] } [.val (.move (loc "x"))] [] ["q"] []) (.ret (.copy (loc "r")) [.term (v "q")]))))) }
/-- A struct with a type parameter `U` whose dictionary it names, at an index named `U::Flag` by the caller. -/
def boxD : StructDecl := { name := "Bx", typeParams := [{ name := "U", bounds := ["Flag"] }], indices := [("i", .ty boolTy)], fields := [("b", .bool), ("pf", .logical (.ty (eq boolTy (v "i") (v "U::Flag"))) .plain)], proofs := ["pf"] }
def bx (i : KTm) : Ty := .named "Bx" [pair] [i] [flagEv pair]
def strct (name n : String) (value : KTm) : TraitCase :=
  { name, expect := "?", structs := [boxD], impls := [{ flagImpl with witness := F }], fns := [("pair_get", pairGetSig)], bodies := [("pair_get", pairGetBody)]
    sig := { ret := .owned .bool, gives := [("pf", .ty (eq boolTy T F))] }
    body := .letE n (.ty boolTy) value (.var "s" (bx (v n)) (.assign (loc "s") (.struct (bx (v n)) [("b", .const (.bool true))] [("pf", refl boolTy F)])
      (.unpack (loc "s") (.bind "q" (.field (loc "s") "pf") (.ret (.const (.bool false)) [.term (v "q")]))))) }
/-- A function generic over `U` takes the caller's `U::Flag` as an index. -/
def viaFn (name n : String) (value : KTm) : TraitCase :=
  { name, expect := "?", impls := [{ flagImpl with witness := F }]
    fns := [("pair_get", pairGetSig), ("same", { typeParams := [{ name := "U", bounds := ["Flag"] }], generic := [("i", .ty boolTy), ("h", .ty (eq boolTy (v "i") (v "U::Flag")))], ret := .owned .bool, gives := [("pf", .ty (eq boolTy (v "i") (v "U::Flag")))] })]
    bodies := [("pair_get", pairGetBody), ("same", .ret (.const (.bool true)) [.term (v "h")])]
    sig := { ret := .owned .bool, gives := [("pf", .ty (eq boolTy T F))] }
    body := .letE n (.ty boolTy) value (.var "r" .bool (.assign (loc "r") (.call { callee := .fn "same", types := [pair], evidence := [flagEv pair], indices := [v n, refl boolTy F] } [] [] ["q"] []) (.ret (.copy (loc "r")) [.term (v "q")]))) }
/-- What the two checkers say of an `open` with more names than binders, or of no trait value. -/
def anyFlag : Ty := .any [([("Flag", [], [])], {})] [] (.param (anyBinder 0 0))
def opens (name : String) (T' : Ty) (ns ls : List String) (rest : S := yes) : TraitCase :=
  { name, expect := "?", impls := [flagImpl], fns := [("pair_get", pairGetSig), ("f", { params := [("x", .shr, T')], ret := .owned .bool })]
    bodies := [("pair_get", pairGetBody), ("f", .openAny (loc "x") T' ns ls rest)], sig := { ret := .owned .bool }, body := yes }
/-- All in `main`: a local type `A`, a proof made before the reader and read after it. -/
def cases' : List TraitCase :=
  [ attack "ATTACK A::model_of" "A::model_of", attack "control A::other" "A::other", attack "control B::model_of" "B::model_of", attack "control plain name" "k",
    one "ATTACK one body, A::model_of" "A::model_of", one "control one body, A::other" "A::other",
    member "member, control plain, right claim" "w" T, member "member, control plain, wrong claim" "w" F,
    member "member, U::Flag, right claim" "U::Flag" T, member "ATTACK member, U::Flag, wrong claim" "U::Flag" F,
    strct "struct, control value F" "w" F, strct "ATTACK struct U::Flag, value T" "U::Flag" T,
    viaFn "fn, control value F" "w" F, viaFn "ATTACK fn U::Flag, value T" "U::Flag" T,
    opens "open, right" anyFlag ["S"] [], opens "open, one name too many, spelled T::x" anyFlag ["S", "T::x"] [],
    opens "open, one name too many, spelled final x" anyFlag ["S", "final x"] [],
    opens "open of a bool, name T::x" .bool ["T::x"] [],
    opens "open of a bool, value named S in it" .bool ["S"] [] (.letE "S" (.ty boolTy) T yes),
    opens "open, value named S::Flag" anyFlag ["S"] [] (.letE "S::Flag" (.ty boolTy) T yes),
    opens "open, logical name T::x too many" anyFlag ["S"] ["T::x"],
    attackAt "ATTACK A::model_of, a caller that binds it too",
    oneCall "ATTACK one body, opaque value, A::model_of" "A::model_of", oneCall "control one body, opaque value, A::other" "A::other" ]
def main (_args : List String) : IO Unit := do
  IO.FS.createDirAll "../scratch-core"
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let P := withDecls base
  let prelude := base.exported
  let mut i := 0
  for t in cases' do
    let Q := traitProgram P t
    i := i + 1
    let r := Q.check
    match fixture prelude t.name Q r with
      | .ok f => IO.FS.writeFile s!"../scratch-core/{if i < 10 then "0" else ""}{i}.json" ((Lean.toJson f).compress ++ "\n")
      | .error e => IO.println s!"export: {e}"
    IO.println (match r with
      | .ok _ => s!"{i} {t.name}: ok"
      | .error e => s!"{i} {t.name}: {e}")
