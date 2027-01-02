import Proverb.CoreSpec.KernelLitmus
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Instances
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
def T : KTm := c "Bool.true"
def F : KTm := c "Bool.false"
def kBool : KTy := .ty boolTy
def isTrue (x : KTm) : KTy := .ty (eq boolTy x T)
def yes : S := .ret (.const (.bool true)) []
def no_ (q : KTm) : S := .ret (.const (.bool false)) [.term q]
def lem (A : KTy) : Sig := { ret := .owned .bool, gives := [("pf", A)] }
def own (a h : KTm) : Ty := .named "Own" [] [a, h] []
def ownD : StructDecl := { name := "Own", indices := [("i", kBool), ("h", isTrue (v "i"))], fields := [("b", .bool)], proofIndices := ["h"] }
def rT := refl boolTy T
def loose (A : KTm) : TraitDecl := { name := "Loose", interface := .lam (.sort 1) A }
def ownI : Impl := { name := "loose_own", ty := own (v "Z") (v "h"), trait := "Loose", indices := [("Z", kBool), ("h", isTrue (v "Z"))], witness := v "h" }
def ev : Ev := .impl "loose_own" [] [T, rT] []
/-- call f<Own<true,_>>(false) -/
def main1 : S := .var "s" .bool (.assign (loc "s")
  (.call { callee := .fn "f", types := [own T rT], indices := [F], evidence := [ev] } [] [] ["q"] []) (no_ (v "q")))
def f1 : Sig := { lem (isTrue (v "Z")) with typeParams := [{ name := "T", bounds := ["Loose"] }], generic := [("Z", kBool)] }
def iface (name : String) (A : KTm) : TraitCase :=
  { name, structs := [ownD], traits := [loose A], impls := [flagImpl, ownI], sig := lem (isTrue F),
    fns := [("pair_get", pairGetSig), ("f", f1)], bodies := [("pair_get", pairGetBody), ("f", .ret (.const (.bool true)) [.term (v "T::Loose")])],
    body := main1, expect := "?" }
-- each part alone
def parts : TraitCase := { iface "interface: the trait and impl alone" (eq boolTy (v "Z") T) with sig := { ret := .owned .bool }, body := yes, fns := [("pair_get", pairGetSig)], bodies := [("pair_get", pairGetBody)] }
def parts2 : TraitCase := { iface "interface: the generic function alone" (eq boolTy (v "Z") T) with sig := { ret := .owned .bool }, body := yes }

def nat : KTy := .ty (c "Nat")
def natEq (a b : KTm) : KTm := eq (c "Nat") a b
def isOne (x : KTm) : KTy := .ty (natEq x (.nat 1))
def rOne := refl (c "Nat") (.nat 1)
def own1D : StructDecl := { name := "Own", indices := [("i", nat), ("h", isOne (v "i"))], fields := [("b", .bool)], proofIndices := ["h"] }
def own1I : Impl := { ownI with indices := [("Z", nat), ("h", isOne (v "Z"))] }
def ev1 : Ev := .impl "loose_own" [] [.nat 1, rOne] []
def main2 (q : KTm → KTm) : S := .var "s" .bool (.assign (loc "s")
  (.call { callee := .fn "f", types := [.const (.lit 2), own (.nat 1) rOne], evidence := [ev1] } [] [] ["q"] []) (no_ (q (v "q"))))
def f2 : Sig := { lem (isOne (v "Z")) with typeParams := [{ name := "Z", const := true }, { name := "T", bounds := ["Loose"] }] }
def twoIsOne : KTy := isOne (.nat 2)
def iface2 (name : String) (sig : Sig) (body : S) : TraitCase :=
  { name, structs := [own1D], traits := [loose (natEq (v "Z") (.nat 1))], impls := [flagImpl, own1I], sig,
    fns := [("pair_get", pairGetSig), ("f", f2)], bodies := [("pair_get", pairGetBody), ("f", .ret (.const (.bool true)) [.term (v "T::Loose")])],
    body, expect := "?" }
-- from 2 = 1 to false = true
def toFalse (q : KTm) : KTm := apps (.const "congrArg" [1, 1]) [c "Nat", boolTy, .nat 2, .nat 1, .lam (c "Nat") (apps (c "Nat.beq") [.bound 0, .nat 1]), q]
def cases' := [iface2 "interface/const: 2 = 1" (lem twoIsOne) (main2 id),
  { iface2 "interface/const: declared" (lem twoIsOne) (main2 id) with traits := [loose (natEq (.nat 1) (.nat 1))] },
  iface2 "interface/const: false = true" (lem (isTrue F)) (main2 toFalse)]
def main : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let P := withDecls base
  for t in cases' do
    IO.println (match (traitProgram P t).check with
      | .ok _ => s!"PROBE {t.name}: ok"
      | .error e => s!"PROBE {t.name}: {e}")
