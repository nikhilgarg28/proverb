import Proverb.CoreSpec.KernelLitmus
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Instances
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
def T : KTm := c "Bool.true"
def F : KTm := c "Bool.false"
def nat : KTm := c "Nat"
def type1 : KTy := .ty (.sort 1)
def yes : S := .ret (.const (.bool true)) []
def snapOf (A : KTm) : KTy := .ty (.shapeTy (.scalar A))
def arrow (A : KTm) : KTy := .ty (.pi A A)
def case_ (name : String) (sig : Sig) (body : S) (fns : List (String × Sig) := []) (bodies : List (String × S) := [])
    (traits : List TraitDecl := []) (structs : List StructDecl := []) (enums : List EnumDecl := []) : TraitCase :=
  { name, expect := "?", impls := [flagImpl], fns := ("pair_get", pairGetSig) :: fns, bodies := ("pair_get", pairGetBody) :: bodies, sig, body, traits, structs, enums }
def claims (A : KTy) : Sig := { ret := .owned .bool, gives := [("pf", A)] }
def simple (name : String) (sig : Sig) (body : S) (fns : List (String × Sig) := []) (bodies : List (String × S) := [])
    (traits : List TraitDecl := []) (structs : List StructDecl := []) : TraitCase :=
  case_ name { ret := .owned .bool } yes (("f", sig) :: fns) (("f", body) :: bodies) traits structs

/-- `n` read as the function that gives the model of `x: A`: only true where the checker takes `n` as the reader. -/
def probe (A n : String) (rest : S := yes) : S :=
  .letE "h_" (.ty (eq (v A) (.model (v "x") nat) (.app (v n) (v "x")))) (refl (v A) (.app (v n) (v "x"))) rest
/-- The control: the model of `x` is `x`. -/
def plain_ (A _n : String) (rest : S := yes) : S :=
  .letE "h_" (.ty (eq (v A) (.model (v "x") nat) (v "x"))) (refl (v A) (v "x")) rest
def gen (A : String) : Sig := { generic := [(A, type1), ("x", snapOf (v A)), ("y", .ty (v A))], ret := .owned .bool }
def fn_ (A : String) : KTm := .lam (v A) (v "y")
def forms (A n : String) (use : S) : List (String × Sig × S) :=
  [ ("let", gen A, .letE n (arrow (v A)) (fn_ A) use),
    ("join parameter", gen A, .join "j" [] [(n, arrow (v A))] use (.jump "j" [.term (fn_ A)])),
    ("loop parameter", gen A, .loop "l" [] [(n, arrow (v A))] [.term (fn_ A)] [] [] use yes),
    ("loop exit parameter", gen A, .loop "l" [] [] [] [] [(n, arrow (v A))] (.break "l" [.term (fn_ A)]) use),
    ("call result", gen A, .var "r" .bool (.assign (loc "r")
      (.call { callee := .fn "mk", indices := [v A, v "y"] } [] [] [n] []) use)),
    ("logical name of an open", { gen A with params := [("d", .shr, .any [] [arrow (v A)] .bool)] },
      .openAny (loc "d") (.any [] [arrow (v A)] .bool) [] [n] use) ]
def mkSig : Sig := { generic := [("B", type1), ("z", .ty (v "B"))], ret := .owned .bool, gives := [("g", arrow (v "B"))] }
def mkBody : S := .ret (.const (.bool true)) [.term (.lam (v "B") (v "z"))]
def bindings : List TraitCase :=
  [("A", "A::model_of"), ("A::Src::Item", "A::Src::Item::model_of"), ("TT", "TT::model_of"), ("T:", "T:::model_of"), ("", "::model_of")].flatMap fun (A, n) =>
    let inBody (sig : Sig) : Sig := if A == "TT" then { sig with typeParams := [{ name := "T" }] } else sig
    -- a name with `::` is given in the body only
    let fix (sig : Sig) (s : S) : Sig × S :=
      if A == "A::Src::Item" then
        ({ sig with generic := [("A0", type1), ("x0", snapOf (v "A0")), ("y0", .ty (v "A0"))] },
         .letE A type1 (v "A0") (.letE "x" (snapOf (v A)) (v "x0") (.letE "y" (.ty (v A)) (v "y0") s)))
      else (sig, s)
    (forms A n (probe A n) ++ (forms A n (plain_ A n)).map fun (k, s, b) => (k ++ ", control", s, b)).map fun (k, s, b) =>
      let (s, b) := fix (inBody s) b
      simple s!"{n} by a {k}" s b [("mk", mkSig)] [("mk", mkBody)]

/-- A trait no type implements: its dictionary proves `false === true`. -/
def never : TraitDecl := { name := "Never", interface := .lam (.sort 1) (eq boolTy F T) }
def anyNever : Ty := .any [([("Never", [], [])], {})] [] .bool
def no : KTy := .ty (eq boolTy F T)
def ex : S := .ret (.const (.bool true)) [.term (v "S::Never")]
def opt : EnumDecl := { name := "Opt", variants := [("No", []), ("Yes", [anyNever])] }
def optTy : Ty := .named "Opt" [] [] []
def dictionaries : List TraitCase :=
  [ simple "S::Never in the body of the open" { claims no with params := [("d", .shr, anyNever)] }
      (.openAny (loc "d") anyNever ["S"] [] ex) [] [] [never],
    simple "S::Never before the open" { claims no with params := [("d", .shr, anyNever)] }
      (.letE "q" no (v "S::Never") (.openAny (loc "d") anyNever ["S"] [] (.ret (.const (.bool true)) [.term (v "q")]))) [] [] [never],
    case_ "S::Never in the arm beside the open, and a caller" (claims no)
      (.var "o" optTy (.assign (loc "o") (.variant optTy "No" [] []) (.var "r" .bool (.assign (loc "r")
        (.call { callee := .fn "f" } [.val (.move (loc "o"))] [] ["q"] []) (.ret (.copy (loc "r")) [.term (v "q")])))))
      [("f", { claims no with params := [("o", .val, optTy)] })]
      [("f", .case (.move (loc "o")) "h" [("No", some [], ex), ("Yes", some ["d"], .openAny (loc "d") anyNever ["S"] [] (.pack (loc "d") [] ex))])]
      [never] [] [opt],
    case_ "S::Never in the rest beside a join body with the open, and a caller" (claims no)
      (.var "r" .bool (.assign (loc "r") (.call { callee := .fn "f" } [] [] ["q"] []) (.ret (.copy (loc "r")) [.term (v "q")])))
      [("f", claims no)]
      [("f", .var "d" anyNever (.join "j" [] [] (.openAny (loc "d") anyNever ["S"] [] ex) ex))] [never] ]

def anyFlag : Ty := .any [([("Flag", [], [])], {})] [] .bool
def withAny (s : Sig) : Sig := { s with params := [("d", .shr, anyFlag), ("e", .shr, anyFlag)] }
def openS (S' : String) (s : S) : S := .openAny (loc "d") anyFlag [S'] [] s
def openE (S' : String) (s : S) : S := .openAny (loc "e") anyFlag [S'] [] s
def arms (a b : S) : S := .case (.const (.bool true)) "h" [("true", none, a), ("false", none, b)]
def opens : List TraitCase :=
  let letN (n A : String) (s : S) : S := .letE n (arrow (v A)) (fn_ A) s
  [ simple "open of a name that is a logical parameter" (withAny (gen "A")) (openS "A" yes),
    simple "the same in an arm not taken" (withAny (gen "A")) (arms (letN "A::model_of" "A" (probe "A" "A::model_of")) (openS "A" yes)),
    simple "A::model_of under an open of S" (withAny (gen "A")) (openS "S" (letN "A::model_of" "A" (probe "A" "A::model_of"))),
    simple "A::model_of before an open of S" (withAny (gen "A")) (letN "A::model_of" "A" (openS "S" (probe "A" "A::model_of"))),
    simple "A::model_of, nested opens" (withAny (gen "A")) (openS "S" (letN "A::model_of" "A" (openE "R" (probe "A" "A::model_of")))),
    simple "A::model_of, nested opens, control" (withAny (gen "A")) (openS "S" (letN "A::model_of" "A" (openE "R" (plain_ "A" "A::model_of")))),
    simple "S::model_of before the open of S" (withAny (gen "A")) (letN "S::model_of" "A" (openS "S" yes)),
    simple "S::model_of in the sibling arm" (withAny (gen "A")) (arms (letN "S::model_of" "A" yes) (openS "S" yes)),
    simple "x of an opened type is read through its reader" (withAny (gen "A"))
      (openS "S" (.letE "k" (.ty (.pi (.shapeTy (.scalar (v "S"))) (v "S::model"))) (.lam (.shapeTy (.scalar (v "S"))) (.model (.bound 0) (v "S::model"))) yes)),
    simple "a local Type that is an opened type" (withAny { ret := .owned .bool })
      (openS "S" (.letE "B" type1 (v "S") (.letE "k" (.ty (.pi (.shapeTy (.scalar (v "B"))) (v "S::model"))) (.lam (.shapeTy (.scalar (v "B"))) (.model (.bound 0) (v "S::model"))) yes))),
    simple "a local Type that is an opened type, its own B::model_of" (withAny { ret := .owned .bool })
      (openS "S" (.letE "B" type1 (v "S") (.letE "B::model_of" (.ty (.pi (v "B") (v "S::model"))) (v "S::model_of")
        (.letE "k" (.ty (.pi (.shapeTy (.scalar (v "B"))) (v "S::model"))) (.lam (.shapeTy (.scalar (v "B"))) (.model (.bound 0) (v "S::model"))) yes)))) ]

/-- A type argument, and a local's type, that name a logical `A`. -/
def reading : Sig :=
  { typeParams := [{ name := "T" }], generic := [("x", snapOf (v "T"))], ret := .owned .bool
    gives := [("pf", .ty (eq (v "T::model") (.model (v "x") (v "T::model")) (.app (v "T::model_of") (v "x"))))] }
def asType : List TraitCase :=
  let body (rest : S) : S := .letE "A" type1 nat (.letE "A::model" type1 nat (.letE "A::model_of" (arrow nat) (.lam nat (.nat 2))
    (.letE "x" (snapOf (v "A")) (.nat 1) rest)))
  [ simple "a generic function reads T's model" reading (.ret (.const (.bool true)) [.term (refl (v "T::model") (.app (v "T::model_of") (v "x")))]),
    simple "a logical A as a type argument" { ret := .owned .bool }
      (body (.var "r" .bool (.assign (loc "r") (.call { callee := .fn "g", types := [.param "A"], indices := [v "x"] } [] [] ["q"] []) yes)))
      [("g", reading)] [("g", .ret (.const (.bool true)) [.term (refl (v "T::model") (.app (v "T::model_of") (v "x")))])],
    simple "a local of a type that is a logical A" { ret := .owned .bool } (body (.var "r" (.ptr (.param "A")) yes)),
    simple "a default body with Self binds A::model_of" { gen "A" with typeParams := [{ name := "Self", bounds := ["Flag"] }] }
      (.letE "A::model_of" (arrow (v "A")) (fn_ "A") (probe "A" "A::model_of")),
    simple "a default body with Self binds Self::model_of" { gen "A" with typeParams := [{ name := "Self", bounds := ["Flag"] }] }
      (.letE "Self::model_of" (arrow (v "A")) (fn_ "A") yes),
    simple "a default body with Self binds Self::Flag::Out::model_of" { gen "A" with typeParams := [{ name := "Self", bounds := ["Flag"] }] }
      (.letE "Self::Flag::Out::model_of" (arrow (v "A")) (fn_ "A") yes),
    { case_ "a struct's index is named A::model_of" { ret := .owned .bool } yes with
      structs := [{ name := "Hd", indices := [("A", type1), ("A::model_of", arrow (v "A"))], fields := [("b", .bool)] }] } ]

/-- The model of `x: A` is `x` in the callee. Where the caller gives `A` a pair type, it is the pair's first part. -/
def tg (A x : KTm) : Ty := .named "Tg" [] [A, x] []
def tgDecl : StructDecl := { name := "Tg", indices := [("A", type1), ("x", .ty (v "A"))], fields := [("b", .bool)] }
def swapSig : Sig := { generic := [("A", type1), ("x", snapOf (v "A"))], params := [("t", .val, tg (v "A") (v "x"))], ret := .owned (tg (v "A") (.model (v "x") nat)) }
def sig2 : KTm := apps (c "PSigma" [1, 0]) [nat, .lam nat (c "True")]
def one2 : KTm := apps (c "PSigma.mk" [1, 0]) [nat, .lam nat (c "True"), .nat 1, c "True.intro"]
def substituted : List TraitCase :=
  [ simple "swap itself" swapSig (.ret (.move (loc "t")) []) [] [] [] [tgDecl],
    simple "swap at a pair type" { ret := .owned (tg sig2 (.nat 1)), params := [("t", .val, tg sig2 one2)] }
      (.var "r" (tg sig2 (.nat 1)) (.assign (loc "r") (.call { callee := .fn "swap", indices := [sig2, one2] } [.val (.move (loc "t"))] [] [] []) (.ret (.move (loc "r")) [])))
      [("swap", swapSig)] [("swap", .ret (.move (loc "t")) [])] [] [tgDecl],
    simple "swap at a pair type, its own result type" { ret := .owned .bool, params := [("t", .val, tg sig2 one2)] }
      (.var "r" (tg sig2 (.model one2 nat)) (.assign (loc "r") (.call { callee := .fn "swap", indices := [sig2, one2] } [.val (.move (loc "t"))] [] [] []) (.endE "r" yes)))
      [("swap", swapSig)] [("swap", .ret (.move (loc "t")) [])] [] [tgDecl],
    simple "an index of another type" { ret := .owned .bool, params := [("t", .val, tg nat T)] } (.endE "t" yes) [] [] [] [tgDecl],
    simple "swap at the caller's type parameter" { typeParams := [{ name := "T" }], generic := [("x", snapOf (v "T"))], params := [("t", .val, tg (v "T") (v "x"))], ret := .owned .bool }
      (.var "r" (tg (v "T") (.app (v "T::model_of") (v "x"))) (.assign (loc "r") (.call { callee := .fn "swap", indices := [v "T", v "x"] } [.val (.move (loc "t"))] [] [] []) (.endE "r" yes)))
      [("swap", swapSig)] [("swap", .ret (.move (loc "t")) [])] [] [tgDecl] ]

def all : List TraitCase := bindings ++ dictionaries ++ opens ++ asType ++ substituted
def main (_args : List String) : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let P := withDecls base
  let prelude := base.exported
  IO.FS.createDirAll "../scratch-core"
  let mut i := 100
  for t in all do
    let Q := traitProgram P t
    let r := Q.check
    IO.println (match r with
      | .ok _ => s!"{i} ACCEPTED {t.name}"
      | .error e => s!"{i} refused  {t.name}: {e}")
    match fixture prelude t.name Q r with
    | .ok f => IO.FS.writeFile s!"../scratch-core/{i}.json" ((Lean.toJson f).compress ++ "\n")
    | .error e => IO.println s!"  no fixture: {e}"
    i := i + 1
