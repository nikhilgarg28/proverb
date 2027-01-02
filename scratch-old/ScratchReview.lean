import Proverb.CoreSpec.KernelLitmus
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Instances
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
def T : KTm := c "Bool.true"
def F : KTm := c "Bool.false"
def nat : KTm := c "Nat"
def natL : Ty := .logical (.ty nat) .plain
def type1 : KTy := .ty (.sort 1)
def yes : S := .ret (.const (.bool true)) []
def claims (A : KTy) : Sig := { ret := .owned .bool, gives := [("pf", A)] }
def falsehood : KTm := eq boolTy F T
def natEq (a b : KTm) : KTm := eq nat a b
/-- `congrArg` is not in the prelude. -/
def cong1 (A B a b f h : KTm) : KTm := apps (.const "Eq.rec" [0, 1]) [A, a, .lam A (.lam (eq A a (.bound 0)) (eq B (.app f a) (.app f (.bound 1)))), refl B (.app f a), b, h]
def case_ (name : String) (sig : Sig) (body : S) (fns : List (String × Sig × S) := [])
    (traits : List TraitDecl := []) (structs : List StructDecl := []) (enums : List EnumDecl := []) (impls : List Impl := []) : TraitCase :=
  { name, expect := "?", impls := flagImpl :: impls, fns := ("pair_get", pairGetSig) :: fns.map (fun f => (f.1, f.2.1))
    bodies := ("pair_get", pairGetBody) :: fns.map (fun f => (f.1, f.2.2)), sig, body, traits, structs, enums }
/-- `let r = f(..)` and return its fact through `k`. -/
def callThen (t : Target KTm KTy) (args : List (Arg KTm KTy)) (k : KTm → KTm) : S :=
  .var "r" .bool (.assign (loc "r") (.call t args [] ["q"] []) (.ret (.copy (loc "r")) [.term (k (v "q"))]))

/-! 1. A payload's name is a const parameter's. -/
def num : EnumDecl := { name := "Num", variants := [("V", [natL])], plain := true }
def numTy : Ty := .named "Num" [] [] []
def numS : Shape := .named "Num" .nil
def getV : KTm := .lam (.shapeTy numS) (.cases numS (.bound 0) (.lam (.shapeTy numS) nat) 1 (.ofList [.lam nat (.bound 0)]))
def mkV (t : KTm) : KTm := .variant numS "V" (.ofList [t])
def payBody (p : String) : S := .var "o" numTy (.assign (loc "o") (.variant numTy "V" [] [.nat 5])
  (.case (.move (loc "o")) "h" [("V", some [], .ret (.const (.bool true)) [.term (cong1 (.shapeTy numS) nat (mkV (.nat 5)) (mkV (v p)) getV (v "h"))])]))
/-- from `5 = 7` to `false = true`: `Nat.beq 5 x` gives `true = false` at 5 and 7, so use `Nat.beq 7`. -/
def toNo (q : KTm) : KTm := cong1 nat boolTy (.nat 5) (.nat 7) (.lam nat (apps (c "Nat.beq") [.bound 0, .nat 7])) q
def payload (name p : String) : TraitCase :=
  case_ name (claims (.ty falsehood)) (callThen { callee := .fn "bad", types := [.const (.lit 7)] } [] toNo)
    [("bad", { claims (.ty (natEq (.nat 5) (v p))) with typeParams := [{ name := p, const := true }] }, payBody "h.0")] [] [] [num]

/-! 2. An unknown value's name, `%0`, is a const parameter's. `put` is trusted. -/
def put : Sig := { generic := [("y", .ty nat)], params := [("x", .mut, natL)], ret := .owned .bool, gives := [("pf", .ty (natEq (.nat 5) (v "final x")))] }
def unknownName (name p : String) : TraitCase :=
  let t := case_ name { ret := .owned .bool } yes
    [("bad", { claims (.ty (natEq (.nat 5) (v p))) with typeParams := [{ name := p, const := true }], params := [("x", .val, natL)] },
      callThen { callee := .fn "put", indices := [.nat 5] } [.mut (loc "x")] id)]
  { t with fns := t.fns ++ [("put", put)] }

/-! 3. The dictionary of a type that an `open` brings, used where nothing is open. -/
def never : TraitDecl := { name := "Never", interface := .lam (.sort 1) falsehood }
def anyNever : Ty := .any [([("Never", [], [])], {})] [] .bool
def ex : S := .ret (.const (.bool true)) [.term (v "S::Never")]
def may : EnumDecl := { name := "May", variants := [("No", []), ("Yes", [anyNever])] }
def mayTy : Ty := .named "May" [] [] []
/-- The whole proof: `main(x: Nat)` calls `bad::<7>`. -/
def unknownWhole (name p : String) : TraitCase :=
  let t := case_ name { claims (.ty falsehood) with params := [("x", .val, natL)] }
    (callThen { callee := .fn "bad", types := [.const (.lit 7)] } [.val (.move (loc "x"))] toNo)
    [("bad", { claims (.ty (natEq (.nat 5) (v p))) with typeParams := [{ name := p, const := true }], params := [("x", .val, natL)] },
      callThen { callee := .fn "put", indices := [.nat 5] } [.mut (loc "x")] id)]
  { t with fns := t.fns ++ [("put", put)] }
def dicts : List TraitCase :=
  [ case_ "3a S::Never in the arm beside the open" (claims (.ty falsehood))
      (.var "o" mayTy (.assign (loc "o") (.variant mayTy "No" [] []) (callThen { callee := .fn "f" } [.val (.move (loc "o"))] id)))
      [("f", { claims (.ty falsehood) with params := [("o", .val, mayTy)] },
        .case (.move (loc "o")) "h" [("No", some [], ex), ("Yes", some ["d"], .openAny (loc "d") anyNever ["S"] [] (.pack (loc "d") [] ex))])]
      [never] [] [may],
    case_ "3b the same, no open in the other arm" (claims (.ty falsehood))
      (.var "o" mayTy (.assign (loc "o") (.variant mayTy "No" [] []) (callThen { callee := .fn "f" } [.val (.move (loc "o"))] id)))
      [("f", { claims (.ty falsehood) with params := [("o", .val, mayTy)] },
        .case (.move (loc "o")) "h" [("No", some [], ex), ("Yes", some ["d"], ex)])]
      [never] [] [may],
    case_ "3c S::Never before the open, in one body" { claims (.ty falsehood) with params := [("d", .shr, anyNever)] }
      (.letE "q" (.ty falsehood) (v "S::Never") (.openAny (loc "d") anyNever ["S"] [] (.ret (.const (.bool true)) [.term (v "q")]))) [] [never] ]

/-! 4. A structural model names `Z`, which nothing declares. -/
def someOf (A : KTm) (lifted : KTm) : KTm := let _ := A; .pi (.sort 0) (.pi (.pi lifted (.bound 1)) (.bound 1))
def holds_ : TraitDecl := { name := "Holds", interface := .lam (.sort 1) (someOf (.bound 0) (.bound 1)) }
def empty_ : KTm := apps (c "PSigma" [1, 0]) [nat, .lam nat falsehood]
def ownD (m : KTm) : StructDecl := { name := "Own", indices := [("i", type1), ("x", .ty (v "i"))], fields := [("b", .bool)], model := some m }
def own (a x : KTm) : Ty := .named "Own" [] [a, x] []
def wit : KTm := .lam (.sort 0) (.lam (.pi (v "Z") (.bound 1)) (.app (.bound 0) (v "x")))
def ownI : Impl := { name := "holds_own", ty := own (v "Z") (v "x"), trait := "Holds", indices := [("Z", type1), ("x", .ty (v "Z"))], witness := wit }
def model_ (name : String) (m : KTm) (z : KTm := empty_) : TraitCase :=
  case_ name (claims (.ty falsehood))
    (.letE "Z" type1 z (callThen { callee := .fn "f", types := [own nat (.nat 1)], evidence := [.impl "holds_own" [] [nat, .nat 1] []] } []
      fun q => apps q [falsehood, .lam empty_ (apps (c "PSigma.snd" [1, 0]) [nat, .lam nat falsehood, .bound 0])]))
    [("f", { claims (.ty (someOf (v "T::model") (v "T::model"))) with typeParams := [{ name := "T", bounds := ["Holds"] }] },
      .ret (.const (.bool true)) [.term (v "T::Holds")])]
    [holds_] [ownD m] [] [ownI]

/-- As above, with a struct that has no index at all. -/
def plainD (m : KTm) : StructDecl := { name := "Own", fields := [("b", .bool)], model := some m }
def plainOwn : Ty := .named "Own" [] [] []
def plainI : Impl := { name := "holds_own", ty := plainOwn, trait := "Holds", indices := [("Z", type1), ("x", .ty (v "Z"))], witness := wit }
def plainModel (name : String) (m : KTm) (z : KTm := empty_) : TraitCase :=
  case_ name (claims (.ty falsehood))
    (.letE "Z" type1 z (callThen { callee := .fn "f", types := [plainOwn], evidence := [.impl "holds_own" [] [nat, .nat 1] []] } []
      fun q => apps q [falsehood, .lam empty_ (apps (c "PSigma.snd" [1, 0]) [nat, .lam nat falsehood, .bound 0])]))
    [("f", { claims (.ty (someOf (v "T::model") (v "T::model"))) with typeParams := [{ name := "T", bounds := ["Holds"] }] },
      .ret (.const (.bool true)) [.term (v "T::Holds")])]
    [holds_] [plainD m] [] [plainI]
def fields_ : List TraitCase :=
  [ case_ "4g a model names Z, the struct alone" { ret := .owned .bool } yes [] [] [plainD (v "Z")],
    case_ "4h an enum's model names Z, the enum alone" { ret := .owned .bool } yes [] [] [] [{ name := "Two", variants := [("A", [.bool])], model := some (v "Z") }] ]

/-! 5. Names that a struct or enum binds twice, only whether they are taken. -/
def isT (x : KTm) : Ty := .logical (.ty (eq boolTy x T)) .plain
def twice : List TraitCase :=
  [ case_ "5a a struct binds an index twice" { ret := .owned .bool } yes [] [] [{ name := "Two", indices := [("i", .ty boolTy), ("i", .ty boolTy)], fields := [("b", .bool), ("pf", isT (v "i"))], proofs := ["pf"] }],
    case_ "5b an enum binds a type twice" { ret := .owned .bool } yes [] [] [] [{ name := "Two", typeParams := [{ name := "T" }, { name := "T" }], variants := [("A", [.param "T"])] }],
    case_ "5c Closed names a value parameter" { ret := .owned .bool } yes [("f", { params := [("x", .val, .bool)], ret := .owned .bool, closed := ["x", "nothing"] }, yes)] ]

def all : List TraitCase :=
  [ payload "1a const parameter named h.0" "h.0", payload "1b control, named N" "N", payload "1c control, named h.1" "h.1",
    unknownName "2a const parameter named %0" "%0", unknownName "2b control, named N" "N", unknownWhole "2c the whole proof, %0" "%0", unknownWhole "2d control, N" "N" ] ++ dicts ++
  [ model_ "4a a structural model names Z" (v "Z"), model_ "4b control, the model is Nat" nat, model_ "4c control, no Z in the caller's way" (v "Y"),
    plainModel "4d no index, the model names Z" (v "Z"), plainModel "4e control, the model is Nat" nat, plainModel "4f control, Y" (v "Y") ] ++ fields_ ++ twice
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
      | .ok _ => s!"LEAN {i} ACCEPTED {t.name}"
      | .error e => s!"LEAN {i} refused  {t.name}: {e}")
    match fixture prelude t.name Q r with
    | .ok f => IO.FS.writeFile s!"../scratch-core/{i}.json" ((Lean.toJson f).compress ++ "\n")
    | .error e => IO.println s!"  no fixture: {e}"
    i := i + 1
