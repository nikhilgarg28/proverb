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

/-! 6. The address of a function whose result type names `final b`. -/
def sameD : StructDecl := { name := "SameAs", indices := [("a", .ty boolTy)], plain := true, proofs := ["is"], fields := [("v", .bool), ("is", .logical (.ty (.pi (eq boolTy (v "a") F) (eq boolTy (v "v") F))) .plain)] }
def sameAt (x : String) : Ty := .named "SameAs" [] [v x] []
def same_ (r : String) : Sig := { params := [("b", .mut, .bool)], ret := .owned (sameAt r) }
def sameB : S := .var "s" (sameAt "b") (.assign (loc "s") (.struct (sameAt "b") [("v", .copy (loc "b"))] [("is", .lam (eq boolTy (v "b") F) (.bound 0))]) (.ret (.move (loc "s")) []))
def lie : Sig := { ret := .owned .bool, gives := [("w", .ty boolTy), ("e", .ty (eq boolTy (v "w") F))] }
def finalAddr (name n : String) (direct := false) : TraitCase :=
  case_ name (claims (.ty (eq boolTy (v "result") F)))
    (.var "x" .bool (.assign (loc "x") (.use (.const (.bool true)))
    (.var "l" .bool (.assign (loc "l") (.call { callee := .fn "lie" } [] [] [n, "e"] [])
    (.var "p" (.fnPtr [.mut] [.bool] (sameAt "final b")) (.assign (loc "p") (.use (.fnAddr "same" [] []))
    (.var "s" (sameAt "final b") (.assign (loc "s") (if direct then .call { callee := .fn "same" } [.mut (loc "x")] [] [] [] else .callPtr (.copy (loc "p")) [.mut (loc "x")])
    (.destruct (loc "s") (.bind "h" (.field (loc "s") "is")
      (.ret (.copy (.field (loc "s") "v")) [.term (.app (v "h") (v "e"))])))))))))))
    [("lie", lie, .ret (.const (.bool true)) [.term F, .term (refl boolTy F)]), ("same", same_ "final b", sameB)] [] [sameD]

def all : List TraitCase :=
  [ finalAddr "6a address, a call result named final b" "final b", finalAddr "6b control, named w" "w", finalAddr "6c the function called directly" "final b" true ]
def main (_args : List String) : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let P := withDecls base
  let prelude := base.exported
  IO.FS.createDirAll "../scratch-core"
  let mut i := 200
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
