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


def never : TraitDecl := { name := "Never", interface := .lam (.sort 1) falsehood }
def anyNever : Ty := .any [([("Never", [], [])], {})] [] .bool
def may (U : Ty) : EnumDecl := { name := "May", variants := [("No", []), ("Yes", [U])] }
def mayTy : Ty := .named "May" [] [] []
def boundS : Ev := .bound (.param "S") 0 []
/-- `fn lemma<T: Never>() -> (bool; pf: @(false === true)) { (true; T::Never) }`, which is right. -/
def lemma_ : String × Sig × S := ("lemma", { claims (.ty falsehood) with typeParams := [{ name := "T", bounds := ["Never"] }] },
  .ret (.const (.bool true)) [.term (v "T::Never")])
def useLemma (T : Ty) (e : Ev) : S := callThen { callee := .fn "lemma", types := [T], evidence := [e] } [] id
/-- `trait Tr { type A: Never; }` and `Any<|S: Tr<A = bool>| bool>` -/
def tr : TraitDecl := { name := "Tr", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["A"], assocBounds := [("A", { trait := "Never" })] }
def anyTr : Ty := .any [([("Tr", [], [("A", .bool)])], {})] [] .bool
def boundA : Ev := .bound (.assoc "Tr" "A" [.param "S"] [] []) 0 []
/-- Packs `S` again, opens that as `R` and uses `R::Never`. -/
def repack : S := .var "z" anyNever (.assign (loc "z") (.anyMk anyNever [.param "S"] [] [boundS] (.const (.bool true)))
  (.openAny (loc "z") anyNever ["R"] [] (.pack (loc "z") [] (.letE "q" (.ty falsehood) (v "R::Never") (.endE "z" (.ret (.const (.bool true)) [.term (v "q")]))))))
/-- `main` proves false by `f(May::No)`; `f`'s `No` arm is `no`, and its `Yes` arm opens the value as `S`, or doesn't. -/
def arms (name : String) (U : Ty) (no : S) (opens : Bool) : TraitCase :=
  let law : S := .ret (.const (.bool true)) [.term (v "S::Never")]
  let viaLemma : S := useLemma .bool boundA
  let inside : S := if U == anyNever then law else viaLemma
  let yesArm : S := if opens then .openAny (loc "d") U ["S"] [] (.pack (loc "d") [] inside) else .endE "d" no
  case_ name (claims (.ty falsehood))
    (.var "o" mayTy (.assign (loc "o") (.variant mayTy "No" [] []) (callThen { callee := .fn "f" } [.val (.move (loc "o"))] id)))
    [lemma_, ("f", { claims (.ty falsehood) with params := [("o", .val, mayTy)] }, .case (.move (loc "o")) "h" [("No", some [], no), ("Yes", some ["d"], yesArm)])]
    [never, tr] [] [may U]
/-- Only the arm with the open: `f(d)` for a given `d`. -/
def straight (name : String) (U : Ty) (body : S) : TraitCase :=
  case_ name { ret := .owned .bool } yes [lemma_, ("f", { claims (.ty falsehood) with params := [("d", .shr, U)] }, body)] [never, tr]
def all : List TraitCase :=
  [ arms "A the dictionary itself in the other arm" anyNever (.ret (.const (.bool true)) [.term (v "S::Never")]) true,
    arms "B lemma::<S> in the other arm" anyNever (useLemma (.param "S") boundS) true,
    arms "B' the same, and nothing opens S" anyNever (useLemma (.param "S") boundS) false,
    arms "C S packed again in the other arm" anyNever repack true,
    arms "C' the same, and nothing opens S" anyNever repack false,
    arms "D lemma::<bool> by S's associated type in the other arm" anyTr (useLemma .bool boundA) true,
    arms "D' the same, and nothing opens S" anyTr (useLemma .bool boundA) false,
    straight "E fine: lemma::<bool> by S's associated type inside the open" anyTr (.openAny (loc "d") anyTr ["S"] [] (useLemma .bool boundA)),
    straight "F before the open in one body" anyTr (.var "t" .bool (.assign (loc "t") (.call { callee := .fn "lemma", types := [.bool], evidence := [boundA] } [] [] ["q"] [])
      (.openAny (loc "d") anyTr ["S"] [] (.pack (loc "d") [] (.ret (.const (.bool true)) [.term (v "q")]))))) ]
def main (_args : List String) : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let P := withDecls base
  let prelude := base.exported
  IO.FS.createDirAll "../scratch-core"
  let mut i := 400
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
