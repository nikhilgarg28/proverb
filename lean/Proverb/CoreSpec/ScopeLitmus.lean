import Proverb.CoreSpec.GenericRunLitmus

/-!
# Chapter 13 programs that enter and exit scopes

A program's `Scope` trait is the language item `scope` (`Program.scopeTrait`,
`core.check.enter`): `enter` gives a key, the value inside and the deed
`Deed<k>`, a permission pinned to the hold until `exit` takes it back
(`core.check.enter.pinned`). These programs enter a scope of a user type, of
a type parameter bounded by `Scope`, and of a tuple of scopes, whose deed is
a tuple of permissions (`gen.scope.tuple`, `perm.tuple`), and plant each way
a deed may be misused. They are written to `litmus-chapter13/` by
`Export.lean`, so the compiler's core checks and runs each as the model does.
-/
namespace Proverb.CoreSpec.Kernel.ScopeLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec.Kernel.GenericRunLitmus (int call)

abbrev Sg := FnSig KTm KTy

def natTy : KTm := c "Nat"
/-- The key type of every scope here: a logical natural number. -/
def key : Ty := .logical (.ty natTy)

/-- `perm Tok(k: Nat): !Discard`, the deed of a gate at key `k`. -/
def tok (k : KTm) : KTy := .perm "Tok" (.ofList [k])

/-- `trait Scope { type Key; type Inside<k: Self::Key>; type Deed<k: Self::Key>;
fn enter(&self) -> (k: Self::Key, x: Self::Inside<k>) gives(Self::Deed<k>);
fn exit<k: Self::Key>(&self) needs(Self::Deed<k>); }`, written as
elaboration writes `std`'s. -/
def scopeTrait : TraitDecl :=
  let self : Kernel.Ty := .param "Self"
  let keyModel : KTm := .var (modelName (assocName "Self" "Scope" "Key"))
  let deedModel (k : KTm) : KTm := .app (.var (modelName (assocName "Self" "Scope" "Deed"))) k
  let assocKey : Kernel.Ty := .assoc "Scope" "Key" [self] []
  { name := "Scope"
    -- `fun Self Key (Inside: Key -> Sort 1) (Deed: Key -> Sort 1) => PUnit`
    interface := .lam (.sort 1) (.lam (.sort 1) (.lam (.pi (.bound 0) (.sort 1))
      (.lam (.pi (.bound 1) (.sort 1)) unitTy)))
    assocs := ["Key", "Inside", "Deed"]
    assocParams := [("Inside", [("k", assocKey)]), ("Deed", [("k", assocKey)])]
    members := [
      ("enter", { params := [("self", .shr, self)]
                  ret := .owned (.assoc "Scope" "Inside" [self] [v "k"])
                  result := "x"
                  gives := [("k", .ty keyModel), ("d", .held (deedModel (v "k")))]
                  results := 1
                  held := [("d", .assoc "Scope" "Deed" [self] [v "k"])] }),
      ("exit", { generic := [("k", .ty keyModel)]
                 params := [("self", .shr, self)]
                 needs := [{ name := "d", ty := .held (deedModel (v "k")), perm := true }]
                 held := [("d", .assoc "Scope" "Deed" [self] [v "k"])] })] }

/-- `struct Gate { n: u32 }` -/
def gate : Ty := .named "Gate" [] []
def gateDecl : StructDecl := { name := "Gate", fields := [("n", u32)], plain := true }

/-- `impl Scope for Gate { type Key = Nat; type Inside<k> = u32;
type Deed<k> = Tok(k); }` -/
def gateImpl : Impl :=
  { ty := gate, trait := "Scope", witness := c "PUnit.unit" [1]
    assocTys := [("Key", key), ("Inside", u32), ("Deed", .logical (tok (v "k")))]
    assocBinders := [("Inside", ["k"]), ("Deed", ["k"])]
    members := [("enter", "gate_enter"), ("exit", "gate_exit")] }

/-- `#[erased] fn mint() -> (k: Nat) gives(Tok(k))`, trusted. -/
def mintSig : Sg :=
  { gives := [("k", .ty natTy), ("t", tok (v "k"))], results := 1, erased := true }

/-- `#[erased] fn burn<k: Nat>() needs(Tok(k))`, trusted. -/
def burnSig : Sg :=
  { generic := [("k", .ty natTy)], needs := [{ name := "t", ty := tok (v "k"), perm := true }]
    erased := true }

/-- `fn gate_enter(self: &Gate) -> (k: Nat, x: u32) gives(Tok(k))`:
a fresh key and its token, and the gate's number inside. -/
def gateEnterSig : Sg :=
  { params := [("self", .shr, gate)], ret := .owned u32, result := "x"
    gives := [("k", .ty natTy), ("d", tok (v "k"))], results := 1 }
def gateEnterBody : S :=
  .erasedCall ["k0", "t0"] { callee := .fn "mint" } [] <|
  .var "x" u32 <| .assign (loc "x") (.use (.copy (.field (loc "self") "n"))) <|
  .ret (.copy (loc "x")) [.term (v "k0"), .perm "t0" .val]

/-- `fn gate_exit<k: Nat>(self: &Gate) needs(Tok(k))`: the token burnt. -/
def gateExitSig : Sg :=
  { generic := [("k", .ty natTy)], params := [("self", .shr, gate)]
    needs := [{ name := "d", ty := tok (v "k"), perm := true }] }
def gateExitBody : S :=
  .erasedCall [] { callee := .fn "burn", indices := [v "k"] } [.perm "d" .val] <|
  .ret (.const .unit) []

/-- `fn peek<S: Scope<Inside = u32>>(s: &S) -> u32`: enters a scope of any
type whose inside is a `u32`, reads it and exits; the deed is opaque here
(`core.entry.held`). -/
def peekSig : Sg :=
  { typeParams := [{ name := "S", bounds := [{ trait := "Scope", bindings := [("Inside", u32)] }] }]
    params := [("s", .shr, .param "S")], ret := .owned u32 }
def enterOf (T : Ty) : Target KTm KTy := { callee := .member "Scope" [T] "enter" }
def exitOf (T : Ty) (k : KTm) : Target KTm KTy := { callee := .member "Scope" [T] "exit", indices := [k] }

/-- `hold h = &p; enter v := f(&h) -> (k, d); r := copy v; exit(&h; d);
release h; <rest r>` -/
def inScope (p : Place KTm KTy) (enter exit : Target KTm KTy) (R : Ty) (rest : S) : S :=
  .hold "h" false p [] <|
  .enter "v" enter "h" "k" "d" <|
  .var "r" R <| .assign (loc "r") (.use (.copy (loc "v"))) <|
  .var "u" (.tuple []) <| .assign (loc "u") (.call exit [.shr (loc "h")] [.perm "d" .val] [] []) <|
  .endE "u" <| .release "h" [] rest

def peekBody : S :=
  inScope (loc "s") (enterOf (.param "S")) (exitOf (.param "S") (v "k")) u32 (.ret (.copy (loc "r")) [])

/-- The program with the scope trait, the gate and its rules. -/
def withScopes (P : Program) : Program :=
  { P with
    scopeTrait := some "Scope"
    structs := P.structs ++ [gateDecl]
    traits := P.traits ++ [scopeTrait]
    impls := P.impls ++ [gateImpl]
    perms := P.perms ++ [("Tok", true)]
    trusted := P.trusted ++ [("mint", mintSig), ("burn", burnSig)]
    fns := P.fns ++ [("gate_enter", gateEnterSig), ("gate_exit", gateExitSig), ("peek", peekSig)]
    bodies := P.bodies ++ [("gate_enter", gateEnterBody), ("gate_exit", gateExitBody),
      ("peek", peekBody)] }

/-- A program whose `main` returns `R` and runs `body`. -/
def program (P : Program) (R : Ty) (body : S) : Program :=
  let P := withScopes P
  { P with fns := P.fns ++ [("main", { params := [], ret := .owned R })], bodies := P.bodies ++ [("main", body)] }

/-- `let g = Gate { n }; <rest>` -/
def withGate (g : String) (n : Int) (rest : S) : S :=
  .var g gate (.assign (loc g) (.struct gate [("n", int n 32 false)] []) rest)

def pair : Ty := .tuple [gate, gate]

/-- `let p = (Gate { n: a }, Gate { n: b }); <rest>` -/
def withPair (a b : Int) (rest : S) : S :=
  withGate "g0" a <| withGate "g1" b <|
  .var "p" pair (.assign (loc "p") (.tuple [.move (loc "g0"), .move (loc "g1")]) rest)

/-- The key of the tuple: one per component. -/
def pairExit : Target KTm KTy := exitOf pair (v "k")

def cases : List (String × Ty × S) := [
  ("a user scope entered and exited by its functions", u32,
    withGate "g" 7 <|
    inScope (loc "g") { callee := .fn "gate_enter" } { callee := .fn "gate_exit", indices := [v "k"] } u32 <|
    .ret (.copy (loc "r")) []),
  ("a user scope entered and exited through the trait", u32,
    withGate "g" 8 <|
    inScope (loc "g") (enterOf gate) (exitOf gate (v "k")) u32 <|
    .ret (.copy (loc "r")) []),
  ("a scope entered in a generic body", u32,
    withGate "g" 9 <|
    .var "r" u32 <| .assign (loc "r") (call "peek" [gate] [.shr (loc "g")]) <|
    .ret (.copy (loc "r")) []),
  ("a tuple of scopes, its deed a tuple of permissions", u32,
    withPair 3 4 <|
    .hold "h" false (loc "p") [] <|
    .enter "v" (enterOf pair) "h" "k" "d" <|
    .var "a" u32 <| .assign (loc "a") (.use (.copy (.field (loc "v") "0"))) <|
    .var "b" u32 <| .assign (loc "b") (.use (.copy (.field (loc "v") "1"))) <|
    .var "u" (.tuple []) <| .assign (loc "u") (.call pairExit [.shr (loc "h")] [.perm "d" .val] [] []) <|
    .endE "u" <| .release "h" [] <|
    .var "r" u32 <| .assign (loc "r") (call "add" [] [.val (.copy (loc "a")), .val (.copy (loc "b"))]) <|
    .ret (.copy (loc "r")) []),
  -- the deed stays pinned to the hold across a join point, which keeps it
  -- with the hold (`core.check.join`)
  ("a scope exited in a join point's body", u32,
    withGate "g" 5 <|
    .hold "h" false (loc "g") [] <|
    .enter "v" (enterOf gate) "h" "k" "d" <|
    .var "r" u32 <|
    .join "j" [("r", "r0")] []
      (.var "u" (.tuple []) <| .assign (loc "u") (.call (exitOf gate (v "k")) [.shr (loc "h")] [.perm "d" .val] [] []) <|
        .endE "u" <| .release "h" [] <| .ret (.copy (loc "r")) [])
      (.assign (loc "r") (.use (.copy (loc "v"))) <| .jump "j" []))]

/-- Programs that misuse a deed: each is rejected. -/
def rejected : List (String × Ty × S) := [
  ("a hold released before its scope is exited", u32,
    withGate "g" 7 <|
    .hold "h" false (loc "g") [] <|
    .enter "v" { callee := .fn "gate_enter" } "h" "k" "d" <|
    .var "r" u32 <| .assign (loc "r") (.use (.copy (loc "v"))) <|
    .erasedCall [] { callee := .fn "burn", indices := [v "k"] } [.perm "d" .val] <|
    .release "h" [] <| .ret (.copy (loc "r")) []),
  ("a scope's deed kept past the end of the function", u32,
    withGate "g" 7 <|
    .hold "h" false (loc "g") [] <|
    .enter "v" { callee := .fn "gate_enter" } "h" "k" "d" <|
    .var "r" u32 <| .assign (loc "r") (.use (.copy (loc "v"))) <|
    .ret (.copy (loc "r")) []),
  ("a scope's enter called as a function", u32,
    withGate "g" 7 <|
    .var "r" u32 <| .assign (loc "r") (.call { callee := .fn "gate_enter" } [.shr (loc "g")] [] ["k", "d"] []) <|
    .erasedCall [] { callee := .fn "burn", indices := [v "k"] } [.perm "d" .val] <|
    .ret (.copy (loc "r")) []),
  ("a scope exited with another gate's deed", u32,
    withGate "g" 7 <| withGate "f" 8 <|
    .hold "h" false (loc "g") [] <|
    .enter "v" { callee := .fn "gate_enter" } "h" "k" "d" <|
    .hold "i" false (loc "f") [] <|
    .enter "w" { callee := .fn "gate_enter" } "i" "j" "e" <|
    .var "u" (.tuple []) <| .assign (loc "u") (.call { callee := .fn "gate_exit", indices := [v "j"] } [.shr (loc "h")] [.perm "e" .val] [] []) <|
    .endE "u" <|
    .var "t" (.tuple []) <| .assign (loc "t") (.call { callee := .fn "gate_exit", indices := [v "k"] } [.shr (loc "i")] [.perm "d" .val] [] []) <|
    .endE "t" <| .release "i" [] <| .release "h" [] <| .ret (.copy (loc "v")) []),
  ("a tuple of a scope and a value that is not one", u32,
    withGate "g" 3 <|
    .var "p" (.tuple [gate, u32]) <| .assign (loc "p") (.tuple [.move (loc "g"), int 4 32 false]) <|
    .hold "h" false (loc "p") [] <|
    .enter "v" (enterOf (.tuple [gate, u32])) "h" "k" "d" <|
    .var "u" (.tuple []) <| .assign (loc "u") (.call (exitOf (.tuple [gate, u32]) (v "k")) [.shr (loc "h")] [.perm "d" .val] [] []) <|
    .endE "u" <| .release "h" [] <| .ret (int 0 32 false) []),
  ("a tuple scope exited by a component's exit", u32,
    withPair 3 4 <|
    .hold "h" false (loc "p") [] <|
    .enter "v" (enterOf pair) "h" "k" "d" <|
    .var "u" (.tuple []) <| .assign (loc "u") (.call (exitOf gate (v "k")) [.shr (loc "h")] [.perm "d" .val] [] []) <|
    .endE "u" <| .release "h" [] <| .ret (int 0 32 false) [])]

def programs (base : Program) : List (String × Program) :=
  let base := GenericRunLitmus.withGenerics base
  (cases ++ rejected).map fun (name, R, body) => (s!"scopes, {name}", program base R body)

end Proverb.CoreSpec.Kernel.ScopeLitmus
