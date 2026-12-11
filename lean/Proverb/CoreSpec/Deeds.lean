import Proverb.CoreSpec.Kernel
import Proverb.LogicalWitness

/-!
# The deed rules as erased functions

`perm.rules` and `perm.rules.validate-two.borrowed` give six trusted steps
over the one primitive permission type `Deed<C>(asset, stake)`. Here each
is the signature of a trusted erased function (RFC 0023), called by the
core's one call form, `core.check.call`: the core has no deed form of its
own.

A charter is its carrier with a witness of `Charter`: `join`, `valid`,
`empty` and the five laws, as `LogicalWitness.charterInterface` lays them
out. The deed type is indexed by the carrier, the witness, the asset and
the stake, so deeds of two witnesses for one carrier are never confused.
`Asset` is an opaque family, one type per carrier (`perm.asset`).

`std/perm/perm.prvb` declares the same six as trusted erased `fn`s of
`Deed<C>(prior, old)`; these are their signatures after elaboration, with
the implementation of `Charter` for `C` passed as the witness.
-/
namespace Proverb.CoreSpec.Kernel.Deeds
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

private def closed : Except String KTerm → KTm
  | .ok t => embed t
  | .error e => .unrepresented e

/-- `Asset<C>`: opaque, so nothing is known of an asset but its charter. -/
def assetDefinition : ProofKernel.Definition :=
  { name := "Asset"
    type := .pi (.sort 1) (.sort 1)
    value := .lam (.sort 1) (.constant "Nat" [])
    opaqueBody := true }

def asset (C : KTm) : KTm := .app (c "Asset") C
/-- A closed term as a definition of the kernel, at the type the kernel
infers for it. A term the kernel rejects, or one that could not be built,
gives a definition whose admission fails, so every check that names it is
rejected. -/
def named (env : Lean.Environment) (name : String) (value : Except String KTerm)
    (type : Option KTerm := none) : ProofKernel.Definition :=
  let rejected : ProofKernel.Definition :=
    { name, type := .constant "False" [], value := .constant "True.intro" [] }
  match value with
  | .error _ => rejected
  | .ok t =>
    match type with
    | some ty => { name, type := ty, value := t }
    | none =>
      match ProofKernel.infer env [] t with
      | .ok ty => { name, type := ty, value := t }
      | .error _ => rejected

/-- `Charter`, the family of the types of the trait's logical members and
laws, and its `join` and `valid`, named once so that terms mention them by
name. -/
def charterDefinitions (env : Lean.Environment) : List ProofKernel.Definition :=
  [named env "Charter" (.ok LogicalWitness.charterInterface),
   named env "Charter.join" LogicalWitness.charterJoin,
   named env "Charter.valid" LogicalWitness.charterValidity]

/-- The type of a witness of `Charter` for the carrier `C`. -/
def charter (C : KTm) : KTm := .app (c "Charter") C
def join (C w a b : KTm) : KTm := apps (c "Charter.join") [C, w, a, b]
def valid (C w a : KTm) : KTm := apps (c "Charter.valid") [C, w, a]

/-- `Deed<C>(x, a)` under the witness `w`. -/
def deed (C w x a : KTm) : KTy := .perm "Deed" (.ofList [C, w, x, a])

private def v (x : String) : KTm := .var x
private def C := v "C"
private def w := v "w"

/-- The carrier and its witness, then the rule's own logical arguments. -/
private def generic (rest : List (String × KTm)) : List (String × KTy) :=
  [("C", .ty (.sort 1)), ("w", .ty (charter C))] ++ rest.map fun e => (e.1, .ty e.2)

private def owned (name : String) (ty : KTy) : NeedsParam KTy := { name, ty, perm := true }
private def shared (name : String) (ty : KTy) : NeedsParam KTy :=
  { name, mode := .shr, ty, perm := true }

/-- `create<C; v>(h: @valid(v)) -> (asset: Asset<C>, k: Deed<C>(asset, v))` -/
def create : FnSig KTm KTy :=
  { generic := generic [("v", C)]
    erased := true
    needs := [{ name := "h", ty := .ty (valid C w (v "v")) }]
    gives := [("asset", .ty (asset C)), ("k", deed C w (v "asset") (v "v"))] }

/-- `split<C; x, a, b>(k: Deed<C>(x, join(a, b))) -> (Deed<C>(x, a), Deed<C>(x, b))` -/
def split : FnSig KTm KTy :=
  { generic := generic [("x", asset C), ("a", C), ("b", C)]
    erased := true
    needs := [owned "k" (deed C w (v "x") (join C w (v "a") (v "b")))]
    gives := [("first", deed C w (v "x") (v "a")), ("second", deed C w (v "x") (v "b"))] }

/-- `join<C; x, a, b>(Deed<C>(x, a), Deed<C>(x, b)) -> Deed<C>(x, join(a, b))` -/
def joinRule : FnSig KTm KTy :=
  { generic := generic [("x", asset C), ("a", C), ("b", C)]
    erased := true
    needs := [owned "first" (deed C w (v "x") (v "a")), owned "second" (deed C w (v "x") (v "b"))]
    gives := [("k", deed C w (v "x") (join C w (v "a") (v "b")))] }

/-- `validate<C; x, a>(&Deed<C>(x, a)) -> @valid(a)` -/
def validate : FnSig KTm KTy :=
  { generic := generic [("x", asset C), ("a", C)]
    erased := true
    needs := [shared "k" (deed C w (v "x") (v "a"))]
    gives := [("h", .ty (valid C w (v "a")))] }

/-- `update<C; x, a, b>(Deed<C>(x, a), frame) -> Deed<C>(x, b)`, where
`frame : forall f, valid(join(a, f)) ==> valid(join(b, f))`. -/
def update : FnSig KTm KTy :=
  let framed (s : KTm) : KTm := valid C w (join C w s (.bound 0))
  { generic := generic [("x", asset C), ("a", C), ("b", C)]
    erased := true
    needs := [owned "k" (deed C w (v "x") (v "a")),
      { name := "frame", ty := .ty (.pi C (.pi (framed (v "a")) (valid C w (join C w (v "b") (.bound 1))))) }]
    gives := [("k2", deed C w (v "x") (v "b"))] }

/-- `validate_two<C; x, a, b>(&Deed<C>(x, a), &Deed<C>(x, b), ne: @(a !== b)) -> @valid(join(a, b))` -/
def validateTwo : FnSig KTm KTy :=
  { generic := generic [("x", asset C), ("a", C), ("b", C)]
    erased := true
    needs := [shared "first" (deed C w (v "x") (v "a")), shared "second" (deed C w (v "x") (v "b")),
      { name := "ne", ty := .ty (.pi (eq C (v "a") (v "b")) (c "False")) }]
    gives := [("h", .ty (valid C w (join C w (v "a") (v "b"))))] }

/-- `cast` on a deed (`fn.erase.generated`, `perm.index-eq`): a deed at
indices proved equal to its own.
`cast<C; x, a, y, b>(k: Deed<C>(x, a), @(x === y), @(a === b)) -> Deed<C>(y, b)` -/
def cast : FnSig KTm KTy :=
  { generic := generic [("x", asset C), ("a", C), ("y", asset C), ("b", C)]
    erased := true
    needs := [owned "k" (deed C w (v "x") (v "a")),
      { name := "asset", ty := .ty (eq (asset C) (v "x") (v "y")) },
      { name := "stake", ty := .ty (eq C (v "a") (v "b")) }]
    gives := [("k2", deed C w (v "y") (v "b"))] }

/-- The whole trusted interface to deeds (`perm.rules`), under the names
`std` gives them. -/
def rules : List (String × FnSig KTm KTy) :=
  [("Deed::create", create), ("Deed::split", split), ("Deed::join", joinRule),
   ("Deed::validate", validate), ("Deed::update", update), ("Deed::validate_two", validateTwo)]

/-- A program with the deed rules. `Deed` is not declared `!Discard`, so a
deed is move-only and may be dropped (`perm.value`); `valid_part` is the
law that keeps `perm.invariant` when one is. -/
def withDeeds (P : Program) : Program :=
  { P with
    definitions := assetDefinition :: charterDefinitions P.env ++ P.definitions
    traits := { name := "Charter", interface := c "Charter" } :: P.traits
    perms := ("Deed", false) :: P.perms
    trusted := rules ++ [("Deed::cast", cast)] ++ P.trusted }

end Proverb.CoreSpec.Kernel.Deeds
