import Proverb.CoreSpec.Kernel
import Proverb.LogicalWitness
import Proverb.GenericLitmus

/-!
# The charter vocabulary and the root `Abort`

What every chapter 13 program of the corpus shares about shares: the
`Asset` family (`perm.asset`), `Charter`'s interface inductive and trait,
and `std`'s root `Abort` with its primitive `abort` (RFC 0080 D24).

Under RFC 0080 a share is no longer a Core form: `std` declares `Share` as a
sealed Phantom struct and its rules as trusted erased functions over it, so
Core sees them as it sees any declarations, and nothing here declares them.
-/
namespace Proverb.CoreSpec.Kernel.Shares
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

private def closed : Except String KTerm → KTm
  | .ok t => embed t
  | .error e => .unrepresented e

/-- `Asset<C>`: one type per carrier, with a key no rule reads
(`perm.asset`). Its shape is `std`'s, so that `std`'s `Asset` binds to it
by language item; a source program cannot build one, since the key is
private to `std::perm` and nothing there builds one. -/
def assetInductive : ProofKernel.Inductive :=
  let u := ProofKernel.Univ.param 0
  { name := "Asset", levelParams? := some 1, params := 1, type := .pi (.sort u) (.sort 1)
    ctors := [{ name := "Asset.mk"
                type := .pi (.sort u) (.pi (.constant "Nat" []) (.app (.constant "Asset" [u]) (.bound 1))) }] }

def asset (C : KTm) : KTm := .app (c "Asset" [1]) C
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

/-- The fields of `Charter`'s interface in order, `join`, `valid`, `empty`
and the five laws, as `LogicalWitness.charterInterface` lays them out: each
in the context of the carrier and the fields before it. -/
def charterFieldTypes : List KTerm :=
  let rec fields : KTerm → List KTerm
    | .app (.app (.constant "PSigma" _) domain) (.lam _ rest) => domain :: fields rest
    | _ => []
  match LogicalWitness.charterInterface with
  | .lam _ body => fields body
  | _ => []

/-- The only indexed constant in a law is equality on the carrier. -/
private def charterFieldAt (u : ProofKernel.Univ) : KTerm → KTerm
  | .constant "Eq" _ => .constant "Eq" [u]
  | .app f a => .app (charterFieldAt u f) (charterFieldAt u a)
  | .pi d b => .pi (charterFieldAt u d) (charterFieldAt u b)
  | t => t

/-- `Charter`'s interface as elaboration builds a trait's (`Program.interfaceAt`):
the one-constructor inductive `Charter.interface C` over the carrier, its
constructor `mk` taking the fields in order. `std`'s `Charter`, bound to it
by its language item, must elaborate to this declaration exactly. -/
def charterInductive : ProofKernel.Inductive :=
  let u := ProofKernel.Univ.param 0
  let fields := charterFieldTypes.map (charterFieldAt u)
  let result : KTerm := .app (.constant "Charter.interface" [u]) (.bound fields.length)
  { name := "Charter.interface", levelParams? := some 1, params := 1, type := .pi (.sort u) (.sort u)
    ctors := [{ name := "Charter.interface.mk"
                type := .pi (.sort u) (fields.foldr .pi result) }] }

/-- A field type with `C` for the carrier, bound `j` binders out. -/
private def withCarrier (C : KTm) : Nat → KTerm → KTm
  | j, .bound i => if i == j then C else .bound i
  | j, .app f a => .app (withCarrier C j f) (withCarrier C j a)
  | j, .lam d b => .lam (withCarrier C j d) (withCarrier C (j + 1) b)
  | j, .pi d b => .pi (withCarrier C j d) (withCarrier C (j + 1) b)
  | _, t => embed t

/-- Field `k` of `w`, a witness of `Charter` for `C`, by the recursor, as
elaboration projects a trait member from its interface. `k` is a field
whose type mentions no field before it (`join`, `valid` or `empty`). -/
def project (C w : KTm) (k : Nat) : KTm :=
  let domains := charterFieldTypes.mapIdx fun j t => withCarrier C j t
  let minor := domains.foldr .lam (.bound (domains.length - 1 - k))
  let motive := KTm.lam (.app (c "Charter.interface" [1]) C) (withCarrier C k (charterFieldTypes[k]!))
  apps (c "Charter.interface.rec" [1, 1]) [C, motive, minor, w]

/-- The type of a witness of `Charter` for the carrier `C`. -/
def charter (C : KTm) : KTm := .app (c "Charter.interface" [1]) C
def join (C w a b : KTm) : KTm := apps (project C w 0) [a, b]
def valid (C w a : KTm) : KTm := .app (project C w 1) a

/-- A witness of `Charter` for `C` from its fields, in order. -/
def charterWitness (C : KTerm) (fields : List KTerm) : KTerm :=
  (C :: fields).foldl .app (.constant "Charter.interface.mk" [1])

/-- The `Charter` trait: its interface is `Charter.interface` at the
receiver. -/
def charterTrait : TraitDecl :=
  let u := ProofKernel.Univ.param 0
  { name := "Charter", maybeLocal := true, markedParams := ["Self"]
    interface := .lam (.sort u) (.app (c "Charter.interface" [u]) (.bound 0)) }

/-! ## Type keys (`logic.typeid`)

`foundation`'s `TypeId` and `Typed`, bound to these by their language
items, must elaborate to them exactly (`core.check.bound`). -/

/-- A type's key: a tree of numbers (`Kernel.typeIdOf`). -/
def typeIdInductive : ProofKernel.Inductive :=
  let K : KTerm := .constant "TypeId" []
  { name := "TypeId", params := 0, type := .sort 1
    ctors := [{ name := "TypeId.Atom", type := .pi (.constant "Nat" []) K },
              { name := "TypeId.App", type := .pi K (.pi K K) }] }

/-- `Typed`'s interface: one field, the receiver's key. -/
def typedInductive : ProofKernel.Inductive :=
  { name := "Typed.interface", params := 1, type := .pi (.sort 1) (.sort 1)
    ctors := [{ name := "Typed.interface.mk"
                type := .pi (.sort 1) (.pi (.constant "TypeId" [])
                  (.app (.constant "Typed.interface" []) (.bound 1))) }] }

/-- The `Typed` trait: its interface is `Typed.interface` at the receiver.
Core gives its witness at a type from the type itself (`Kernel.evDict`);
no implementation names it. -/
def typedTrait : TraitDecl :=
  { name := "Typed", interface := .lam (.sort 1) (.app (c "Typed.interface") (.bound 0))
    maybeLocal := true }

/-- A program with type keys: `TypeId` and `Typed`. -/
def withTypeIds (P : Program) : Program :=
  { P with
    inductives := typeIdInductive :: typedInductive :: P.inductives
    traits := typedTrait :: P.traits }

/-- A program with the charter vocabulary: `Asset` and `Charter`. -/
def withCharters (P : Program) : Program :=
  { P with
    inductives := assetInductive :: charterInductive :: P.inductives
    -- nothing but `std`'s share rules supplies an asset or reads its key
    reserved := "Asset" :: P.reserved
    traits := charterTrait :: P.traits }

/-- The witnesses of `Charter` for `Bool` and `()` the corpus uses, as
kernel definitions `Charter.bool` and `Charter.unit`. -/
def withWitnesses (P : Program) : Program :=
  let charterAt (carrier : KTerm) : KTerm := .app (.constant "Charter.interface" [1]) carrier
  let bool : KTerm := .constant "Bool" []
  let unit : KTerm := .constant "PUnit" [1]
  { P with definitions := P.definitions ++
      [named P.env "Charter.bool" (.ok (charterWitness bool GenericLitmus.boolCharterFields))
         (some (charterAt bool)),
       named P.env "Charter.unit" (.ok (charterWitness unit GenericLitmus.unitCharterFields))
         (some (charterAt unit))] }

/-! ## `abort` (RFC 0080 D24) -/

/-- `std`'s root `Abort`: a Phantom struct sealed to `std`, so no program
builds one; the program's entry gets it. -/
def abortDecl : StructDecl :=
  { name := "Abort", fields := [("_seal", .tuple [])], plain := true, phantom := true, sealed := some "std" }
def abortTy : CTy KTm KTy := .named "Abort" [] [] []
/-- `std`'s trusted `abort(_: &Abort) -> !`, the primitive `abort`. -/
def abortSig : FnSig KTm KTy :=
  { params := [("_", .shr, abortTy)], ret := .owned .never, intrinsic := some .abort, module := some "std" }
/-- `stop := abort(&ab); case stop {}`: the call returns `!`, and the empty
`case` ends the path. -/
def abortCall (ab : String) : Stmt KTm KTy :=
  .var "stop" .never (.assign (.loc "stop") (.call { callee := .fn "abort" } [.shr (.loc ab)] [] [] [])
    (.case (.move (.loc "stop")) "stopped" []))

end Proverb.CoreSpec.Kernel.Shares
