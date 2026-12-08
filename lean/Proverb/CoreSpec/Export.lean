import Lean.Data.Json
import Proverb.CoreSpec.Kernel

/-!
# The chapter 13 form as JSON

One JSON shape for a `Kernel.Program`, for comparing the compiler's core
with `CoreSpec.Kernel` (question 7 of `issues/core-conformance-stages.md`).
Every instance is derived: a structure is an object of its fields, a
constructor with arguments is an object with the constructor's name as its
one key, and a constructor with none is its name. That is the externally
tagged form serde derives for the same declarations in Rust.

The environment of the kernel is not part of the form; the reader supplies
it.
-/
namespace Proverb.CoreSpec
open Lean (ToJson FromJson)

deriving instance ToJson, FromJson for Mode, Len, CTy, Const, Place, Operand, Arg, LArg, Callee,
  Target, RVal, Stmt, NeedsParam, TyParam, Result, FnSig, StepSig

namespace Kernel

open Lean (Json toJson fromJson?)

private def tagged (ctor : String) (fields : List (String × Json)) : Json :=
  Json.mkObj [(ctor, Json.mkObj fields)]

/- The term family is written by hand: a list of terms is an array, and
the fields of a shape an array of pairs. -/
mutual
partial def KTm.toJson : KTm → Json
  | .var x => tagged "var" [("x", x)]
  | .bound i => tagged "bound" [("i", i)]
  | .sort u => tagged "sort" [("u", u)]
  | .const name levels => tagged "const" [("name", name), ("levels", Lean.toJson levels)]
  | .app f a => tagged "app" [("f", f.toJson), ("a", a.toJson)]
  | .lam d b => tagged "lam" [("domain", d.toJson), ("body", b.toJson)]
  | .pi d b => tagged "pi" [("domain", d.toJson), ("body", b.toJson)]
  | .letE A v b => tagged "letE" [("ty", A.toJson), ("value", v.toJson), ("body", b.toJson)]
  | .nat n => tagged "nat" [("n", n)]
  | .field t f => tagged "field" [("t", t.toJson), ("f", f)]
  | .setField t f v => tagged "setField" [("t", t.toJson), ("f", f), ("v", v.toJson)]
  | .record s vs =>
    tagged "record" [("s", s.toJson), ("values", Json.arr (vs.toList.map KTm.toJson).toArray)]
  | .isBool t b => tagged "isBool" [("t", t.toJson), ("value", b)]
  | .shapeTy s => tagged "shapeTy" [("s", s.toJson)]
  | .unrepresented what => tagged "unrepresented" [("what", what)]
partial def Shape.toJson : Shape → Json
  | .scalar A => tagged "scalar" [("type", A.toJson)]
  | .record n fs =>
    tagged "record" [("name", n), ("fields", Json.arr
      (fs.toList.map fun e => Json.arr #[e.1, e.2.toJson]).toArray)]
end

mutual
partial def KTm.fromJson (j : Json) : Except String KTm := do
  let .obj kvs := j | throw "a term is an object"
  let [(ctor, v)] := kvs.toList | throw "a term has one constructor"
  let tm (k : String) : Except String KTm := do KTm.fromJson (← v.getObjVal? k)
  match ctor with
  | "var" => return .var (← v.getObjValAs? String "x")
  | "bound" => return .bound (← v.getObjValAs? Nat "i")
  | "sort" => return .sort (← v.getObjValAs? Nat "u")
  | "const" => return .const (← v.getObjValAs? String "name") (← v.getObjValAs? (List Nat) "levels")
  | "app" => return .app (← tm "f") (← tm "a")
  | "lam" => return .lam (← tm "domain") (← tm "body")
  | "pi" => return .pi (← tm "domain") (← tm "body")
  | "letE" => return .letE (← tm "ty") (← tm "value") (← tm "body")
  | "nat" => return .nat (← v.getObjValAs? Nat "n")
  | "field" => return .field (← tm "t") (← v.getObjValAs? String "f")
  | "setField" => return .setField (← tm "t") (← v.getObjValAs? String "f") (← tm "v")
  | "record" =>
    let values ← (← v.getObjValAs? (Array Json) "values").toList.mapM KTm.fromJson
    return .record (← Shape.fromJson (← v.getObjVal? "s")) (.ofList values)
  | "isBool" => return .isBool (← tm "t") (← v.getObjValAs? Bool "value")
  | "shapeTy" => return .shapeTy (← Shape.fromJson (← v.getObjVal? "s"))
  | "unrepresented" => return .unrepresented (← v.getObjValAs? String "what")
  | other => throw s!"no term constructor {other}"
partial def Shape.fromJson (j : Json) : Except String Shape := do
  let .obj kvs := j | throw "a shape is an object"
  let [(ctor, v)] := kvs.toList | throw "a shape has one constructor"
  match ctor with
  | "scalar" => return .scalar (← KTm.fromJson (← v.getObjVal? "type"))
  | "record" =>
    let fields ← (← v.getObjValAs? (Array Json) "fields").toList.mapM fun e => do
      let .arr #[f, s] := e | throw "a field is a pair"
      return ((← fromJson? f : String), ← Shape.fromJson s)
    return .record (← v.getObjValAs? String "name") (.ofList fields)
  | other => throw s!"no shape constructor {other}"
end

instance : ToJson KTm := ⟨KTm.toJson⟩
instance : FromJson KTm := ⟨KTm.fromJson⟩
instance : ToJson Shape := ⟨Shape.toJson⟩
instance : FromJson Shape := ⟨Shape.fromJson⟩
instance : ToJson KTms := ⟨fun ts => toJson ts.toList⟩
instance : FromJson KTms := ⟨fun j => (fromJson? j : Except String (List KTm)).map KTms.ofList⟩
deriving instance ToJson, FromJson for KTy, StructDecl, TraitDecl, Impl, PermRecord

/-- A program without the kernel's environment. -/
structure Exported where
  definitions : List ProofKernel.Definition := []
  structs : List StructDecl := []
  traits : List TraitDecl := []
  impls : List Impl := []
  perms : List (String × Bool) := []
  records : List PermRecord := []
  fns : List (String × FnSig KTm KTy) := []
  steps : List (String × StepSig KTy) := []
  stepDefs : List (String × StepSig KTy × Option (Stmt KTm KTy)) := []
  bodies : List (String × Stmt KTm KTy) := []
  deriving ToJson, FromJson

def Program.exported (P : Program) : Exported :=
  { definitions := P.definitions, structs := P.structs, traits := P.traits, impls := P.impls
    perms := P.perms, records := P.records, fns := P.fns, steps := P.steps
    stepDefs := P.stepDefs, bodies := P.bodies }

def Exported.program (env : Lean.Environment) (E : Exported) : Program :=
  { env, definitions := E.definitions, structs := E.structs, traits := E.traits, impls := E.impls
    perms := E.perms, records := E.records, fns := E.fns, steps := E.steps
    stepDefs := E.stepDefs, bodies := E.bodies }

/-- The program written as JSON text and read back. -/
def Program.reread (P : Program) : Except String Program := do
  let json ← Json.parse (toJson P.exported).compress
  return (← (fromJson? json : Except String Exported)).program P.env

end Kernel
end Proverb.CoreSpec
