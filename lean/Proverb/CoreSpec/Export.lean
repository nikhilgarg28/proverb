import Lean.Data.Json
import Proverb.CoreSpec.Kernel

/-!
# The chapter 13 form as JSON

One JSON shape for a `Kernel.Program`, for comparing the compiler's core
with `CoreSpec.Kernel` (question 7 of `issues/core-conformance-stages.md`).
Every instance but `Const`'s is derived (an integer's value is a decimal
string there): a structure is an object of its fields, a
constructor with arguments is an object with the constructor's name as its
one key, and a constructor with none is its name. That is the externally
tagged form serde derives for the same declarations in Rust.

The environment of the kernel is not part of the form; the reader supplies
it.
-/
namespace Proverb.CoreSpec
open Lean (ToJson FromJson Json toJson)

/-- A constant's JSON form. An integer's value is a decimal string, so a
value beyond 64 bits survives a reader that holds JSON numbers as floats. -/
instance : ToJson Const where
  toJson
    | .int value width signed size =>
      let fields : List (String × Json) := [("signed", toJson signed),
        ("value", toJson (toString value)), ("width", toJson width)]
      let fields := if size then fields ++ [("size", toJson true)] else fields
      Json.mkObj [("int", Json.mkObj fields)]
    | .bool value => Json.mkObj [("bool", Json.mkObj [("value", toJson value)])]
    | .char scalar => Json.mkObj [("char", Json.mkObj [("scalar", toJson scalar)])]
    | .unit => "unit"
    | .str value => Json.mkObj [("str", Json.mkObj [("value", toJson value)])]

instance : FromJson Const where
  fromJson? j := do
    if j == "unit" then return .unit
    if let .ok o := j.getObjVal? "int" then
      let text ← o.getObjValAs? String "value"
      let some value := text.toInt? | throw s!"not an integer: {text}"
      let size := (o.getObjValAs? Bool "size").toOption.getD false
      return .int value (← o.getObjValAs? Nat "width") (← o.getObjValAs? Bool "signed") size
    if let .ok o := j.getObjVal? "bool" then return .bool (← o.getObjValAs? Bool "value")
    if let .ok o := j.getObjVal? "char" then return .char (← o.getObjValAs? Nat "scalar")
    if let .ok o := j.getObjVal? "str" then return .str (← o.getObjValAs? String "value")
    throw "not a constant"

/-- The marks of a trait value's binder are written as whether it is
`?Discard` alone, unless it is `?Send` too, so programs that do not use the
mark keep their form. -/
instance : ToJson BinderMarks where
  toJson m := if m.maybeLocal then
      Json.mkObj [("maybeLinear", m.maybeLinear), ("maybeLocal", true)]
    else m.maybeLinear

instance : FromJson BinderMarks where
  fromJson? j := match j with
    | .bool maybeLinear => return { maybeLinear }
    | j => return { maybeLinear := ← j.getObjValAs? Bool "maybeLinear", maybeLocal := ← j.getObjValAs? Bool "maybeLocal" }

deriving instance ToJson, FromJson for ArithOp, CmpOp, OpMode, BitsOp, BytesOp, MemOp, Order, AtomicOp, Intrinsic, Mode, Len, CTy
deriving instance ToJson, FromJson for Ev, Form

/-- A tuple type's `proofs` (RFC 0081) is left out when empty, as is the form
of a type of the logic when it is `plain` (`core.type.logical`), so other
programs keep their form: `strip` removes an empty one throughout a
written type, `withProofs` puts one back throughout a type being read. -/
partial def tupleProofs (put : Bool) : Lean.Json → Lean.Json
  | .arr xs => .arr (xs.map (tupleProofs put))
  | .obj kvs =>
    let kvs : Std.TreeMap.Raw String Lean.Json compare := kvs.foldl (init := kvs) fun acc k v => acc.insert k (tupleProofs put v)
    -- a tuple's empty `proofs`, and a named or associated type's empty
    -- `evidence` (RFC 0089)
    let absent := [("tuple", "proofs", Lean.Json.arr #[]), ("named", "evidence", .arr #[]),
      ("assoc", "evidence", .arr #[]), ("logical", "form", "plain")]
    let kvs := absent.foldl (init := kvs)
      fun kvs (ctor, field, empty) =>
        match kvs.get? ctor with
        | some (.obj fs) =>
          let fs := if put then (if fs.contains field then fs else fs.insert field empty)
            else (if fs.get? field == some empty then fs.erase field else fs)
          kvs.insert ctor (.obj fs)
        | _ => kvs
    -- Lean triples nest pairs. The wire form keeps two entries for
    -- bounds without equations, adding a third only when needed.
    let bound : Lean.Json → Lean.Json := fun j =>
      match put, j with
      | true, .arr #[n, args] => .arr #[n, .arr #[args, .arr #[]]]
      | true, .arr #[n, args, eqs] => .arr #[n, .arr #[args, eqs]]
      | false, .arr #[n, .arr #[args, .arr #[]]] => .arr #[n, args]
      | false, .arr #[n, .arr #[args, eqs]] => .arr #[n, args, eqs]
      | _, _ => j
    let binder : Lean.Json → Lean.Json := fun j =>
      match j with
      | .arr #[.arr bs, m] => .arr #[.arr (bs.map bound), m]
      | _ => j
    let kvs := match kvs.get? "any" with
      | some (.obj fs) => match fs.get? "binders" with
        | some (.arr bs) => kvs.insert "any" (.obj (fs.insert "binders" (.arr (bs.map binder))))
        | _ => kvs
      | _ => kvs
    .obj kvs
  | j => j

instance (priority := high) {Tm L : Type} [ToJson Tm] [ToJson L] : ToJson (CTy Tm L) where
  toJson t := tupleProofs false (instToJsonCTy.toJson t)

instance (priority := high) {Tm L : Type} [FromJson Tm] [FromJson L] : FromJson (CTy Tm L) where
  fromJson? j := instFromJsonCTy.fromJson? (tupleProofs true j)

instance (priority := high) {Tm L : Type} [ToJson Tm] [ToJson L] : ToJson (Ev Tm L) where
  toJson e := tupleProofs false (instToJsonEv.toJson e)

instance (priority := high) {Tm L : Type} [FromJson Tm] [FromJson L] : FromJson (Ev Tm L) where
  fromJson? j := instFromJsonEv.fromJson? (tupleProofs true j)

instance (priority := high) {Tm L : Type} [ToJson Tm] [ToJson L] : ToJson (Form Tm L) where
  toJson f := tupleProofs false (instToJsonForm.toJson f)

instance (priority := high) {Tm L : Type} [FromJson Tm] [FromJson L] : FromJson (Form Tm L) where
  fromJson? j := instFromJsonForm.fromJson? (tupleProofs true j)

/-- A bound with no arguments, indices or bindings is written as its trait's
name; an empty list of any of them is left out. -/
instance {Tm L : Type} [ToJson Tm] [ToJson L] : ToJson (Bound Tm L) where
  toJson b := if b.args.isEmpty && b.indices.isEmpty && b.bindings.isEmpty then Lean.toJson b.trait
    else Lean.Json.mkObj ([("trait", Lean.toJson b.trait)] ++
      (if b.args.isEmpty then [] else [("args", Lean.toJson b.args)]) ++
      (if b.indices.isEmpty then [] else [("indices", Lean.toJson b.indices)]) ++
      (if b.bindings.isEmpty then [] else [("bindings", Lean.toJson b.bindings)]))

instance {Tm L : Type} [FromJson Tm] [FromJson L] : FromJson (Bound Tm L) where
  fromJson? j := match j.getStr? with
    | .ok trait => pure { trait }
    | .error _ => do
      let trait ← j.getObjValAs? String "trait"
      let args := (j.getObjValAs? (List (CTy Tm L)) "args").toOption.getD []
      let indices := (j.getObjValAs? (List Tm) "indices").toOption.getD []
      let bindings := (j.getObjValAs? (List (String × CTy Tm L)) "bindings").toOption.getD []
      pure { trait, args, indices, bindings }

/-- A listed place is the pair `[x, v]`, or `[x, v, t]` when its variable
is defined as `t`, so joins that define nothing keep their form. A field
`x.f` below the local is `[x, f]`. -/
instance {Tm : Type} [ToJson Tm] : ToJson (Listed Tm) where
  toJson xv :=
    let at_ := if xv.fields.isEmpty then toJson xv.place else toJson (xv.place :: xv.fields)
    match xv.value with
    | none => Json.arr #[at_, toJson xv.var]
    | some t => Json.arr #[at_, toJson xv.var, toJson t]

instance {Tm : Type} [FromJson Tm] : FromJson (Listed Tm) where
  fromJson? j := do
    let path (x : Json) : Except String (String × List String) :=
      match x with
      | .str x => pure (x, [])
      | x => do
        let place :: fields := (← Lean.fromJson? x : List String)
          | throw "a listed place names no local"
        pure (place, fields)
    let xs ← j.getArr?
    match xs.toList with
    | [x, v] => do
      let (place, fields) ← path x
      pure { place, fields, var := ← Lean.fromJson? v }
    | [x, v, t] => do
      let (place, fields) ← path x
      pure { place, fields, var := ← Lean.fromJson? v, value := some (← Lean.fromJson? t) }
    | _ => throw "a listed place is not a pair or a triple"

/-- A step of a shape is the number of components it joins, 0 for a place.
An empty tuple and a `Merged` are written by name. -/
instance : ToJson Join where
  toJson
    | .place => toJson 0
    | .tuple 0 => .str "unit"
    | .tuple n => toJson n
    | .merged => .str "merged"

instance : FromJson Join where
  fromJson?
    | .str "unit" => pure (.tuple 0)
    | .str "merged" => pure .merged
    | j => do
      let n : Nat ← Lean.fromJson? j
      pure (if n = 0 then .place else .tuple n)

deriving instance ToJson, FromJson for Place, Operand
deriving instance ToJson, FromJson for AddrSum

instance {Tm LT : Type} [ToJson Tm] [ToJson LT] : ToJson (MemAddr Tm LT) where
  toJson a := .mkObj [("sum", toJson a.toAddrSum), ("proof", toJson a.proof)]

instance {Tm LT : Type} [FromJson Tm] [FromJson LT] : FromJson (MemAddr Tm LT) where
  fromJson? j := do
    let sum : AddrSum Tm LT ← j.getObjValAs? _ "sum"
    pure { toAddrSum := sum, proof := ← j.getObjValAs? _ "proof" }
deriving instance ToJson, FromJson for Arg, LArg, Callee,
  Target, RVal

/-- A tuple with no type and no logical components (not a dependent tuple,
RFC 0081) is written without those fields, so other programs keep their
form. -/
instance (priority := high) {Tm L : Type} [ToJson Tm] [ToJson L] : ToJson (RVal Tm L) where
  toJson r := match r, instToJsonRVal.toJson r with
    | .tuple _ ty logical, .obj kvs => match kvs.get? "tuple" with
      | some (.obj fs) =>
        let fs := if ty.isNone then fs.erase "ty" else fs
        let fs := if logical.isEmpty then fs.erase "logical" else fs
        .obj (kvs.insert "tuple" (.obj fs))
      | _ => .obj kvs
    | _, j => j

instance (priority := high) {Tm L : Type} [FromJson Tm] [FromJson L] : FromJson (RVal Tm L) where
  fromJson? j := match j with
    | .obj kvs => match kvs.get? "tuple" with
      | some (.obj fs) =>
        let fs := if fs.contains "ty" then fs else fs.insert "ty" .null
        let fs := if fs.contains "logical" then fs else fs.insert "logical" (.arr #[])
        instFromJsonRVal.fromJson? (.obj (kvs.insert "tuple" (.obj fs)))
      | _ => instFromJsonRVal.fromJson? j
    | _ => instFromJsonRVal.fromJson? j

deriving instance ToJson, FromJson for LabelHead
deriving instance ToJson, FromJson for NeedsParam

/-- An entry that is no pointer of a parameter's place, or no form of an
operand, is written without the field, so programs that name none keep their
form. -/
instance (priority := high) {L : Type} [ToJson L] : ToJson (NeedsParam L) where
  toJson q := match instToJsonNeedsParam.toJson q with
    | .obj kvs =>
      let kvs := if q.place.isNone then kvs.erase "place" else kvs
      .obj (if q.form.isNone then kvs.erase "form" else kvs)
    | j => j

instance (priority := high) {L : Type} [FromJson L] : FromJson (NeedsParam L) where
  fromJson? j := match j with
    | .obj kvs =>
      let given (k : String) (kvs) := if kvs.contains k then kvs else kvs.insert k .null
      instFromJsonNeedsParam.fromJson? (.obj (given "place" (given "form" kvs)))
    | _ => instFromJsonNeedsParam.fromJson? j

deriving instance ToJson, FromJson for Stmt, TyParam, Result

/-- A type parameter not bounded `Phantom` or not marked `?Send` is written
without that field, as is one that is not a const parameter or stands for no
foreign object, so programs that use none of these keep their form. -/
instance (priority := high) {Tm L : Type} [ToJson Tm] [ToJson L] : ToJson (TyParam Tm L) where
  toJson q := match instToJsonTyParam.toJson q with
    | .obj kvs =>
      let kvs := if q.byteExtent then kvs else kvs.erase "byteExtent"
      let kvs := if q.anyLevel then kvs else kvs.erase "anyLevel"
      let kvs := if q.phantom then kvs else kvs.erase "phantom"
      let kvs := if q.maybeLocal then kvs else kvs.erase "maybeLocal"
      let kvs := if q.const then kvs else kvs.erase "const"
      .obj (if q.maybeForeign then kvs else kvs.erase "maybeForeign")
    | j => j

instance (priority := high) {Tm L : Type} [FromJson Tm] [FromJson L] : FromJson (TyParam Tm L) where
  fromJson? j := match j with
    | .obj kvs => instFromJsonTyParam.fromJson? (.obj (["anyLevel", "phantom", "const", "byteExtent", "maybeForeign", "maybeLocal"].foldl (init := kvs)
        fun kvs f => if kvs.contains f then kvs else kvs.insert f (.bool false)))
    | _ => instFromJsonTyParam.fromJson? j

-- derived after the type parameter instances above, so a signature's
-- parameters are written through them
deriving instance ToJson, FromJson for Instruction
deriving instance ToJson, FromJson for Register
deriving instance ToJson, FromJson for FnSig

/-- A signature with no `Closed` parameter is written without the field,
so programs that do not use trait values keep their form. -/
instance (priority := high) {Tm L : Type} [ToJson Tm] [ToJson L] : ToJson (FnSig Tm L) where
  toJson s :=
    let j : Lean.Json := match instToJsonFnSig.toJson s, s.closed with
      | .obj kvs, [] => .obj (kvs.erase "closed")
      | j, _ => j
    let j := match j, s.module with
      | .obj kvs, none => Lean.Json.obj (kvs.erase "module")
      | j, _ => j
    match j, s.instruction with
    | .obj kvs, none => .obj (kvs.erase "instruction")
    | j, _ => j

instance (priority := high) {Tm L : Type} [FromJson Tm] [FromJson L] : FromJson (FnSig Tm L) where
  fromJson? j := match j with
    | .obj kvs =>
      let kvs := if kvs.contains "closed" then kvs else kvs.insert "closed" (.arr #[])
      let kvs := if kvs.contains "module" then kvs else kvs.insert "module" .null
      let kvs := if kvs.contains "instruction" then kvs else kvs.insert "instruction" .null
      instFromJsonFnSig.fromJson? (.obj kvs)
    | _ => instFromJsonFnSig.fromJson? j

namespace Kernel

open Lean (Json toJson fromJson?)

private def tagged (ctor : String) (fields : List (String × Json)) : Json :=
  Json.mkObj [(ctor, Json.mkObj fields)]

/- The term family is written by hand: a list of terms is an array, the
fields of a shape an array of pairs, and a numeral a string of digits, as
in the kernel's own form, since it may exceed 64 bits. -/
mutual
partial def KTm.toJson : KTm → Json
  | .var x => tagged "var" [("x", x)]
  | .bound i => tagged "bound" [("i", i)]
  | .sort u => tagged "sort" [("u", Lean.toJson u)]
  | .const name levels => tagged "const" [("name", name), ("levels", Lean.toJson levels)]
  | .app f a => tagged "app" [("f", f.toJson), ("a", a.toJson)]
  | .lam d b => tagged "lam" [("domain", d.toJson), ("body", b.toJson)]
  | .pi d b => tagged "pi" [("domain", d.toJson), ("body", b.toJson)]
  | .letE A v b => tagged "letE" [("ty", A.toJson), ("value", v.toJson), ("body", b.toJson)]
  | .nat n => tagged "nat" [("n", toString n)]
  | .field t f => tagged "field" [("t", t.toJson), ("f", f)]
  | .setField t f v => tagged "setField" [("t", t.toJson), ("f", f), ("v", v.toJson)]
  | .record s vs =>
    tagged "record" [("s", s.toJson), ("values", Json.arr (vs.toList.map KTm.toJson).toArray)]
  | .variant s v vs =>
    tagged "variant" [("s", s.toJson), ("v", v), ("values", Json.arr (vs.toList.map KTm.toJson).toArray)]
  | .isBool t b => tagged "isBool" [("t", t.toJson), ("value", b)]
  | .shapeTy s => tagged "shapeTy" [("s", s.toJson)]
  | .cases s t R u arms =>
    tagged "cases" ([("s", s.toJson), ("t", t.toJson), ("r", R.toJson)] ++
      (if u == 1 then [] else [("u", toJson u)]) ++
      [("arms", Json.arr (arms.toList.map KTm.toJson).toArray)])
  | .model t R => tagged "model" [("t", t.toJson), ("r", R.toJson)]
  | .unrepresented what => tagged "unrepresented" [("what", what)]
  | .hole id => tagged "hole" [("id", id)]
  | .now id x => tagged "now" [("id", id), ("x", x)]
partial def Shape.toJson : Shape → Json
  | .scalar A => tagged "scalar" [("type", A.toJson)]
  | .proof A => tagged "proof" [("prop", A.toJson)]
  | .record n fs =>
    tagged "record" [("name", n), ("fields", Json.arr
      (fs.toList.map fun e => Json.arr #[e.1, e.2.toJson]).toArray)]
  | .named n args =>
    tagged "named" [("name", n), ("args", Json.arr (args.toList.map KTm.toJson).toArray)]
end

mutual
partial def KTm.fromJson (j : Json) : Except String KTm := do
  let .obj kvs := j | throw "a term is an object"
  let [(ctor, v)] := kvs.toList | throw "a term has one constructor"
  let tm (k : String) : Except String KTm := do KTm.fromJson (← v.getObjVal? k)
  match ctor with
  | "var" => return .var (← v.getObjValAs? String "x")
  | "bound" => return .bound (← v.getObjValAs? Nat "i")
  | "sort" => return .sort (← v.getObjValAs? ProofKernel.Univ "u")
  | "const" => return .const (← v.getObjValAs? String "name") (← v.getObjValAs? (List ProofKernel.Univ) "levels")
  | "app" => return .app (← tm "f") (← tm "a")
  | "lam" => return .lam (← tm "domain") (← tm "body")
  | "pi" => return .pi (← tm "domain") (← tm "body")
  | "letE" => return .letE (← tm "ty") (← tm "value") (← tm "body")
  | "nat" =>
    let some n := (← v.getObjValAs? String "n").toNat? | throw "a numeral is a string of digits"
    return .nat n
  | "field" => return .field (← tm "t") (← v.getObjValAs? String "f")
  | "setField" => return .setField (← tm "t") (← v.getObjValAs? String "f") (← tm "v")
  | "record" =>
    let values ← (← v.getObjValAs? (Array Json) "values").toList.mapM KTm.fromJson
    return .record (← Shape.fromJson (← v.getObjVal? "s")) (.ofList values)
  | "variant" =>
    let values ← (← v.getObjValAs? (Array Json) "values").toList.mapM KTm.fromJson
    return .variant (← Shape.fromJson (← v.getObjVal? "s")) (← v.getObjValAs? String "v") (.ofList values)
  | "isBool" => return .isBool (← tm "t") (← v.getObjValAs? Bool "value")
  | "shapeTy" => return .shapeTy (← Shape.fromJson (← v.getObjVal? "s"))
  | "cases" =>
    let arms ← (← v.getObjValAs? (Array Json) "arms").toList.mapM KTm.fromJson
    let u := (v.getObjValAs? ProofKernel.Univ "u").toOption.getD 1
    return .cases (← Shape.fromJson (← v.getObjVal? "s")) (← tm "t") (← tm "r") u (.ofList arms)
  | "model" => return .model (← tm "t") (← tm "r")
  | "unrepresented" => return .unrepresented (← v.getObjValAs? String "what")
  | "hole" => return .hole (← v.getObjValAs? Nat "id")
  | "now" => return .now (← v.getObjValAs? Nat "id") (← v.getObjValAs? String "x")
  | other => throw s!"no term constructor {other}"
partial def Shape.fromJson (j : Json) : Except String Shape := do
  let .obj kvs := j | throw "a shape is an object"
  let [(ctor, v)] := kvs.toList | throw "a shape has one constructor"
  match ctor with
  | "scalar" => return .scalar (← KTm.fromJson (← v.getObjVal? "type"))
  | "proof" => return .proof (← KTm.fromJson (← v.getObjVal? "prop"))
  | "record" =>
    let fields ← (← v.getObjValAs? (Array Json) "fields").toList.mapM fun e => do
      let .arr #[f, s] := e | throw "a field is a pair"
      return ((← fromJson? f : String), ← Shape.fromJson s)
    return .record (← v.getObjValAs? String "name") (.ofList fields)
  | "named" =>
    let args ← (← v.getObjValAs? (Array Json) "args").toList.mapM KTm.fromJson
    return .named (← v.getObjValAs? String "name") (.ofList args)
  | other => throw s!"no shape constructor {other}"
end

instance : ToJson KTm := ⟨KTm.toJson⟩
instance : FromJson KTm := ⟨KTm.fromJson⟩
instance : ToJson Shape := ⟨Shape.toJson⟩
instance : FromJson Shape := ⟨Shape.fromJson⟩
instance : ToJson KTms := ⟨fun ts => toJson ts.toList⟩
instance : FromJson KTms := ⟨fun j => (fromJson? j : Except String (List KTm)).map KTms.ofList⟩
deriving instance ToJson, FromJson for Datum, KTy, OwnModel

/-- A model type whose form is `plain` is written without it. -/
instance (priority := high) : ToJson OwnModel where
  toJson o := match instToJsonOwnModel.toJson o, o.form with
    | .obj kvs, .plain => .obj (kvs.erase "form")
    | j, _ => j

instance (priority := high) : FromJson OwnModel where
  fromJson? j := match j with
    | .obj kvs => instFromJsonOwnModel.fromJson? (.obj (if kvs.contains "form" then kvs else kvs.insert "form" "plain"))
    | _ => instFromJsonOwnModel.fromJson? j

section
/-- A number of a bound is written in text, as a constant is. -/
local instance (priority := high) : ToJson Int where toJson n := toJson (toString n)
local instance (priority := high) : FromJson Int where
  fromJson? j := do
    let text ← j.getStr?
    let some n := text.toInt? | throw s!"not an integer: {text}"
    return n

deriving instance ToJson, FromJson for SpareValues.Compare, BoundOp, NumBound, Condition
end
deriving instance ToJson, FromJson for StructDecl, TraitDecl, Impl, StaticDecl

/-- `shared` is written only when it holds. -/
instance (priority := high) : ToJson StaticDecl where
  toJson s := match instToJsonStaticDecl.toJson s with
    | .obj kvs => .obj (if s.shared then kvs else kvs.erase "shared")
    | j => j

instance (priority := high) : FromJson StaticDecl where
  fromJson? j := match j with
    | .obj kvs => instFromJsonStaticDecl.fromJson?
        (.obj (if kvs.contains "shared" then kvs else kvs.insert "shared" (.bool false)))
    | _ => instFromJsonStaticDecl.fromJson? j

instance (priority := high) : ToJson Impl where
  toJson i := match instToJsonImpl.toJson i with
    | .obj kvs =>
      let kvs := if i.closed.isEmpty then kvs.erase "closed" else kvs
      .obj (if i.argumentEvidence.isEmpty then kvs.erase "argumentEvidence" else kvs)
    | j => j

instance (priority := high) : FromJson Impl where
  fromJson? j := match j with
    | .obj kvs =>
      let kvs := if kvs.contains "closed" then kvs else kvs.insert "closed" (.arr #[])
      instFromJsonImpl.fromJson? (.obj (if kvs.contains "argumentEvidence" then kvs else
        kvs.insert "argumentEvidence" (.arr #[])))
    | _ => instFromJsonImpl.fromJson? j

instance (priority := high) : ToJson TraitDecl where
  toJson t := match instToJsonTraitDecl.toJson t with
    | .obj kvs =>
      let kvs := if t.maybeLinearAssocs.isEmpty then kvs.erase "maybeLinearAssocs" else kvs
      let kvs := if t.paramDecls.isEmpty then kvs.erase "paramDecls" else kvs
      let kvs := if t.markedParams.isEmpty then kvs.erase "markedParams" else kvs
      let kvs := if t.markedAssocs.isEmpty then kvs.erase "markedAssocs" else kvs
      let kvs := if t.copyAssocs.isEmpty then kvs.erase "copyAssocs" else kvs
      let kvs := if t.superDicts.isEmpty then kvs.erase "superDicts" else kvs
      let kvs := if t.lentAssocs.isEmpty then kvs.erase "lentAssocs" else kvs
      let kvs := if t.maybeLocal then kvs else kvs.erase "maybeLocal"
      let kvs := if t.maybeLocalAssocs.isEmpty then kvs.erase "maybeLocalAssocs" else kvs
      let kvs := if t.maybeLinearParams.isEmpty then kvs.erase "maybeLinearParams" else kvs
      let kvs := if t.maybeLocalParams.isEmpty then kvs.erase "maybeLocalParams" else kvs
      .obj (if t.assocBounds.isEmpty then kvs.erase "assocBounds" else kvs)
    | j => j

instance (priority := high) : FromJson TraitDecl where
  fromJson? j := match j with
    | .obj kvs =>
      let kvs := if kvs.contains "assocBounds" then kvs else kvs.insert "assocBounds" (.arr #[])
      let kvs := if kvs.contains "paramDecls" then kvs else kvs.insert "paramDecls" (.arr #[])
      let kvs := if kvs.contains "markedParams" then kvs else kvs.insert "markedParams" (.arr #[])
      let kvs := if kvs.contains "markedAssocs" then kvs else kvs.insert "markedAssocs" (.arr #[])
      let kvs := if kvs.contains "copyAssocs" then kvs else kvs.insert "copyAssocs" (.arr #[])
      let kvs := if kvs.contains "lentAssocs" then kvs else kvs.insert "lentAssocs" (.arr #[])
      let kvs := if kvs.contains "superDicts" then kvs else kvs.insert "superDicts" (.arr #[])
      let kvs := if kvs.contains "maybeLocal" then kvs else kvs.insert "maybeLocal" (.bool false)
      let kvs := ["maybeLocalAssocs", "maybeLinearParams", "maybeLocalParams"].foldl (init := kvs) fun kvs k =>
        if kvs.contains k then kvs else kvs.insert k (.arr #[])
      instFromJsonTraitDecl.fromJson?
        (.obj (if kvs.contains "maybeLinearAssocs" then kvs else kvs.insert "maybeLinearAssocs" (.arr #[])))
    | _ => instFromJsonTraitDecl.fromJson? j

/-- `proofs` is written only when a field is a proof, so other records'
JSON is the same as before proof fields. -/
instance (priority := high) : ToJson StructDecl where
  toJson s := match instToJsonStructDecl.toJson s with
    | .obj kvs =>
      let kvs := if s.fixedLayout then kvs else kvs.erase "fixedLayout"
      let kvs := if s.cAbi then kvs else kvs.erase "cAbi"
      let kvs := if s.conditions.isEmpty then kvs.erase "conditions" else kvs
      let kvs := if s.proofs.isEmpty then kvs.erase "proofs" else kvs
      let kvs := if s.proofIndices.isEmpty then kvs.erase "proofIndices" else kvs
      let kvs := if s.phantom then kvs else kvs.erase "phantom"
      let kvs := if s.coerceField.isSome then kvs else kvs.erase "coerceField"
      let kvs := if s.register.isSome then kvs else kvs.erase "register"
      let kvs := if s.address then kvs else kvs.erase "address"
      let kvs := if s.foreign then kvs else kvs.erase "foreign"
      let kvs := if s.align.isSome then kvs else kvs.erase "align"
      let kvs := if s.merged then kvs else kvs.erase "merged"
      let kvs := if s.derivedDrop then kvs else kvs.erase "derivedDrop"
      let kvs := if s.order.isSome then kvs else kvs.erase "order"
      let kvs := if s.cell.isSome then kvs else kvs.erase "cell"
      let kvs := if s.closed.isEmpty then kvs.erase "closed" else kvs
      .obj (if s.sealed.isSome then kvs else kvs.erase "sealed")
    | j => j

instance (priority := high) : FromJson StructDecl where
  fromJson? j := match j with
    | .obj kvs =>
      let kvs := if kvs.contains "fixedLayout" then kvs else kvs.insert "fixedLayout" (.bool false)
      let kvs := if kvs.contains "cAbi" then kvs else kvs.insert "cAbi" (.bool false)
      let kvs := if kvs.contains "proofs" then kvs else kvs.insert "proofs" (.arr #[])
      let kvs := if kvs.contains "proofIndices" then kvs else kvs.insert "proofIndices" (.arr #[])
      let kvs := if kvs.contains "conditions" then kvs else kvs.insert "conditions" (.arr #[])
      let kvs := if kvs.contains "phantom" then kvs else kvs.insert "phantom" (.bool false)
      let kvs := if kvs.contains "register" then kvs else kvs.insert "register" .null
      let kvs := if kvs.contains "address" then kvs else kvs.insert "address" (.bool false)
      let kvs := if kvs.contains "foreign" then kvs else kvs.insert "foreign" (.bool false)
      let kvs := if kvs.contains "align" then kvs else kvs.insert "align" .null
      let kvs := if kvs.contains "coerceField" then kvs else kvs.insert "coerceField" .null
      let kvs := if kvs.contains "merged" then kvs else kvs.insert "merged" (.bool false)
      let kvs := if kvs.contains "derivedDrop" then kvs else kvs.insert "derivedDrop" (.bool false)
      let kvs := if kvs.contains "order" then kvs else kvs.insert "order" .null
      let kvs := if kvs.contains "cell" then kvs else kvs.insert "cell" .null
      let kvs := if kvs.contains "closed" then kvs else kvs.insert "closed" (.arr #[])
      instFromJsonStructDecl.fromJson?
        (.obj (if kvs.contains "sealed" then kvs else kvs.insert "sealed" .null))
    | _ => instFromJsonStructDecl.fromJson? j

/-- An enum; `union` is written only when it holds, so a plain enum's JSON
is the same as before unions. -/
instance : ToJson EnumDecl where
  toJson d := Json.mkObj ([("name", toJson d.name), ("typeParams", toJson d.typeParams),
    ("variants", toJson d.variants), ("plain", toJson d.plain), ("copy", toJson d.copy),
    ("drop", toJson d.drop), ("model", toJson d.model)] ++
    (if d.derivedDrop then [("derivedDrop", toJson true)] else []) ++
    (if d.linear then [("linear", toJson true)] else []) ++
    (if d.fixedLayout then [("fixedLayout", toJson true)] else []) ++
    (if d.union then [("union", toJson true)] else []) ++
    (d.storage.elim [] fun t => [("storage", toJson t)]) ++
    (if d.inRegister then [("inRegister", toJson true)] else []) ++
    (if d.inMemory then [("inMemory", toJson true)] else []) ++
    (d.tag.elim [] fun t => [("tag", toJson t)]) ++
    (if d.tagValues.isEmpty then [] else [("tagValues", toJson d.tagValues)]) ++
    (if d.phantom then [("phantom", toJson true)] else []) ++
    (if d.closed.isEmpty then [] else [("closed", toJson d.closed)]))

instance : FromJson EnumDecl where
  fromJson? j := do
    let opt {α} [FromJson α] (k : String) (d : α) : Except String α :=
      match j.getObjVal? k with
      | .ok v => fromJson? v
      | .error _ => pure d
    return { name := ← j.getObjValAs? String "name"
             typeParams := ← opt "typeParams" []
             variants := ← j.getObjValAs? (List (String × List Ty)) "variants"
             plain := ← opt "plain" false
             copy := ← opt "copy" false
             drop := ← opt "drop" none
             model := ← opt "model" none
             derivedDrop := ← opt "derivedDrop" false
             linear := ← opt "linear" false
             fixedLayout := ← opt "fixedLayout" false
             union := ← opt "union" false
             storage := ← opt "storage" none
             inRegister := ← opt "inRegister" false
             inMemory := ← opt "inMemory" false
             tag := ← opt "tag" none
             tagValues := ← opt "tagValues" []
             phantom := ← opt "phantom" false
             closed := ← opt "closed" [] }
deriving instance ToJson, FromJson for BoundDecl
deriving instance ToJson, FromJson for ScalarAlign

/-- A program without the kernel's environment. -/
structure Exported where
  pointerWidth? : Option Nat := none
  /-- Written where some scalar is not aligned to its size. -/
  scalarAlign? : Option ScalarAlign := none
  bigEndian? : Option Bool := none
  inductives : List ProofKernel.Inductive := []
  definitions : List ProofKernel.Definition := []
  structs : List StructDecl := []
  enums : List EnumDecl := []
  traits : List TraitDecl := []
  impls : List Impl := []
  fns : List (String × FnSig KTm KTy) := []
  erasedFns : List (String × FnSig KTm KTy × Option (Stmt KTm KTy)) := []
  bodies : List (String × Stmt KTm KTy) := []
  statics : List StaticDecl := []
  bound : List (String × BoundDecl) := []
  reserved : List String := []
  scopeTrait : Option String := none
  scopeTraitMut : Option String := none
  duringTrait? : Option String := none
  duringTraitMut? : Option String := none
  oneThread : Option String := none
  deriving ToJson, FromJson

def Program.exported (P : Program) : Exported :=
  { pointerWidth? := P.pointerWidth?, scalarAlign? := if P.scalarAlign == {} then none else some P.scalarAlign
    bigEndian? := if P.bigEndian then some true else none
    inductives := P.inductives, definitions := P.definitions, structs := P.structs, enums := P.enums, traits := P.traits, impls := P.impls
    fns := P.fns
    erasedFns := P.erasedFns, bodies := P.bodies, statics := P.statics, bound := P.bound, reserved := P.reserved,
    scopeTrait := P.scopeTrait, scopeTraitMut := P.scopeTraitMut
    duringTrait? := P.duringTrait?, duringTraitMut? := P.duringTraitMut?
    oneThread := P.oneThread }

def Exported.program (env : Lean.Environment) (E : Exported) : Program :=
  { env, pointerWidth? := E.pointerWidth?, scalarAlign := E.scalarAlign?.getD {}, bigEndian := E.bigEndian?.getD false
    inductives := E.inductives, definitions := E.definitions, structs := E.structs, enums := E.enums, traits := E.traits, impls := E.impls
    fns := E.fns
    erasedFns := E.erasedFns, bodies := E.bodies, statics := E.statics, bound := E.bound, reserved := E.reserved,
    scopeTrait := E.scopeTrait, scopeTraitMut := E.scopeTraitMut
    duringTrait? := E.duringTrait?, duringTraitMut? := E.duringTraitMut?
    oneThread := E.oneThread }

/-- The declarations of `E` after those of `prelude`. The prelude is the
part every program of a corpus shares (the share rules, the `Charter`
vocabulary, the witnesses), written once; each of its lists must begin the
program's list of the same kind, so that `after` gives the program back. -/
def Exported.own (E prelude : Exported) : Except String Exported := do
  let rest {α : Type} [ToJson α] (kind : String) (xs ys : List α) : Except String (List α) :=
    if (xs.take ys.length).map (fun x => (toJson x).compress) == ys.map (fun y => (toJson y).compress)
    then pure (xs.drop ys.length)
    else throw s!"the program's {kind} do not begin with the prelude's"
  return {
    pointerWidth? := E.pointerWidth?
    scalarAlign? := E.scalarAlign?, bigEndian? := E.bigEndian?
    inductives := ← rest "inductives" E.inductives prelude.inductives
    definitions := ← rest "definitions" E.definitions prelude.definitions
    structs := ← rest "structs" E.structs prelude.structs
    enums := ← rest "enums" E.enums prelude.enums
    traits := ← rest "traits" E.traits prelude.traits
    impls := ← rest "impls" E.impls prelude.impls
    fns := ← rest "fns" E.fns prelude.fns
    erasedFns := ← rest "erasedFns" E.erasedFns prelude.erasedFns
    bodies := ← rest "bodies" E.bodies prelude.bodies
    statics := ← rest "statics" E.statics prelude.statics
    bound := E.bound
    reserved := ← rest "reserved" E.reserved prelude.reserved
    scopeTrait := if E.scopeTrait == prelude.scopeTrait then none else E.scopeTrait
    scopeTraitMut := if E.scopeTraitMut == prelude.scopeTraitMut then none else E.scopeTraitMut
    duringTrait? := if E.duringTrait? == prelude.duringTrait? then none else E.duringTrait?
    duringTraitMut? := if E.duringTraitMut? == prelude.duringTraitMut? then none else E.duringTraitMut?
    oneThread := if E.oneThread == prelude.oneThread then none else E.oneThread }

/-- A program's own declarations after the prelude's. -/
def Exported.after (E prelude : Exported) : Exported :=
  { pointerWidth? := E.pointerWidth?, scalarAlign? := E.scalarAlign?, bigEndian? := E.bigEndian?
    inductives := prelude.inductives ++ E.inductives
    definitions := prelude.definitions ++ E.definitions
    structs := prelude.structs ++ E.structs
    enums := prelude.enums ++ E.enums
    traits := prelude.traits ++ E.traits
    impls := prelude.impls ++ E.impls
    fns := prelude.fns ++ E.fns
    erasedFns := prelude.erasedFns ++ E.erasedFns
    bodies := prelude.bodies ++ E.bodies
    statics := prelude.statics ++ E.statics
    bound := E.bound
    reserved := prelude.reserved ++ E.reserved
    -- each scope item is declared once, in the prelude or the program
    scopeTrait := E.scopeTrait <|> prelude.scopeTrait
    scopeTraitMut := E.scopeTraitMut <|> prelude.scopeTraitMut
    duringTrait? := E.duringTrait? <|> prelude.duringTrait?
    duringTraitMut? := E.duringTraitMut? <|> prelude.duringTraitMut?
    oneThread := E.oneThread <|> prelude.oneThread }

/-- The program's own declarations written as JSON text, read back, and
put after the prelude. -/
def Program.reread (prelude : Exported) (P : Program) : Except String Program := do
  let json ← Json.parse (toJson (← P.exported.own prelude)).compress
  return ((← (fromJson? json : Except String Exported)).after prelude).program P.env

deriving instance ToJson, FromJson for CoreError

/-- One litmus program in the chapter 13 form, with this checker's verdict
and, for a rejection, its error. -/
structure Fixture where
  name : String
  accept : Bool
  error : Option CoreError := none
  program : Exported
  /-- For a program elaboration fills in (`elab.hole`): what each hole and
  current value resolves to, by function and id. The verdict is then the
  fill's. -/
  fills : Option (List (String × List (Nat × KTm))) := none
  deriving ToJson, FromJson

/-- The program's own declarations, with the verdict on it. -/
def fixture (prelude : Exported) (name : String) (P : Program) (verdict : Chk Unit := P.check) :
    Except String Fixture := do
  let program ← P.exported.own prelude
  return match verdict with
  | .ok _ => { name, accept := true, program }
  | .error e => { name, accept := false, error := some e, program }

/-- A program to fill in, with its fill's verdict and what it resolves to. -/
def fillFixture (prelude : Exported) (name : String) (P : Program) : Except String Fixture := do
  let program ← P.exported.own prelude
  return match P.fill with
  | .ok fs => { name, accept := true, program, fills := some fs }
  | .error e => { name, accept := false, error := some e, program, fills := some [] }

end Kernel
end Proverb.CoreSpec
