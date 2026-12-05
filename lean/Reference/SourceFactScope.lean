import Reference.ProofPlan
import Proverb.SourceFactScope

/-! Comparison protocol for the optional legacy source-scope policy. The core
program remains SCHEMA.md syntax. `code` is a separate tree of frontend metadata:
Leaf(core statement), Seq(left,right), Case(operand,arms), Loop(label,body),
Scope(id,body), Located(id,body), Assert(operand). It must erase to the exact selected function.
Assertions retain their source origin even though the Lean core represents them
as an ordinary Bool branch. Unsupported core declarations remain explicit gaps
of the shared decoder. This protocol does not validate source-map preservation.
-/
namespace Reference.SourceFactScope
open Lean Proverb Proverb.SourceFactScope

private def fields (j : Json) (allowed : List String) : Except String Unit := do
  for (name,_) in (← j.getObj?).toList do
    unless allowed.contains name do throw s!"unsupported: unknown source-scope metadata field {name}"
private def args (j : Json) (count : Nat) : Except String (Array Json) := do
  let values ← j.getArr?
  unless values.size == count do throw "invalid: wrong source-scope constructor arity"
  return values
private def tag (j : Json) : Except String (String × Json) := do
  let [(name,value)] := (← j.getObj?).toList | throw "invalid: expected one source-scope constructor"
  return (name,value)

private partial def rawView (raw : Json) : Except String Json := do
  if let .ok ("Block",values) := tag raw then
    let values ← values.getArr?
    if values.isEmpty then return Json.str "Skip"
    if values.size == 1 then return ← rawView values[0]!
  return raw

private def coreTag (raw : Json) : Except String (String × Json) :=
  if let .str name := raw then pure (name,.null) else tag raw

/-- Retain the raw assertion footprint: the shared Lean decoder lowers Assert
to Case, so post-decode equality alone cannot distinguish these origins. -/
private partial def code (j raw : Json) : Except String Code := do
  let raw ← rawView raw
  match ← tag j with
  | ("Leaf",statement) =>
      if (← coreTag raw).1 == "Assert" then throw "invalid: an assertion lost its source origin"
      return .leaf (← ProofPlan.decodeStatement statement)
  | ("Seq",values) =>
      let a ← args values 2
      let ("Block",items) ← coreTag raw | throw "invalid: sequence metadata does not match the core tree"
      let items ← items.getArr?
      unless items.size >= 2 do throw "invalid: a sequence requires two core children"
      let right := if items.size == 2 then items[1]! else Json.mkObj [("Block",.arr (items.extract 1 items.size))]
      return .seq (← code a[0]! items[0]!) (← code a[1]! right)
  | ("Scope",values) =>
      let a ← args values 2
      return .scope (← a[0]!.getNat?) (← code a[1]! raw)
  | ("Located",values) =>
      let a ← args values 2
      return .located (← a[0]!.getNat?) (← code a[1]! raw)
  | ("Loop",values) =>
      let a ← args values 2
      let ("Loop",body) ← coreTag raw | throw "invalid: loop metadata does not match the core tree"
      let body ← args body 2
      return .loop (← a[0]!.getStr?) (← code a[1]! body[1]!)
  | (kind@"Case",values) | (kind@"CasePlace",values) =>
      let borrowed := kind == "CasePlace"
      let a ← args values (if borrowed then 3 else 2)
      let rawBodies ← match ← coreTag raw with
        | ("Ite",values) =>
            let a ← args values 3
            pure [a[1]!,a[2]!]
        | ("CaseE",values) =>
            let a ← args values 2
            (← a[1]!.getArr?).toList.mapM (·.getObjVal? "body")
        | ("CasePlace",values) =>
            let a ← args values 3
            (← a[2]!.getArr?).toList.mapM (·.getObjVal? "body")
        | _ => throw "invalid: flow metadata does not match a core branch"
      let arms ← a[a.size - 1]!.getArr?
      unless arms.size == rawBodies.length do throw "invalid: branch metadata has the wrong number of arms"
      let arms ← (arms.toList.zip rawBodies).mapM fun (arm,rawBody) => do
        fields arm ["variant","binds","body"]
        let variant ← (← arm.getObjVal? "variant").getStr?
        let binds ← (← (← arm.getObjVal? "binds").getArr?).toList.mapM Json.getStr?
        let body ← code (← arm.getObjVal? "body") rawBody
        return (variant,binds,body)
      let cases := arms.foldr (fun (v,bs,body) rest => Cases.cons v bs body rest) .nil
      if borrowed then return .casePlace (← ProofPlan.decodeCaseAccess a[0]!) (← ProofPlan.decodePlace a[1]!) cases
      return .caseE (← ProofPlan.decodeOperand a[0]!) cases
  | ("Assert",operand) =>
      unless (← coreTag raw).1 == "Assert" do throw "invalid: assertion metadata does not match a core assertion"
      return .assertion (← ProofPlan.decodeOperand operand)
  | (name,_) => throw s!"unsupported: source-scope constructor {name}"

private def target (j : Json) : Except String Target := do
  let name ← (← j.getObjVal? "kind").getStr?
  match name with
  | "function" =>
      fields j ["kind","index"]
      return .function (← (← j.getObjVal? "index").getNat?)
  | "traitMember" | "implMember" =>
      fields j ["kind","declaration","member"]
      let declaration ← (← j.getObjVal? "declaration").getNat?
      let member ← (← j.getObjVal? "member").getNat?
      return (if name == "traitMember" then Target.traitMember else Target.implMember) declaration member
  | _ => throw "invalid: unknown source declaration identity kind"

private def item (j : Json) (name : String) (index : Nat) : Except String Json := do
  let values ← (← j.getObjVal? name).getArr?
  let some value := values[index]? | throw s!"invalid: {name} declaration index is out of range"
  return value

private def selected (program : Program) (rawProgram request : Json) :
    Except String (FnDecl × Generics.Scope × Json) := do
  let ordinary := (request.getObjVal? "function").toOption
  let generic := (request.getObjVal? "target").toOption
  match ordinary,generic with
  | some ordinary,none =>
      let name ← ordinary.getStr?
      let [function] := program.fns.filter (·.name == name) |
        throw "invalid: the selected function is absent or ambiguous"
      let rawFunctions ← (← rawProgram.getObjVal? "fns").getArr?
      let some raw := rawFunctions.toList.find? (fun f => (f.getObjValAs? String "name").toOption == some name) |
        throw "invalid: the selected raw function is missing"
      return (function,{},raw)
  | none,some generic =>
      let target ← target generic
      let (function,scope) ← Proverb.SourceFactScope.select program target
      let rawGenerics ← rawProgram.getObjVal? "generics"
      let raw ← match target with
        | .function index => item rawGenerics "functions" index
        | .traitMember declaration member => do
            item (← item rawGenerics "traits" declaration) "members" member
        | .implMember declaration member => do
            item (← item rawGenerics "impls" declaration) "members" member
      return (function,scope,← raw.getObjVal? "definition")
  | _,_ => throw "invalid: select exactly one ordinary function or declaration target"

/-- Select the function by original declaration identity rather than admitting a
separate body under a signature supplied outside the program. Whole-core
validation uses the actual Lean kernel when definitions/certificates require it. -/
def compare (request : Json) (kernelEnvironment : Option Lean.Environment := none) : Except String Json := do
  fields request ["program","function","target","code"]
  let rawProgram ← request.getObjVal? "program"
  let program ← ProofPlan.decodeProgram rawProgram
  match Proverb.checkProgram program kernelEnvironment with
  | .error why => return Json.mkObj [
      ("ok",.bool true),("core",.bool false),("accepted",.bool false),("error",.str why)]
  | .ok _ =>
      let (function,scope,rawFunction) ← selected program rawProgram request
      let overlay ← code (← request.getObjVal? "code") (← rawFunction.getObjVal? "body")
      match Proverb.SourceFactScope.checkFn program function overlay scope with
      | .error why => return Json.mkObj [
          ("ok",.bool true),("core",.bool true),("accepted",.bool false),("error",.str why)]
      | .ok _ => return Json.mkObj [("ok",.bool true),("core",.bool true),("accepted",.bool true)]

def response (request : Json) (kernelEnvironment : Option Lean.Environment := none) : Json :=
  match compare request kernelEnvironment with
  | .ok result => result
  | .error why => Json.mkObj [("ok",.bool false),
      ("kind",.str (if why.startsWith "unsupported:" then "unsupported" else "invalid")),("error",.str why)]

end Reference.SourceFactScope
