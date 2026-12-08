import Reference.ProofPlan
import Proverb.ProofControl
import Proverb.ProofJoin

/-! P2 control comparison wire format. Node paths use the serialized core tree:
Block child i, Ite/CaseE arm i, Loop body 0. A block end is phase="after" on
the Block node, including an empty or singleton block. Ordered events sharing a
boundary remain ordered when multiple raw wrapper nodes map to one Lean node.
This validates model contexts, not the compiler's source-node location map. -/
namespace Reference.ProofControl
open Lean Proverb Proverb.TypedPostcondition Proverb.ProofControl

private def field (j : Json) (name : String) (fallback : Json := .null) : Json :=
  (j.getObjVal? name).toOption.getD fallback
private def fields (j : Json) (allowed : List String) : Except String Unit := do
  for (name,_) in (← j.getObj?).toList do
    unless allowed.contains name do throw s!"unsupported: unknown control metadata field {name}"
private def tag (j : Json) : Except String (String × Json) := do
  if let .str name := j then return (name,.null)
  let [(name,payload)] := (← j.getObj?).toList | throw "invalid: expected one core constructor"
  return (name,payload)
private def args (j : Json) (count : Nat) : Except String (Array Json) := do
  let a ← j.getArr?
  unless a.size == count do throw "invalid: wrong core constructor arity"
  return a

abbrev RawPath := List Nat
private abbrev Addresses := List (RawPath × StatementPath)

private partial def addresses (raw : RawPath) (path : StatementPath) (j : Json) : Except String Addresses := do
  let here := [(raw,path)]
  match ← tag j with
  | ("Block",v) =>
    let children ← v.getArr?
    let nested ← children.toList.zipIdx.mapM fun (child,index) =>
      let childPath := path ++ List.replicate index .seqRight ++
        if index + 1 < children.size then [.seqLeft] else []
      addresses (raw ++ [index]) childPath child
    return here ++ nested.flatten
  | ("Ite",v) =>
    let a ← args v 3
    return here ++ (← addresses (raw ++ [0]) (path ++ [.arm "true"]) a[1]!) ++
      (← addresses (raw ++ [1]) (path ++ [.arm "false"]) a[2]!)
  | ("CaseE",v) =>
    let a ← args v 2
    let nested ← (← a[1]!.getArr?).toList.zipIdx.mapM fun (arm,index) => do
      let name ← (← arm.getObjVal? "variant").getStr?
      addresses (raw ++ [index]) (path ++ [.arm name]) (← arm.getObjVal? "body")
    return here ++ nested.flatten
  | ("Loop",v) =>
    let a ← args v 2
    return here ++ (← addresses (raw ++ [0]) (path ++ [.loopBody]) a[1]!)
  | _ => return here

private def boundary (mapping : Addresses) (j : Json) : Except String Boundary := do
  fields j ["path","phase"]
  let raw ← ((← (← j.getObjVal? "path").getArr?).toList.mapM Json.getNat?)
  let some path := mapping.lookup raw | throw "invalid: source event has no exact raw core node"
  let phase ← match ← (← j.getObjVal? "phase").getStr? with
    | "before" => pure PointPhase.before
    | "after" => pure PointPhase.after
    | _ => throw "invalid: unknown control boundary phase"
  return {path,phase}

private def event (mapping : Addresses) (j : Json) : Except String Event := do
  fields j ["boundary","event"]
  let location ← boundary mapping (← j.getObjVal? "boundary")
  let data ← j.getObjVal? "event"
  let name ← (← data.getObjVal? "kind").getStr?
  let number (name : String) := do (← data.getObjVal? name).getNat?
  let term (name : String) := do fromJson? (α := ProofKernel.Term) (← data.getObjVal? name)
  let kind ← match name with
    | "enter" =>
      fields data ["kind","parent","scope"]
      pure (EventKind.enter (← number "parent") (← number "scope"))
    | "leave" =>
      fields data ["kind","scope"]
      pure (.leave (← number "scope"))
    | "site" =>
      fields data ["kind","id"]
      pure (.proofSite (← number "id"))
    | "proved" | "boundProof" =>
      fields data ["kind","id","type","proof"]
      pure ((if name == "proved" then EventKind.proved else .boundProof)
        (← number "id") (← term "type") (← term "proof"))
    | "boundValue" =>
      fields data ["kind","id","type","value"]
      pure (.boundValue (← number "id") (← term "type") (← term "value"))
    | "exportProof" =>
      fields data ["kind","target","id","type","proof"]
      pure (.exportProof (← number "target") (← number "id") (← term "type") (← term "proof"))
    | "rewrite" =>
      fields data ["kind","id","model","left","right","proof"]
      pure (.rewrite (← number "id") (← term "model") (← term "left") (← term "right") (← term "proof"))
    | _ => throw s!"unsupported: source event kind {name}"
  return {boundary := location,kind}

private def writeFact (f : VisibleFact) : Json :=
  let origin := match f.origin with
    | .named id => Json.mkObj [("kind",.str "named"),("id",toJson id)]
    | .namedValue id => Json.mkObj [("kind",.str "namedValue"),("id",toJson id)]
    | .anonymous id => Json.mkObj [("kind",.str "anonymous"),("id",toJson id)]
    | .joinValue site name => Json.mkObj [("kind",.str "joinValue"),("site",toJson site),("name",toJson name)]
    | .runtime binder => Json.mkObj [("kind",.str "runtime"),("category",.str (match binder with
      | .entryRequirement => "requirement" | .callGuarantee _ => "call" | .resourceProof .. => "resource"
      | .resourceSnapshotRange _ => "resourceRange"
      | .comparisonFacts _ => "comparison" | .branchGuard _ _ => "guard" | .enumGuard _ _ => "enumGuard"
      | _ => "invalid"))]
  Json.mkObj [("origin",origin),("owner",toJson f.owner),("type",toJson f.type),("proof",toJson f.proof)]
private def writeRewrite (r : ActiveRewrite) : Json := Json.mkObj [
  ("id",toJson r.id),("owner",toJson r.owner),("model",toJson r.model),
  ("left",toJson r.left),("right",toJson r.right),("proof",toJson r.proof)]
private def writePoint (p : SourcePoint) : Json := Json.mkObj [
  ("id",toJson p.id),("state",Reference.ProofPlan.encodeState p.kernel),
  ("scopes",toJson p.source.scopes),("facts",toJson (p.source.facts.map writeFact)),
  ("rewrites",toJson (p.source.rewrites.map writeRewrite))]

def compare (env : Lean.Environment) (request : Json) : Except String Json := do
  fields request ["program","function","parameters","bounds","events","join_mode","conditional"]
  let joinMode ← if (field request "join_mode").isNull then pure "none" else do
    let mode ← (field request "join_mode").getStr?
    unless ["common","persistent"].contains mode do throw s!"unsupported: unknown join mode {mode}"
    pure mode
  let raw ← request.getObjVal? "function"
  let mapping ← addresses [] [] (← raw.getObjVal? "body")
  let p ← Reference.ProofPlan.decodeProgram (← request.getObjVal? "program")
  let f ← Reference.ProofPlan.decodeFunction raw
  let some post := f.typedPostcondition | throw "invalid: target has no typed postcondition"
  let parameters ← Reference.ProofPlan.decodeParameters request
  let bounds ← Reference.ProofPlan.decodeBounds request
  let events ← (← (field request "events" (.arr #[])).getArr?).toList.mapM (event mapping)
  if joinMode != "none" then
    unless (field request "conditional").isNull do throw "conditional request needs a path site"
    let result ← if joinMode == "common" then
        Proverb.ProofJoin.deriveCommon env p.fns f post events parameters p.genericFns p bounds
      else Proverb.ProofJoin.derivePersistent env p.fns f post events parameters p.genericFns p bounds
    let points := result.points.mergeSort (fun a b => a.point.id ≤ b.point.id)
    let output := points.map fun joined => (writePoint joined.point).setObjVal! "predecessors"
      (toJson (joined.edges.map fun edge => Json.mkObj [
        ("domains",toJson edge.domains),("arguments",toJson edge.arguments)]))
    return Json.mkObj [("ok",.bool true),("condition_type",toJson result.conditionType),
      ("goal",toJson result.kernel.erase),("points",toJson output)]
  let result ← derive env p.fns f post events parameters p.genericFns p bounds
  let conditional := field request "conditional"
  unless conditional.isNull do
    fields conditional ["site","written","expected","goal","body"]
    let id ← (← conditional.getObjVal? "site").getNat?
    let some point := result.points.find? (·.id == id) | throw "missing conditional proof site"
    let opt (name : String) : Except String (Option ProofKernel.Term) := do
      let term := field conditional name
      if term.isNull then return none else return some (← fromJson? term)
    let proof ← point.conditionalProof env p.logicalDefinitions (← opt "written") (← opt "expected")
      (← fromJson? (← conditional.getObjVal? "goal")) (← fromJson? (← conditional.getObjVal? "body"))
    return Json.mkObj [("ok",.bool true),("conditional",toJson proof)]
  let points := result.points.mergeSort (fun a b => a.id ≤ b.id)
  return Json.mkObj [("ok",.bool true),("condition_type",toJson result.conditionType),
    ("goal",toJson result.kernel.erase),("points",toJson (points.map writePoint))]

def response (env : Lean.Environment) (request : Json) : Json := match compare env request with
  | .ok result => result
  | .error why => Json.mkObj [("ok",.bool false),
      ("kind",.str (if why.startsWith "unsupported:" || (why.splitOn "not represented").length > 1 then "unsupported" else "invalid")),
      ("error",.str why)]
end Reference.ProofControl
