import Reference.ProofPlan
import Proverb.ProofLoop
import Proverb.ProofLoopTrace

/-! Optional comparison of loop certificate goals. This consumes the shared
serialized core declarations and returns exact typed obligations. It is not a
whole-program admission endpoint: supplied callee contracts must be admitted by
the ordinary core checker independently, just as for the existing typed model.
No source kept bindings or exit scope are claimed by this adapter. -/
namespace Reference.ProofLoop
open Lean Proverb

private def con (name : String) (value : Json) : Json := Json.mkObj [(name,value)]
private partial def writeLegacy : Proverb.Term → Json
  | .var name => con "Var" (.str name)
  | .const name => con "Const" (.str name)
  | .nat value => if value < 2^64 then con "Nat" (toJson value) else con "BigNat" (.str (toString value))
  | .bool value => con "Bool" (.bool value)
  | .bytes text => con "Bytes" (.str text)
  | .app f a => con "App" (toJson [writeLegacy f,writeLegacy a])
private partial def writeTy : Ty → Json
  | .bool => .str "Bool"
  | .char => .str "Char"
  | .str => .str "Str"
  | .unit => .str "Unit"
  | .int width => con "Int" (toJson width)
  | .sint width => con "SInt" (toJson width)
  | .float width => con "Float" (toJson width)
  | .targetInt width signed => con "TargetInt" (toJson [toJson width,toJson signed])
  | .param name => con "Param" (.str name)
  | .named name => con "Named" (.str name)
  | .ptr ty => con "Ptr" (writeTy ty)
  | .slice ty => con "Slice" (writeTy ty)
  | .array ty count => con "Array" (toJson [writeTy ty,toJson count])
  | .indexed name indices => con "Indexed" (toJson [.str name,toJson (indices.map writeLegacy)])
  | .perm name index => con "Perm" (toJson [.str name,writeLegacy index])
  | .apply name types indices => con "Apply" (toJson [.str name,toJson (types.map writeTy),toJson (indices.map writeLegacy)])
  | .assoc name receiver types indices member arguments => con "Assoc" (toJson [.str name,writeTy receiver,
      toJson (types.map writeTy),toJson (indices.map writeLegacy),.str member,toJson (arguments.map writeLegacy)])
  | .fnPtr parameters result => con "FnPtr" (toJson [toJson (parameters.map fun (mode,ty) => toJson [
      Json.str (match mode with | .val => "Val" | .shr => "Shr" | .mut => "Mut"),writeTy ty]),writeTy result])
  | .externFn parameters result => con "ExternFn" (toJson [toJson (parameters.map writeTy),writeTy result])
private def writeApplication (a : TraitApplication) : Json := Json.mkObj [
  ("name",.str a.name),("receiver",writeTy a.receiver),("types",toJson (a.types.map writeTy)),
  ("indices",toJson (a.indices.map writeLegacy))]
private def path (steps : TypedPostcondition.StatementPath) : Json := toJson (steps.map fun step => match step with
  | .seqLeft => Json.str "left" | .seqRight => .str "right" | .loopBody => .str "loop"
  | .arm name => Json.mkObj [("arm",.str name)])
private def ordinaryOrigin (origin : TypedPostcondition.BinderOrigin) : Json :=
  let tagged (kind : String) (fields : List (String × Json)) := Json.mkObj (("kind",.str kind)::fields)
  match origin with
  | .model name => tagged "model" [("name",.str name)]
  | .snapshotType name => tagged "snapshot_type" [("name",.str name)]
  | .logicalEvidence application => tagged "evidence" [("application",writeApplication application)]
  | .parameter name ty => tagged "parameter" [("name",.str name),("type",writeTy ty)]
  | .callFinal site name ty => tagged "callFinal" [("path",path site),("name",.str name),("type",writeTy ty)]
  | .callResult site name ty => tagged "callResult" [("path",path site),("name",.str name),("type",writeTy ty)]
  | .entryRequirement => tagged "entryRequirement" []
  | .entryRanges => tagged "entryRanges" []
  | .entrySnapshot => tagged "entrySnapshot" []
  | .callSnapshot site name => tagged "callSnapshot" [("path",path site),("name",toJson name)]
  | .callFieldSnapshot site name fields => tagged "callFieldSnapshot"
      [("path",path site),("name",toJson name),("fields",toJson fields)]
  | .callVariantSnapshot site name variant fields => tagged "callVariantSnapshot"
      [("path",path site),("name",toJson name),("variant",toJson variant),("fields",toJson fields)]
  | .callFinalSnapshot site name => tagged "callFinalSnapshot" [("path",path site),("name",toJson name)]
  | .callGuarantee site => tagged "callGuarantee" [("path",path site)]
  | .comparisonResult site name => tagged "comparisonResult" [("path",path site),("name",.str name)]
  | .comparisonFacts site => tagged "comparisonFacts" [("path",path site)]
  | .branchGuard site value => tagged "guard" [("path",path site),("value",.bool value)]
  | .enumPayload site variant name ty => tagged "enumPayload" [("path",path site),("variant",.str variant),("name",toJson name),("type",writeTy ty)]
  | .enumGuard site variant => tagged "enumGuard" [("path",path site),("variant",.str variant)]
  | .sourceJoinFact site index => tagged "sourceJoinFact" [("site",toJson site),("index",toJson index)]
  | .sourceJoinChoice site name arm => tagged "sourceJoinChoice" [("site",toJson site),("name",.str name),("arm",.bool arm)]
  | .sourceJoinValue site name => tagged "sourceJoinValue" [("site",toJson site),("name",.str name)]
private def binder (b : Proverb.ProofLoopTrace.Binder) : Json :=
  let origin := match b.origin with
    | .ordinary origin => ordinaryOrigin origin
    | .invariant site label => Json.mkObj [("kind",.str "invariant"),("path",path site),("label",.str label)]
    | .headValue site name ty => Json.mkObj [("kind",.str "headValue"),("path",path site),("name",.str name),("type",writeTy ty)]
    | .headPremise site label => Json.mkObj [("kind",.str "headPremise"),("path",path site),("label",.str label)]
  Json.mkObj [("origin",origin),("domain",toJson b.domain)]
private def state (s : Proverb.ProofLoop.State) : Except String Json := do
  let locals ← (s.locals.mergeSort (fun a b => a.1 ≤ b.1)).mapM fun (name,value) => do
    let some ty := s.types.lookup name | throw "invalid: traced local lost its runtime type"
    return Json.mkObj [("name",.str name),("type",writeTy ty),("value",toJson value),("readable",.bool value.isSome)]
  return Json.mkObj [("locals",toJson locals),("result_type",writeTy s.resultType),
    ("models",toJson (s.models.map fun (name,term) => toJson [Json.str name,toJson term])),
    ("evidence",toJson (s.evidence.witnesses.map fun (application,proof) => toJson [writeApplication application,toJson proof])),
    ("entry_inputs",toJson (s.entryInputs.map fun (name,term) => toJson [Json.str name,toJson term]))]
private def writeTrace (trace : Proverb.ProofLoopTrace.Report) : Except String Json := do
  let points ← trace.points.mapM fun point => do
    return Json.mkObj [("path",path point.boundary.path),
      ("phase",.str (match point.boundary.phase with | .before => "before" | .after => "after")),
      ("state",← state point.state),("telescope",toJson (point.telescope.map binder)),("goal",toJson point.goal)]
  let loops ← trace.loops.mapM fun loop => do
    return Json.mkObj [("path",path loop.path),("label",.str loop.label),
      ("state",← state loop.state),("telescope",toJson (loop.telescope.map binder)),
      ("carried",toJson (loop.carried.map fun (name,ty) => toJson [Json.str name,writeTy ty])),
      ("invariant_type",toJson loop.invariantType),("entry_goal",toJson loop.entryGoal),("head_goal",toJson loop.headGoal)]
  let jumps ← trace.jumps.mapM fun jump => do
    return Json.mkObj [("path",path jump.path),("target_path",path jump.targetPath),("label",.str jump.label),
      ("kind",.str (match jump.kind with | .break_ => "break" | .continue_ => "continue")),
      ("actual_values",toJson jump.actualValues),("state",← state jump.state),
      ("telescope",toJson (jump.telescope.map binder)),("goal",toJson jump.goal)]
  return Json.mkObj [("points",toJson points),("loops",toJson loops),("jumps",toJson jumps)]

def compare (env : Lean.Environment) (request : Json) : Except String Json := do
  for (name,_) in (← request.getObj?).toList do
    unless ["program","function","parameters","bounds","check_certificate","include_trace"].contains name do
      throw s!"unsupported: unknown loop metadata field {name}"
  let program ← Reference.ProofPlan.decodeProgram (← request.getObjVal? "program")
  let f ← Reference.ProofPlan.decodeFunction (← request.getObjVal? "function")
  let some post := f.typedPostcondition | throw "invalid: target has no typed postcondition"
  let parameters ← Reference.ProofPlan.decodeParameters request
  let bounds ← Reference.ProofPlan.decodeBounds request
  let shouldCheck ← match request.getObjVal? "check_certificate" with
    | .error _ => pure false
    | .ok flag => flag.getBool?
  let includeTrace ← match request.getObjVal? "include_trace" with
    | .error _ => pure false
    | .ok flag => flag.getBool?
  let (conditionType,goal) ← Proverb.ProofLoop.obligation f post program.fns parameters program.genericFns program bounds
  if shouldCheck then
    Proverb.ProofLoop.check env program.logicalDefinitions f post program.fns parameters program.genericFns program bounds
  let result := Json.mkObj [("ok",.bool true),("condition_type",toJson conditionType),("goal",toJson goal)]
  if includeTrace then
    let trace ← Proverb.ProofLoopTrace.derive f post program.fns parameters program.genericFns program bounds
    return result.setObjVal! "trace" (← writeTrace trace.report)
  return result

def response (env : Lean.Environment) (request : Json) : Json := match compare env request with
  | .ok result => result
  | .error why => Json.mkObj [("ok",.bool false),
      ("kind",.str (if why.startsWith "unsupported:" || (why.splitOn "not represented").length > 1 then "unsupported" else "invalid")),
      ("error",.str why)]
end Reference.ProofLoop
