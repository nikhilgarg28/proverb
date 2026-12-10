import Reference.Organization.Modules
import Reference.Organization.Packages
import Reference.Organization.Specs

/-! Inputs for the manifest-backed differential tests. The inputs describe
declarations, imports and manifests independently of either compiler's resolver. -/
namespace Reference.Organization
open Lean

private structure VisibilityQuery where
  owner : ModuleId
  caller : ModuleId
  visibility : VisibilitySyntax
  deriving FromJson

private structure ExposureQuery where
  origin : String
  roots : List String
  owners : List (String × String)
  refs : List SignatureRef
  impls : List ExposureImpl
  edges : List PublicEdge
  foreign : Bool
  deriving FromJson

private def compareCase (input : Json) : Except String Json := do
  match ← input.getObjValAs? String "kind" with
  | "visibility" =>
    let query ← fromJson? input (α := VisibilityQuery)
    return toJson ((visibilityAt query.owner query.visibility).map (Visibility.permits query.caller))
  | "exposure" =>
    let query ← fromJson? input (α := ExposureQuery)
    let owners ← query.owners.foldlM (fun index (decl, owner) => do
      if index.contains decl then throw s!"repeated declaration: {decl}"
      pure (index.insert decl owner)) ({} : Std.HashMap String String)
    for decl in query.roots ++ (query.refs.flatMap fun r => [r.declaring, r.referenced]) ++
      (query.impls.flatMap fun i => i.declaration :: i.localInputs) do
      if !owners.contains decl then throw s!"missing crate for declaration: {decl}"
    let owner := fun decl => owners.getD decl ""
    let reachable := publicClosure query.edges query.origin
    let exposed := if query.foreign then
      foreignExposure query.roots query.refs owner (fun _ target => reachable.contains target) query.origin
    else
      let localRefs := query.refs.filter (fun ref => owner ref.declaring == query.origin)
      (publicSurface query.roots localRefs query.impls).filter (fun decl => !(reachable.contains (owner decl)))
    return toJson ((exposed.map owner).eraseDups)
  | "unusedImports" =>
    let entries ← input.getObjValAs? (List ImportEntry) "entries"
    let uses ← input.getObjValAs? (List BindingUse) "uses"
    return toJson (unusedImports entries uses)
  | "moduleSpec" =>
    let m ← input.getObjValAs? Specs.Module "module"
    return Specs.answer m
  | kind => throw s!"unknown organization query: {kind}"

def compareCases (input : Json) : Except String Json := do
  return toJson (← (← input.getArr?).mapM compareCase)

end Reference.Organization
