import Reference.Organization.Packages

/-! Feature activation for one consuming package in one selected context.
The resolver supplies the retained declarations and requested root/edge
features. Inactive declarations are still visible to metadata validation. -/
namespace Reference.Organization

inductive FeatureMember where
  | local (feature : String)
  | dep (key : String)
  | forward (key feature : String) (weak : Bool)
  deriving BEq, Repr

structure Feature where
  name : String
  members : List FeatureMember
  deriving BEq, Repr

inductive FeatureError where
  | duplicate (feature : String)
  | directCycle (feature : String)
  | unknownFeature (feature : String)
  | unknownDependency (key : String)
  | expectedOptional (key : String)
  | missingActivation (key : String)
  deriving BEq, Repr

/-- Synthesis is based on all declarations and all feature definitions,
including off-platform dependencies and disabled groups. -/
def featureCatalogue (decls : List Declaration) (groups : List Feature) :
    Except FeatureError (List Feature) := do
  let keys := (decls.map (·.request.key)).eraseDups
  let optional := (decls.filter (·.optional)).map (·.request.key) |>.eraseDups
  let mentions := groups.flatMap (·.members)
  let synthesized : List Feature := optional.filterMap fun key =>
    if groups.any (·.name == key) || mentions.contains (.dep key) then none
    else some ⟨key, [.dep key]⟩
  let groups := groups ++ synthesized
  let names := groups.map (·.name)
  for group in groups do
    if (names.filter (· == group.name)).length > 1 then throw (.duplicate group.name)
    for member in group.members do
      match member with
      | .local feature =>
        if !names.contains feature then throw (.unknownFeature feature)
        if feature == group.name then throw (.directCycle feature)
      | .dep key =>
        if !keys.contains key then throw (.unknownDependency key)
        if !optional.contains key then throw (.expectedOptional key)
      | .forward key _ weak =>
        if !keys.contains key then throw (.unknownDependency key)
        if weak && !optional.contains key then throw (.expectedOptional key)
  let referenced := (groups.flatMap (·.members)).filterMap fun
    | .dep key | .forward key _ _ => some key
    | _ => none
  for key in optional do
    if !referenced.contains key then throw (.missingActivation key)
  return groups

inductive CompilationRole where
  | target | host
  deriving BEq, Repr

structure FeatureContextKey where
  instanceId : String
  invocationTarget : String
  role : CompilationRole
  deriving BEq, Repr

structure FeatureDemand where
  context : FeatureContextKey
  names : List String
  defaults : Bool
  deriving BEq, Repr

structure RootFeatures where
  package : String
  declared : List String
  deriving BEq, Repr

inductive RootFeatureRequest where
  | bare (name : String)
  | qualified (package name : String)
  deriving BEq, Repr

/-- Route an explicit request to selected roots before computing the graph union. -/
def routeRootFeature (roots : List RootFeatures) (request : RootFeatureRequest) :
    Option (List (String × String)) :=
  match request with
  | .bare name =>
    let recipients := roots.filter (·.declared.contains name)
    if recipients.isEmpty then none else some (recipients.map (fun r => (r.package, name)))
  | .qualified package name =>
    match roots.filter (·.package == package) with
    | [root] => if root.declared.contains name then some [(package, name)] else none
    | _ => none

/-- Simultaneous target invocations and host and target roles have separate
feature unions even if they share one package instance. -/
def uniteFeatureDemands (context : FeatureContextKey) (demands : List FeatureDemand) :
    List String × Bool :=
  let active := demands.filter (·.context == context)
  ((active.flatMap (·.names)).eraseDups, active.any (·.defaults))

inductive FeatureCause where
  | root (name : String)
  | defaultRoot
  | included (group name : String)
  | forwarded (group key name : String)
  deriving BEq, Repr

structure FeatureProjection where
  enabled : List String
  requests : List Request
  causes : List FeatureCause
  deriving BEq, Repr

/-- Expand the enabled local names, collect strong optional activations, then
apply forwarding to the eligible edges only. Weak requests are read from
the final active set, including mandatory development entries. -/
def activateFeatures (ctx : Context) (decls : List Declaration) (groups : List Feature)
    (requested : List String) (defaults : Bool) (retainAll : Bool := false) :
    Except FeatureError FeatureProjection := do
  let groups ← featureCatalogue decls groups
  let names := groups.map (·.name)
  for feature in requested do
    if !names.contains feature then throw (.unknownFeature feature)
  let initial := requested ++ if defaults && names.contains "default" then ["default"] else []
  let eligibleOptional := decls.filter fun d => d.optional && ({d with activated := true} : Declaration).active ctx
  let eligibleKeys := eligibleOptional.map (·.request.key)
  let localGroups := groups.map (fun group =>
    let includes := group.members.filterMap fun
      | .local feature => some feature
      | .forward key _ false =>
        if eligibleKeys.contains key && names.contains key then some key else none
      | _ => none
    (⟨group.name, includes⟩ : FeatureGroup))
  let enabled := expandGroups localGroups initial
  let members := (groups.filter (fun g => enabled.contains g.name)).flatMap (·.members)
  let activating := members.filterMap fun
    | .dep key | .forward key _ false => some key
    | _ => none
  let requests := decls.filterMap fun d =>
    let request := d.request
    let active := ({d with activated := retainAll || activating.contains request.key} : Declaration).active ctx
    if active then
      let forwarded := members.filterMap fun
        | .forward key feature _ => if key == request.key then some feature else none
        | _ => none
      some { request with features := (request.features ++ forwarded).eraseDups }
    else none
  let localCauses := localGroups.flatMap fun group =>
    if enabled.contains group.name then group.includes.map (.included group.name ·) else []
  let forwarding := groups.flatMap fun group =>
    if enabled.contains group.name then
      group.members.filterMap fun
        | .forward key name _ =>
          if requests.any (·.key == key) then some (.forwarded group.name key name) else none
        | _ => none
    else []
  let defaultCause : List FeatureCause := if defaults && names.contains "default" then [.defaultRoot] else []
  return ⟨enabled, requests, ((requested.map FeatureCause.root) ++ defaultCause ++ localCauses ++ forwarding).eraseDups⟩

/-- The resolution closure sees all root groups and platforms. A nonmember
still sees only its library's ordinary declarations through this projection. -/
def resolutionRequests (root : Bool) (decls : List Declaration) (groups : List Feature)
    (requested : List String) (defaults : Bool) : Except FeatureError (List Request) := do
  let catalogue ← featureCatalogue decls groups
  let names := if root then requested ++ catalogue.map (·.name) else requested
  let retained := decls.map fun d =>
    {d with platform := true, crateSelected := root || d.crateSelected}
  return (← activateFeatures ⟨.normal, root⟩ retained groups names defaults root).requests

end Reference.Organization
