import Reference.Organization.Modules

/-! Typed manifest and graph semantics. Source acquisition supplies resolved
identities and manifests. Lock, discovery and sandbox protocols remain external. -/
namespace Reference.Organization

inductive DependencyKind where
  | normal | development | host
  deriving BEq, Repr, Lean.FromJson, Lean.ToJson

structure Request where
  key : String
  instanceId : String
  kind : DependencyKind
  features : List String := []
  defaults : Bool := true
  exact : List Atom := []
  isPublic : Bool := false
  deriving BEq, Repr, Lean.FromJson, Lean.ToJson

inductive GraphError where
  | missingWorkspaceDefinition
  | conflictingInstances
  | conflictingExactCfg
  | duplicateSharedKey
  | nativeConflict
  deriving BEq, Repr, Lean.FromJson, Lean.ToJson

def sameSet [BEq α] (a b : List α) : Bool :=
  a.all (b.contains ·) && b.all (a.contains ·)

/-- Expand one inherited edge. The workspace table is a source catalogue,
so this function is invoked only for an explicit member request. -/
def inherit (definition : Option Request) (features : List String) (defaults : Option Bool)
    (exact : Option (List Atom)) (kind : DependencyKind) (isPublic : Bool) :
    Except GraphError Request := do
  let some base := definition | throw .missingWorkspaceDefinition
  if !exact.all (sameSet base.exact) then throw .conflictingExactCfg
  return { base with features := (base.features ++ features).eraseDups,
                     defaults := defaults.getD base.defaults, isPublic, kind }

def mergeTables (shared crateLocal : List Request) : Except GraphError (List Request) :=
  if shared.any (fun a => crateLocal.any (fun b => a.key == b.key && a.kind == b.kind)) then
    .error .duplicateSharedKey
  else .ok (shared ++ crateLocal)

structure Declaration where
  request : Request
  platform : Bool := true
  crateSelected : Bool := true
  optional : Bool := false
  activated : Bool := false
  deriving BEq, Repr, Lean.FromJson, Lean.ToJson

structure Context where
  role : DependencyKind
  tests : Bool := false
  deriving BEq, Repr, Lean.FromJson, Lean.ToJson

def Declaration.active (ctx : Context) (d : Declaration) : Bool :=
  d.crateSelected && d.platform && (!d.optional || d.activated) &&
    (if ctx.role == .host then d.request.kind == .host
     else d.request.kind == .normal || (ctx.tests && d.request.kind == .development))

structure Edge where
  key : String
  instanceId : String
  features : List String
  exact : List Atom
  defaults : Bool
  isPublic : Bool
  origins : List Request
  deriving BEq, Repr, Lean.FromJson, Lean.ToJson

def compose (active : List Request) : Except GraphError (Option Edge) := do
  let base :: _ := active | return none
  if active.any (fun r => r.instanceId != base.instanceId) then throw .conflictingInstances
  if active.any (fun r => !sameSet r.exact base.exact) then throw .conflictingExactCfg
  return some {
    key := base.key
    instanceId := base.instanceId
    features := (active.flatMap (·.features)).eraseDups
    exact := base.exact.eraseDups
    defaults := active.any (·.defaults)
    isPublic := active.any (fun r => r.kind == .normal && r.isPublic)
    origins := active
  }

def project (ctx : Context) (decls : List Declaration) :
    Except GraphError (List Edge) := do
  let active := (decls.filter (Declaration.active ctx)).map (·.request)
  let keys := (active.map (·.key)).eraseDups
  return (← keys.mapM fun key => compose (active.filter (·.key == key))).filterMap id

structure FeatureGroup where
  name : String
  includes : List String
  deriving BEq, Repr

/-- Local group expansion is a least fixed point, including cycles. Name
validation and optional dependency forwarding are separate operations. -/
def expandGroups (groups : List FeatureGroup) (requested : List String) : List String :=
  (List.range groups.length).foldl (fun known _ =>
    (known ++ groups.flatMap (fun g => if known.contains g.name then g.includes else [])).eraseDups)
    requested.eraseDups

structure PublicEdge where
  source : String
  target : String
  isPublic : Bool
  deriving BEq, Repr, Lean.FromJson

def publicClosure (edges : List PublicEdge) (root : String) : List String :=
  (List.range edges.length).foldl (fun known _ =>
    (known ++ (edges.filter (fun edge => edge.isPublic && known.contains edge.source)).map (·.target)).eraseDups) [root]

structure NativeProvider where
  linkIdentity : String
  provider : String
  deriving BEq, Repr

def validateProviders (artifact : List NativeProvider) : Except GraphError Unit :=
  if artifact.any (fun a => artifact.any (fun b =>
    a.linkIdentity == b.linkIdentity && a.provider != b.provider)) then .error .nativeConflict
  else .ok ()

end Reference.Organization
