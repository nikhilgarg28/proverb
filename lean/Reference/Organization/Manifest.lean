import Reference.Organization.Packages

/-! Target discovery, workspace metadata closure and reproducible source
selection over typed manifest records. File probing and transport are inputs. -/
namespace Reference.Organization

inductive MetadataValue where
  | text (value : String)
  | texts (values : List String)
  | boolean (value : Bool)
  deriving BEq, Repr

inductive MetadataError where
  | notInheritable (field : String)
  | undefined (field : String)
  | invalidType (field : String)
  deriving BEq, Repr

def MetadataValue.valid (field : String) (v : MetadataValue) : Bool :=
  match field, v with
  | "version", .text _
  | "description", .text _
  | "documentation", .text _
  | "homepage", .text _
  | "license", .text _
  | "license-file", .text _
  | "repository", .text _
  | "authors", .texts _
  | "categories", .texts _
  | "keywords", .texts _
  | "publish", .boolean _
  | "readme", .boolean _
  | "readme", .text _ => true
  | _, _ => false

def inheritMetadata (workspace : List (String × MetadataValue)) (field : String) :
    Except MetadataError MetadataValue := do
  if ![.text "", .texts [], .boolean false].any (MetadataValue.valid field) then
    throw (.notInheritable field)
  let some (_, value) := workspace.find? (fun entry => entry.1 == field) |
    throw (.undefined field)
  if !value.valid field then throw (.invalidType field)
  return value

inductive TargetKind where
  | library | binary | integration
  deriving BEq, Repr

structure TargetDecl where
  kind : TargetKind
  name : String
  path : List String
  deriving BEq, Repr

structure Discovery where
  autolib : Bool := true
  autobins : Bool := true
  autotests : Bool := true
  deriving BEq, Repr

inductive ManifestError where
  | duplicateTarget
  | invalidTargetRoot
  | nonmember
  | unknownMember
  | releaseConflict
  deriving BEq, Repr

def inferTarget (package : String) (enabled : Discovery) :
    List String → Option TargetDecl
  | ["src", "lib.prvb"] =>
    if enabled.autolib then some ⟨.library, String.intercalate "_" (package.splitOn "-"), ["src", "lib.prvb"]⟩
    else none
  | ["src", "main.prvb"] =>
    if enabled.autobins then some ⟨.binary, package, ["src", "main.prvb"]⟩ else none
  | ["src", "bin", name, "main.prvb"] =>
    if enabled.autobins then some ⟨.binary, name, ["src", "bin", name, "main.prvb"]⟩ else none
  | ["src", "bin", file] =>
    if enabled.autobins && file.endsWith ".prvb" then
      some ⟨.binary, (file.dropEnd 5).toString, ["src", "bin", file]⟩ else none
  | ["tests", name, "main.prvb"] =>
    if enabled.autotests then some ⟨.integration, name, ["tests", name, "main.prvb"]⟩ else none
  | ["tests", file] =>
    if enabled.autotests && file.endsWith ".prvb" then
      some ⟨.integration, (file.dropEnd 5).toString, ["tests", file]⟩ else none
  | _ => none

def sameTarget (a b : TargetDecl) : Bool :=
  a.kind == b.kind && (a.kind == .library || a.name == b.name)

def selectTargets (package : String) (enabled : Discovery) (files : List (List String))
    (explicit : List TargetDecl) : Except ManifestError (List TargetDecl) := do
  let inferred := (files.filterMap (inferTarget package enabled)).filter fun target =>
    !explicit.any (fun other =>
      sameTarget target other || target.kind == other.kind && target.path == other.path)
  let targets := explicit ++ inferred
  if targets.any (fun t => !files.contains t.path) then throw .invalidTargetRoot
  if targets.any (fun t => (targets.filter (sameTarget t)).length > 1) then throw .duplicateTarget
  return targets

structure MemberArc where
  owner : String
  candidate : String
  inWorkspace : Bool
  excluded : Bool
  deriving BEq, Repr

def workspaceMembers (explicit : List String) (pathDependencies : List MemberArc) : List String :=
  (List.range pathDependencies.length).foldl (fun collected _ =>
    (collected ++ pathDependencies.filterMap (fun arc =>
      if arc.inWorkspace && !arc.excluded && collected.contains arc.owner then some arc.candidate
      else none)).eraseDups) explicit.eraseDups

def defaultMembers (members : List String) (root : Option String)
    (requested : Option (List String)) : Except ManifestError (List String) :=
  let selected := requested.getD ((root.map (fun id => [id])).getD members)
  if selected.all (members.contains ·) then .ok selected.eraseDups else .error .unknownMember

structure MetadataEdge where
  fromInstance : String
  toInstance : String
  libraryOnly : Bool
  normal : Bool
  -- Platform, feature, and target selection affect the build projection.
  deriving BEq, Repr

def metadataClosure (roots : List String) (edges : List MetadataEdge) : List String :=
  (List.range edges.length).foldl (fun collected _ =>
    (collected ++ edges.filterMap (fun arc =>
      if collected.contains arc.fromInstance &&
         (roots.contains arc.fromInstance || arc.libraryOnly && arc.normal)
      then some arc.toInstance else none)).eraseDups) roots.eraseDups

structure Release where
  major : Nat
  minor : Nat
  patch : Nat
  deriving BEq, Repr

def line (r : Release) : List Nat :=
  if r.major > 0 then [r.major]
  else if r.minor > 0 then [0, r.minor]
  else [0, 0, r.patch]

structure ResolvedRelease where
  identity : String
  version : Release
  snapshot : String
  releaseRange : Bool
  deriving BEq, Repr

def checkUnifiedReleases (selections : List ResolvedRelease) : Except ManifestError Unit :=
  if selections.any (fun a => selections.any (fun b =>
    a.releaseRange && b.releaseRange && a.identity == b.identity &&
      line a.version == line b.version && (a.version != b.version || a.snapshot != b.snapshot))) then
    .error .releaseConflict
  else .ok ()

/-- Root and nested packages own disjoint release-tag namespaces. -/
def releaseTag (subdirectory : List String) (version : String) : String :=
  String.intercalate "/" (subdirectory ++ ["v" ++ version])

def selectReleaseTag (subdirectory : List String) (version : String)
    (tags : List (String × String)) : Option String :=
  (tags.find? (fun entry => entry.1 == releaseTag subdirectory version)).map (·.2)

/-- A remote reference selects its peeled commit, when there is one.
A previously selected full commit is independent of the current ref inventory. -/
def resolveTag (name : String) (tags peeled : List (String × String)) : Option String :=
  ((peeled.find? (fun entry => entry.1 == name)).orElse fun _ =>
    tags.find? (fun entry => entry.1 == name)).map (·.2)

structure LockedEdge where
  owner : String
  tableName : String
  alias : String
  request : String
  selected : String
  deriving BEq, Repr

/-- Check the whole retained closure. A retained edge has one exact match;
    extra records in the root lock do not participate in a build. -/
def lockCovers (locked required : List LockedEdge) : Bool :=
  required.all fun edge =>
    (locked.filter fun record => record.owner == edge.owner &&
      record.tableName == edge.tableName && record.alias == edge.alias) == [edge]

/-- A locked object can be acquired online, but any available bytes must
    match the selected source digest. Offline acquisition never consults Git. -/
def replaySource (expected : String) (cached fetched : Option String) (offline : Bool) : Bool :=
  match cached with
  | some digest => digest == expected
  | none => !offline && fetched == some expected

def patchEligible (releaseRange : Bool) (required offered : String) (versionMatches : Bool) : Bool :=
  releaseRange && required == offered && versionMatches

def preferEqualVersionPatch (original replacement : String) : Bool := original == replacement

/-- One edge of the selected crate graph. Version matching is supplied
by the manifest version solver. Implicit edges stay within one package. -/
structure TrustEdge where
  source : String
  target : String
  implicit : Bool := false
  approved : Bool := false
  deriving Repr

/-- A path to source that declares a trusted assumption. The graph is finite;
a path to a declaration, when one exists, can be chosen without a cycle. -/
def trustPath (seeds : List String) (edges : List TrustEdge) (root : String)
    (fuel : Nat) : Option (List String) :=
  if seeds.contains root then some [root] else
  match fuel with
  | 0 => none
  | n + 1 => (edges.filter (·.source == root)).findSome? fun edge =>
      (trustPath seeds edges edge.target n).map (root :: ·)

def unapprovedTrustEdges (seeds : List String) (edges : List TrustEdge) :
    List (String × String × List String) :=
  edges.filterMap fun edge =>
    if edge.implicit || edge.approved then none else
    (trustPath seeds edges edge.target edges.length).map (edge.source, edge.target, ·)

end Reference.Organization
