import Reference.Organization.Source
import Proverb.Syntax

/-! RFC 0006 module identities and import resolution on selected declarations.
Physical files enter the model as package-relative paths. -/
namespace Reference.Organization

structure ModuleId where
  crateId : String
  path : List String
  deriving BEq, Repr, Lean.FromJson, Lean.ToJson

def ModuleId.contains (parent child : ModuleId) : Bool :=
  parent.crateId == child.crateId && parent.path == child.path.take parent.path.length

inductive Visibility where
  | everywhere
  | within (owner : ModuleId)
  deriving BEq, Repr, Lean.FromJson, Lean.ToJson

def Visibility.permits (useSite : ModuleId) : Visibility → Bool
  | .everywhere => true
  | .within owner => owner.contains useSite

def Visibility.covers (outer inner : Visibility) : Bool :=
  match outer, inner with
  | .everywhere, _ => true
  | .within _, .everywhere => false
  | .within a, .within b => a.contains b

def restrict (declaring ancestor : ModuleId) : Option Visibility :=
  if ancestor.contains declaring then some (.within ancestor) else none

inductive VisibilitySyntax where
  | moduleOnly
  | crateWide
  | exported
  | restricted (parents : Option Nat) (suffix : List String)
  deriving BEq, Repr, Lean.FromJson

/-- For a restricted spelling, none starts at crate and some n starts n
parents above self. The suffix must name a lexical ancestor, without aliases. -/
def visibilityAt (owner : ModuleId) : VisibilitySyntax → Option Visibility
  | .moduleOnly => some (.within owner)
  | .crateWide => some (.within { owner with path := [] })
  | .exported => some .everywhere
  | .restricted parents suffix => do
    let base ← match parents with
      | none => some []
      | some n => if n <= owner.path.length then some (owner.path.take (owner.path.length - n))
                  else none
    restrict owner { owner with path := base ++ suffix }

def Visibility.intersect (a b : Visibility) : Option Visibility :=
  if a.covers b then some b else if b.covers a then some a else none

inductive OrdinaryHead where
  | nominal (declaredBy : String)
  | parameter (name : String)
  | other
  deriving BEq, Repr

inductive OwnershipError where
  | foreignHead
  | uncoveredParameter (name : String)
  deriving BEq, Repr

/-- Heads have resolved type aliases. Ordinary constructors, including foreign
constructors, cover their arguments without giving the argument's owner an anchor. -/
def orphanCheck (implCrate traitCrate : String) (receiver : OrdinaryHead)
    (arguments : List OrdinaryHead) : Except OwnershipError Unit :=
  if implCrate == traitCrate then .ok ()
  else
    let preceding := (receiver :: arguments).takeWhile (· != .nominal implCrate)
    if preceding.length == arguments.length + 1 then .error .foreignHead
    else match preceding.findSome? (fun | .parameter name => some name | _ => none) with
      | some name => .error (.uncoveredParameter name)
      | none => .ok ()

inductive Namespace where
  | type | value
  deriving BEq, Repr, Lean.FromJson

inductive ImportSelector where
  | name (path : List String)
  | selfName
  | glob (path : List String)
  deriving BEq, Repr

inductive ImportTree where
  | leaf (selector : ImportSelector) (alias : Option String := none)
  | group (parentPath : List String) (entries : List ImportTree)
  deriving Repr

/-- Explicit dependency anchors bypass a local name of the same spelling. -/
def importRoot (absolute : Bool) (localBinding dependency : Option String) : Option String :=
  if absolute then dependency else localBinding.orElse (fun _ => dependency)

structure ImportRequest where
  path : List String
  alias : Option String
  typesOnly : Bool := false
  glob : Bool := false
  deriving BEq, Repr

/-- Brace-list self imports the type binding of the prefix. Anonymous
bindings retain their request, but do not introduce an alias. -/
def flattenImports (parentPath : List String) : ImportTree → List ImportRequest
  | .group parents entries => (entries.map (flattenImports (parentPath ++ parents))).flatten
  | .leaf (.name path) alias => [⟨parentPath ++ path, alias, false, false⟩]
  | .leaf .selfName alias => [⟨parentPath, alias, true, false⟩]
  | .leaf (.glob path) _ => [⟨parentPath ++ path, none, false, true⟩]

structure Binding where
  scope : ModuleId
  name : String
  space : Namespace
  identity : String
  visibility : Visibility
  deriving BEq, Repr, Lean.FromJson

structure Glob where
  source : ModuleId
  target : ModuleId
  visibility : Visibility
  deriving BEq, Repr, Lean.FromJson

def namedReexport (scope : ModuleId) (alias : String) (visibility : Visibility)
    (source : Binding) : Option Binding :=
  if source.visibility.permits scope && source.visibility.covers visibility then
    some { source with scope, name := alias, visibility }
  else none

def lookupAt (scope useSite : ModuleId) (name : String) (space : Namespace)
    (bindings : List Binding) : List String :=
  ((bindings.filter fun b =>
    b.scope == scope && b.name == name && b.space == space &&
      b.visibility.permits useSite).map (·.identity)).eraseDups

def lookup (scope : ModuleId) (name : String) (space : Namespace)
    (bindings : List Binding) : List String :=
  lookupAt scope scope name space bindings

/-- Each inner block can shadow the next outer scope. Empty buckets
do not shadow anything; ambiguity in the first nonempty bucket does. -/
def lookupLexical : List (List String) → List String
  | [] => []
  | scope :: rest => if scope.isEmpty then lookupLexical rest else scope.eraseDups

def globStep (named : List Binding) (rules : List Glob) (known : List Binding) :
    List Binding :=
  let additions := rules.flatMap fun rule => known.filterMap fun b => do
    if b.scope != rule.source || !b.visibility.permits rule.target ||
        (b.name != "_" &&
          named.any (fun n => n.scope == rule.target && n.name == b.name && n.space == b.space)) then
      none
    else
      let vis ←
        b.visibility.intersect rule.visibility
      some { b with scope := rule.target, visibility := vis }
  (known ++ additions).eraseDups

/-- Every step adds a binding in a finite product of original declarations,
destination modules and original visibility bounds. Iterate within that bound. -/
def globClosure (named : List Binding) (rules : List Glob) : List Binding :=
  let bound := named.length * (rules.length + 1) * (rules.length + named.length + 1)
  (List.range bound).foldl (fun known _ =>
    globStep named rules known) named

/-- In either qualified call form the receiver is an ordinary explicit
argument. With no borrow marker, the argument is passed by value. -/
def qualifiedReceiverMatches (expected : Proverb.Mode) (marker : Option Proverb.Mode) : Bool :=
  marker.getD .val == expected

structure MethodCandidate where
  identity : String
  traitId : Option String
  accessible : Bool := true
  deriving BEq, Repr

/-- Typed receiver matching precedes discovery. A declared or imported
trait, prelude entry, or applicable bound supplies its identity. -/
def selectMethods (scope evidence : List String) (candidates : List MethodCandidate) :
    List MethodCandidate :=
  let visible := candidates.filter fun c =>
    c.accessible && c.traitId.all (fun t => scope.contains t || evidence.contains t)
  let inherent := visible.filter (fun c => c.traitId.isNone)
  if inherent.isEmpty then visible.eraseDups else inherent.eraseDups

/-- Anonymous bindings lack a name. Exported traits among them remain
visible for method selection through a downstream glob. -/
def exportedBindings (scope : ModuleId) (traits : List String) (bindings : List Binding) :
    List String :=
  (bindings.filterMap fun binding =>
    if binding.scope == scope && binding.visibility == .everywhere &&
       (binding.name != "_" || traits.contains binding.identity)
    then some binding.identity else none).eraseDups

structure SignatureRef where
  declaring : String
  referenced : String
  deriving BEq, Repr, Lean.FromJson

/-- Signatures supply the edges, while published paths supply the seeds.
Ordinary bodies and private fields contribute no edges. -/
def exposedDeclarations (roots : List String) (refs : List SignatureRef) : List String :=
  (List.range refs.length).foldl (fun reached _ =>
    (reached ++ (refs.filterMap fun ref =>
      if reached.contains ref.declaring then some ref.referenced else none)).eraseDups
  ) roots.eraseDups

/-- A selectable implementation contributes its own header and associated
results only once the client's surface includes its local inputs. -/
structure ExposureImpl where
  declaration : String
  localInputs : List String
  deriving BEq, Repr, Lean.FromJson

def publicSurface (roots : List String) (refs : List SignatureRef) (impls : List ExposureImpl) :
    List String :=
  (List.range (refs.length + impls.length)).foldl (fun reached _ =>
    let reached := exposedDeclarations reached refs
    (reached ++ (impls.filterMap fun impl =>
      if impl.localInputs.all (reached.contains ·) then some impl.declaration else none)).eraseDups
  ) roots.eraseDups

/-- Foreign publication follows the physical layout graph independently of
source visibility and applies even when the containing crate is executable. -/
def foreignExposure (published : List String) (layout : List SignatureRef)
    (owner : String → String) (authorized : String → String → Bool) (origin : String) :
    List String :=
  (exposedDeclarations published layout).filter fun decl => !(authorized origin (owner decl))

inductive ModuleFileError where
  | missing | ambiguous | packageBoundary | cycle
  deriving BEq, Repr

def normalizePath (base parts : List String) : Option (List String) :=
  parts.foldlM (fun path part =>
    if part == "." then some path
    else if part == ".." then if path.isEmpty then none else some (path.take (path.length - 1))
    else if part == "" || (part.splitOn "/").length != 1 then none
    else some (path ++ [part])) base

/-- File inventory uses canonical identities for containment and cycle checks.
A false declaration never queries inventory or reports a filesystem error. -/
def chooseFile (active : Bool) (sourceDir childDir : List String) (name : String)
    (pathOverride : Option (List String)) (files boundaries ancestors : List (List String)) :
    Except ModuleFileError (Option (List String)) := do
  if !active then return none
  let candidates ← match pathOverride with
    | some path => match normalizePath sourceDir path with
      | some file => pure [file]
      | none => throw .packageBoundary
    | none => pure [childDir ++ [name ++ ".prvb"], childDir ++ [name, "mod.prvb"]]
  match candidates.filter (files.contains ·) with
  | [] => throw .missing
  | [file] =>
    if boundaries.any (fun root => root == file.take root.length) then throw .packageBoundary
    else if ancestors.contains file then throw .cycle
    else return some file
  | _ => throw .ambiguous

end Reference.Organization
