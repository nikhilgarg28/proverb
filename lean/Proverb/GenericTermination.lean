import Proverb.GenericResolve

namespace Proverb.Generics

private def traitScope (t : TraitDecl) (a : TraitApplication) : Types × Indices :=
  (("Self",a.receiver) :: ((t.parameters.map (·.name)).zip a.types), t.indices.zip a.indices)

/-- Projection queries occurring anywhere in an ordinary type. The output of
a projection is never assumed to have the size of its written arguments. -/
partial def projections : Ty → List (TraitApplication × String)
  | .assoc i s ts is m _ =>
      ({name := i, receiver := s, types := ts, indices := is},m) ::
        (projections s ++ ts.flatMap projections)
  | .apply _ ts _ => ts.flatMap projections
  | .ptr t | .array t _ | .slice t => projections t
  | .fnPtr ps r => projections r ++ ps.flatMap (fun (_,t) => projections t)
  | .externFn ps r => projections r ++ ps.flatMap (fun (_,t) => projections t)
  | _ => []

private def applicationProjections (a : TraitApplication) : List (TraitApplication × String) :=
  (a.receiver :: a.types).flatMap projections

private inductive Operation where
  | evidence (traitName : String)
  | normalize (traitName member : String)
  | classes
  | associatedClasses (traitName member : String)
  deriving BEq, Inhabited

private structure Query where
  operation : Operation
  arguments : List Ty
  deriving Inhabited

private structure Node where
  operation : Operation
  parameters : List String
  head : List Ty
  queries : List Query := []
  deriving Inhabited

private def Node.inputs (n : Node) : List Ty := n.head ++ n.parameters.map Ty.param
private def evidenceQuery (a : TraitApplication) : Query :=
  ⟨.evidence a.name,a.receiver :: a.types⟩
private def normalizationQueries (t : Ty) : List Query :=
  (projections t).map fun (a,m) => ⟨.normalize a.name m,a.receiver :: a.types⟩
private def classQuery (t : Ty) : Query :=
  match t with
  -- For a written array, the class query always continues at its element.
  -- Keep that known structure when composing dependencies through aggregates.
  | .array element _ => classQuery element
  | .assoc n s ts _ m _ => ⟨.associatedClasses n m,s :: ts⟩
  | _ => ⟨.classes,[t]⟩

private def requiredBounds (p : Program) (d : ImplDecl) : List TraitApplication := Id.run do
  let mut bounds := d.bounds
  if let some t := p.traits.find? (·.name == d.application.name) then
    let (ts,is) := traitScope t d.application
    bounds := bounds ++ t.bounds.map (substApplication ts is)
    for a in t.associated do
      if let some value := d.associated.find? (·.name == a.name) then
        let ownArgs := value.indices.map Term.var
        let own : Ty := .assoc t.name d.application.receiver d.application.types d.application.indices a.name ownArgs
        let replacement := fun ty => replaceType own value.value (subst ts (a.indices.zip ownArgs ++ is) ty)
        bounds := bounds ++ a.bounds.map fun b =>
          {b with
            receiver := replacement b.receiver
            types := b.types.map replacement
            indices := b.indices.map (·.substMany (a.indices.zip ownArgs ++ is))}
  return bounds

/-- Evidence, normalization and class evaluation form one dependency system.
In particular, classes of an associated output can re-enter the bounds needed
by the implementation that defines that output. -/
private def nodes (p : Program) : List Node := Id.run do
  let mut nodes := []
  for d in p.impls do
    let head := d.application.receiver :: d.application.types
    let parameters := d.parameters.map (·.name)
    let bounds := requiredBounds p d
    let projected := head ++ bounds.flatMap (fun b => b.receiver :: b.types) ++ d.equalities.flatMap (fun (a,b) => [a,b])
    let queries := bounds.map evidenceQuery ++ projected.flatMap normalizationQueries ++
      (d.parameters.filter fun a => a.copy || a.discard).map (fun a => classQuery (.param a.name))
    nodes := nodes ++ [{operation := .evidence d.application.name,parameters,head,queries}]
    for a in d.associated do
      let prerequisite := evidenceQuery d.application
      let normalizations := normalizationQueries a.value
      nodes := nodes ++ [
        {
          operation := .normalize d.application.name a.name,parameters,head,
          queries := prerequisite :: normalizations},
        {
          operation := .associatedClasses d.application.name a.name,parameters,head,
          queries := prerequisite :: classQuery a.value :: normalizations}]
  for d in p.genericStructs do
    let parameters := d.parameters.map (·.name)
    let head := [Ty.apply d.definition.name (parameters.map Ty.param) (d.indices.map Term.var)]
    let fields := d.definition.fields.map (·.2)
    nodes := nodes ++ [{
      operation := .classes,parameters,head,
      queries := fields.map classQuery ++ fields.flatMap normalizationQueries}]
  for d in p.genericEnums do
    let parameters := d.parameters.map (·.name)
    let head := [Ty.apply d.definition.name (parameters.map Ty.param) (d.indices.map Term.var)]
    let fields := d.definition.variants.flatMap (·.2)
    nodes := nodes ++ [{
      operation := .classes,parameters,head,
      queries := fields.map classQuery ++ fields.flatMap normalizationQueries}]
  nodes := nodes ++ [{
    operation := .classes,parameters := ["element"],
    head := [.array (.param "element") 0],queries := [classQuery (.param "element")]}]
  return nodes

/-- Unknown projections are opaque size variables. Equal written projections
share a variable, but no size relation to their inputs is guessed. -/
private partial def sizePattern (parameters : List String) (t : Ty)
    (unknown : List Ty) : GenericHead.Pattern × List Ty := Id.run do
  if let .array u _ := t then
    let (p,next) := sizePattern parameters u unknown
    return (.node "array" [p],next)
  let (tag,children) := match t with
    | .apply n ts _ => ("apply:" ++ n,ts)
    | .ptr u => ("ptr",[u])
    | .slice u => ("slice",[u])
    | _ => ("",[])
  if !tag.isEmpty then
    let mut unknown := unknown
    let mut ps := []
    for u in children do
      let (p,next) := sizePattern parameters u unknown
      unknown := next
      ps := ps ++ [p]
    return (.node tag ps,unknown)
  if let some p := pattern parameters t then return (p,unknown)
  match unknown.idxOf? t with
  | some n => return (.variable (parameters.length + n),unknown)
  | none => return (.variable (parameters.length + unknown.length),unknown ++ [t])

private def sizePatterns (parameters : List String) (ts : List Ty) : List GenericHead.Pattern :=
  (ts.foldl (fun (out,unknown) t =>
    let (p,next) := sizePattern parameters t unknown
    (out ++ [p],next)) ([],[])).1
private partial def patternSubterm (part : GenericHead.Pattern) : GenericHead.Pattern → Bool
  | .variable _ => false
  | .node _ children => children.any fun c => c == part || patternSubterm part c

/-- Retain parameter components as well as full application arguments. Unifying
the edge with the target head exposes justified subterms, so Box<T> ->
associated<Wrap<T>> -> T does not lose the common shrinking T thread. -/
private def edge (source target : Nat) (src dst : Node) (query : Query) : Option SizeChange.Graph := do
  if query.operation != dst.operation || query.arguments.length != dst.head.length then none else do
    let sp := (sizePatterns src.parameters (query.arguments ++ src.inputs)).map (GenericHead.rename 0)
    let tp := (sizePatterns dst.parameters (dst.head ++ dst.inputs)).map (GenericHead.rename 1)
    let equations := (sp.take query.arguments.length).zip (tp.take dst.head.length)
    let observed := sp.drop query.arguments.length ++ tp.drop dst.head.length
    let observed ← GenericHead.solveObserved equations observed
    let caller := observed.take src.inputs.length
    let callee := observed.drop src.inputs.length
    let relation := fun a b => if a == b then SizeChange.Rel.weak
      else if patternSubterm b a then .strict else .unknown
    return {
      source,target,rows := caller.length,cols := callee.length
      entries := caller.flatMap fun a => callee.map (relation a)}

def dependencyGraph (p : Program) : List Nat × List SizeChange.Graph :=
  let ns := nodes p
  (ns.map (·.inputs.length),ns.zipIdx |>.flatMap fun (source,i) =>
    source.queries.flatMap fun q => ns.zipIdx |>.filterMap fun (target,j) => edge i j source target q)

def checkResolutionTermination (p : Program) : Except String Unit := do
  let traitArities := p.traits.map (fun t => t.parameters.length + 1)
  let traitEdges := p.traits.zipIdx |>.flatMap fun (t,source) =>
    let inputs := Ty.param "Self" :: t.parameters.map (fun a => Ty.param a.name)
    t.bounds.flatMap fun b =>
      p.traits.zipIdx |>.filterMap fun (u,target) =>
        if b.name == u.name then some (relationGraph source target inputs (b.receiver :: b.types)) else none
  if !SizeChange.terminates traitArities traitEdges then
    throw "supertrait evidence has a cycle without size-change descent"
  let (arities,edges) := dependencyGraph p
  if !SizeChange.terminates arities edges then
    throw "bound resolution, class checking or associated normalization has a cycle without size-change descent"

private def wrap (t : Ty) : Ty := .apply "Wrap" [t] []
private def convert (self dst : Ty) : TraitApplication :=
  {name := "Convert",receiver := self,types := [dst]}
private def wrapper : ImplDecl := {
  name := "wrapper"
  parameters := [{name := "T"}]
  application := convert (wrap (.param "T")) (.int 32)
  bounds := [convert (.param "T") (.int 32)] }

#guard (checkResolutionTermination {impls := [wrapper]}).isOk
private def growingDestination : ImplDecl := {
  name := "growing-destination"
  parameters := [{name := "T"},{name := "D"}]
  application := convert (wrap (.param "T")) (.param "D")
  bounds := [convert (.param "T") (wrap (.param "D"))] }
#guard (checkResolutionTermination {impls := [growingDestination]}).isOk
#guard !(checkResolutionTermination {impls := [{wrapper with bounds := [wrapper.application]}]}).isOk
private def next (t : Ty) : Ty := .assoc "Family" t [] [] "Out" []
private def directCycle : ImplDecl := {
  name := "direct-cycle"
  application := {name := "Family",receiver := .named "S"}
  associated := [{name := "Out",value := next (.named "S")}] }
#guard !(checkResolutionTermination {impls := [directCycle]}).isOk
private def decreasingProjection : ImplDecl := {
  name := "decreasing-projection"
  parameters := [{name := "T"}]
  application := {name := "Family",receiver := wrap (.param "T")}
  associated := [{name := "Out",value := next (.param "T")}] }
#guard (checkResolutionTermination {impls := [decreasingProjection]}).isOk
-- Unknown projection output cannot justify a recursive bound.
private def projectionBound : ImplDecl := {
  name := "projection-bound"
  parameters := [{name := "T"}]
  application := convert (wrap (.param "T")) (.int 32)
  bounds := [convert (next (.param "T")) (.int 32)] }
#guard !(checkResolutionTermination {impls := [projectionBound,decreasingProjection]}).isOk
#guard !(checkResolutionTermination {traits := [{name := "Loop",bounds := [
  {name := "Loop",receiver := .param "Self"}]}]}).isOk
#guard !(checkResolutionTermination {traits := [
  {name := "A",bounds := [{name := "B",receiver := .param "Self"}]},
  {name := "B",bounds := [{name := "A",receiver := .param "Self"}]}]}).isOk

private def classCycle (recursive : Bool) : Program := {
  traits := [{name := "Foo",associated := [{name := "Out",discard := false}]}]
  impls := [{
    name := "foo-wrap",parameters := [{name := "T"}]
    application := {name := "Foo",receiver := wrap (.param "T")}
    associated := [{name := "Out",value := .param "T"}]}]
  genericStructs := [{
    parameters := [{name := "T",discard := false}]
    definition := {name := "Wrap",fields := [("v",.param "T")]}},{
    parameters := [{name := "T",discard := false}]
    definition := {name := "Rec",fields := [("v",.assoc "Foo"
      (wrap (if recursive then .apply "Rec" [.param "T"] [] else .param "T")) [] [] "Out" [])]}}] }

-- The class needed by an implementation can recursively demand that very
-- implementation through an aggregate field. The nonrecursive counterpart
-- keeps a strict thread through the common parameter despite the wrappers.
#guard !(checkResolutionTermination (classCycle true)).isOk
#guard (checkResolutionTermination (classCycle false)).isOk
private def arrayField (recursive : Bool) : Program :=
  let param := Ty.param "T"
  let table := Ty.apply "Table" [param] []
  let entry := Ty.apply "Entry" [if recursive then table else param] []
  {genericStructs := [{parameters := [{name := "T"}], definition := {
    name := "Table", fields := [("rows", .array (.array entry 2) 3)]}}],
   genericEnums := [{parameters := [{name := "T"}], definition := {
    name := "Entry", variants := [("Occupied",[param]), ("Missing",[])]}}]}

#guard (checkResolutionTermination (arrayField false)).isOk
#guard !(checkResolutionTermination (arrayField true)).isOk

private def classRequirementCycle : Program :=
  let p := classCycle true
  {p with impls := p.impls.map fun d =>
    {d with associated := [{name := "Out",value := .int 32}]}}
-- Even a nonrecursive output needs its implementation's class evidence first.
#guard !(checkResolutionTermination classRequirementCycle).isOk

end Proverb.Generics
