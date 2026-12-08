import Proverb.TypedPostcondition

/-! Independent, optional source-control metadata over ordinary typed kernel
obligations. The kernel path telescope and source-visible facts are distinct:
leaving a lexical scope removes facts and rewrites even though its runtime-call
binders remain in the certificate telescope. No event is an assumed proof.

This first increment supports nested lexical scopes and proof sites in terminal
Boolean branches / early returns. A source event reached through more than one
predecessor fails explicitly until the checked source-join interface is added.
Loops likewise remain unsupported by the ordinary typed obligation. -/
namespace Proverb.ProofControl
open TypedPostcondition

abbrev ScopeId := Nat
abbrev SiteId := Nat
abbrev FactId := Nat

private def shift (amount : Nat) (term : LTerm) : LTerm :=
  let rec go (depth : Nat) : LTerm → LTerm
    | .bound i => .bound (if i < depth then i else i + amount)
    | .app f x => .app (go depth f) (go depth x)
    | .lam d b => .lam (go depth d) (go (depth + 1) b)
    | .pi d b => .pi (go depth d) (go (depth + 1) b)
    | .letE d v b => .letE (go depth d) (go depth v) (go (depth + 1) b)
    | t => t
  go 0 term

private def equal (model left right : LTerm) : LTerm :=
  [model,left,right].foldl ProofKernel.Term.app (.constant "Eq" [1])

private def contains (needle : LTerm) : LTerm → Bool
  | term@(.app f x) => term == needle || contains needle f || contains needle x
  | term@(.lam d b) | term@(.pi d b) =>
    term == needle || contains needle d || contains (shift 1 needle) b
  | term@(.letE d v b) =>
    term == needle || contains needle d || contains needle v || contains (shift 1 needle) b
  | term => term == needle

inductive FactOrigin where
  | runtime (binder : BinderOrigin)
  | named (id : FactId)
  | namedValue (id : FactId)
  | anonymous (id : FactId)
  | joinValue (site : SiteId) (name : String)
  deriving BEq, Repr, Inhabited

def FactOrigin.binding : FactOrigin → Option FactId
  | .named id | .namedValue id => some id
  | _ => none

structure VisibleFact where
  origin : FactOrigin
  owner : ScopeId
  type : LTerm
  proof : LTerm
  deriving BEq, Repr, Inhabited

structure ActiveRewrite where
  id : Nat
  owner : ScopeId
  model : LTerm
  left : LTerm
  right : LTerm
  proof : LTerm
  deriving BEq, Repr, Inhabited

structure SourceView where
  /-- Oldest first; the permanent outer frame is 0. -/
  scopes : List ScopeId := [0]
  facts : List VisibleFact := []
  rewrites : List ActiveRewrite := []
  deriving BEq, Repr, Inhabited

private def SourceView.owner (view : SourceView) : ScopeId :=
  view.scopes.getLast?.getD 0

private def guardedValue : LTerm → Option LTerm
  | .app (.app (.app (.constant "Eq" [1]) (.constant "Bool" [])) value) (.constant "Bool.true" [])
  | .app (.app (.app (.constant "Eq" [1]) (.constant "Bool" [])) value) (.constant "Bool.false" []) => some value
  | _ => none

private def comparisonValue : LTerm → Option LTerm
  | .app (.app (.constant "And" []) (.pi premise _)) _ => guardedValue premise
  | _ => none

private def joinedValue : LTerm → Option LTerm
  | .app (.app (.app (.constant "Eq" [1]) _) value) _ => some value
  | _ => none

/-- Control facts survive a lexical block: a dominating guard and the exact
primitive comparison relations and checked conditional-value equations needed
to interpret its captured Bool result. The finite dependency closure uses only
these model-origin facts; ordinary callee guarantees and source-proved facts
are never promoted this way. -/
private def SourceView.controlFacts (view : SourceView) : List FactOrigin := Id.run do
  let mut values := view.facts.filterMap fun f => match f.origin with
    | .runtime (.branchGuard ..) => guardedValue f.type
    | _ => none
  let dependencies := view.facts.filterMap fun f => match f.origin with
    | .runtime (.comparisonFacts _) => (comparisonValue f.type).map fun value => (f,value)
    | .joinValue _ _ => (joinedValue f.type).map fun value => (f,value)
    | _ => none
  let mut selected := view.facts.filterMap fun f => match f.origin with
    | .runtime (.branchGuard ..) | .runtime (.enumGuard ..) => some f.origin
    | _ => none
  -- This is saturation of a finite set of at most dependencies.length nodes,
  -- not a recursion-depth acceptance limit.
  for _ in List.range dependencies.length do
    for (fact,value) in dependencies do
      if selected.contains fact.origin then continue
      unless values.contains value do continue
      selected := selected ++ [fact.origin]
      for (_,value) in dependencies do
        if contains value fact.type && !values.contains value then values := values ++ [value]
  return selected

def SourceView.enterBinder (view : SourceView) (binder : PlanBinder) : SourceView :=
  let facts := view.facts.map fun f => {f with type := shift 1 f.type,proof := shift 1 f.proof}
  let rewrites := view.rewrites.map fun r => {r with
    model := shift 1 r.model,left := shift 1 r.left,right := shift 1 r.right,proof := shift 1 r.proof}
  let isFact := match binder.origin with
    | .entryRequirement | .callGuarantee _ | .resourceProof .. | .resourceSnapshotRange _
    | .comparisonFacts _ | .branchGuard _ _ | .enumGuard _ _ => true
    | _ => false
  let fact : VisibleFact := {
    origin := .runtime binder.origin,owner := view.owner,
    type := shift 1 binder.domain,proof := .bound 0}
  let facts := if isFact then facts ++ [fact] else facts
  {view with facts,rewrites}

inductive EventKind where
  | enter (parent child : ScopeId)
  | leave (scope : ScopeId)
  | proofSite (id : SiteId)
  /-- A proof already produced at a source statement; checked here before it
  becomes a known fact. Its term/type are in this exact point's telescope. -/
  | proved (id : FactId) (type proof : LTerm)
  | boundProof (id : FactId) (type proof : LTerm)
  | boundValue (id : FactId) (type value : LTerm)
  /-- An explicit returned proof value bound in an outer scope. Assignments to
  existing kept bindings additionally need their versioned type template and
  are a later increment; this event cannot silently replace such a binding. -/
  | exportProof (target : ScopeId) (id : FactId) (type proof : LTerm)
  /-- Only ordinary homogeneous === equations are represented by this initial
  event adapter. Logical iff and kept assignments are not silently ignored. -/
  | rewrite (id : Nat) (model left right proof : LTerm)
  deriving BEq, Repr, Inhabited

structure Event where
  boundary : Boundary
  kind : EventKind
  deriving BEq, Repr, Inhabited

structure SourcePoint where
  id : SiteId
  boundary : Boundary
  kernel : PointState
  source : SourceView
  deriving BEq, Repr, Inhabited

structure ControlPlan where
  conditionType : LTerm
  /-- This is still the ordinary per-path obligation, not a source join scope. -/
  kernel : Plan
  points : List SourcePoint

private def kernelAt (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (domains : List LTerm) (proof type : LTerm) : Except String Unit :=
  ProofKernel.check env {
    definitions
    term := domains.foldr ProofKernel.Term.lam proof
    type := domains.foldr ProofKernel.Term.pi type}

/-- Check the conditional part of a local proof assumption at a reconstructed
source point. The returned term has type P → goal in that point's telescope.
It cannot supply P. Authorizing a source site to introduce P is separate. -/
def SourcePoint.conditionalProof (point : SourcePoint) (env : Lean.Environment)
    (defs : List ProofKernel.Definition) (written expected : Option LTerm)
    (goal body : LTerm) : Except String LTerm := do
  let some premise := written.orElse (fun _ => expected) | throw "missing expected proof type"
  let domains := point.kernel.telescope.map (·.domain)
  kernelAt env defs domains premise (.sort 0)
  if let some target := expected then
    if written.isSome then
      -- The type of the same hypothesis checks definitional equality in this context.
      kernelAt env defs (domains ++ [premise]) (.bound 0) (shift 1 target)
  kernelAt env defs domains goal (.sort 0)
  let result := ProofKernel.Term.lam premise body
  kernelAt env defs domains result (.pi premise (shift 1 goal))
  return result

/-- Replay a source event in its exact kernel telescope. Loop trace contexts
use this domain-only interface without inventing ordinary binder provenance. -/
def SourceView.eventAt (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (domains : List LTerm) (view : SourceView) (event : EventKind) : Except String SourceView := do
  match event with
  | .enter parent child =>
    unless parent == view.owner do throw "proof-control metadata: lexical parent is not current"
    if child == 0 || view.scopes.contains child then throw "proof-control metadata: duplicate active scope"
    return {view with scopes := view.scopes ++ [child]}
  | .leave scope =>
    unless scope != 0 && view.owner == scope do throw "proof-control metadata: scopes must close in lexical order"
    let parent := view.scopes.dropLast.getLast?.getD 0
    let control := view.controlFacts
    return {
      scopes := view.scopes.dropLast
      facts := view.facts.filterMap fun f =>
        if f.owner != scope then some f
        else if control.contains f.origin then some {f with owner := parent}
        else none
      rewrites := view.rewrites.filter (·.owner != scope)}
  | .proofSite _ => return view
  | .proved id type proof | .boundProof id type proof =>
    let named := match event with | .boundProof .. => true | _ => false
    let origin := if named then FactOrigin.named id else .anonymous id
    if view.facts.any (fun f => f.origin == origin || (named && f.origin.binding == some id)) then
      throw "proof-control metadata: duplicate visible proof binding"
    kernelAt env definitions domains proof type
    kernelAt env definitions domains type (.sort 0)
    return {view with facts := view.facts ++ [{origin,owner := view.owner,type,proof}]}
  | .boundValue id type value =>
    let origin := FactOrigin.namedValue id
    if view.facts.any (fun f => f.origin.binding == some id) then
      throw "proof-control metadata: duplicate visible logical binding"
    kernelAt env definitions domains type (.sort 1)
    kernelAt env definitions domains value type
    return {view with facts := view.facts ++ [{origin,owner := view.owner,type,proof := value}]}
  | .exportProof target id type proof =>
    unless target != view.owner && view.scopes.contains target do
      throw "proof-control metadata: an explicit proof export needs an active outer scope"
    kernelAt env definitions domains proof type
    kernelAt env definitions domains type (.sort 0)
    let origin := FactOrigin.named id
    if view.facts.any (fun f => f.origin.binding == some id && f.owner == target) then
      throw "proof-control metadata: kept proof assignments are not represented"
    return {view with facts := view.facts ++ [{origin,owner := target,type,proof}]}
  | .rewrite id model left right proof =>
    if view.rewrites.any (·.id == id) then throw "proof-control metadata: duplicate active rewrite"
    if contains left right then throw "proof-control metadata: a rewrite source occurs in its replacement"
    kernelAt env definitions domains proof (equal model left right)
    return {view with rewrites := view.rewrites ++ [{id,owner := view.owner,model,left,right,proof}]}

private partial def collect (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (events : List Event) (view : SourceView) : Plan → Except String (List SourcePoint)
  | .goal _ => pure []
  | .intro binder next => collect env definitions events (view.enterBinder binder) next
  | .split yes no => do
    let left ← collect env definitions events view yes
    let right ← collect env definitions events view no
    return left ++ right
  | .point boundary state next => do
    let mut view := view
    let mut points := []
    for event in events.filter (·.boundary == boundary) do
      view ← view.eventAt env definitions (state.telescope.map (·.domain)) event.kind
      if let .proofSite id := event.kind then
        points := points ++ [{id,boundary,kernel := state,source := view}]
    return points ++ (← collect env definitions events view next)

/-- Apply a lexical or checked proof event once in an already established
source context. Persistent joins use this instead of replaying source proof
search under each predecessor's private telescope. -/
def SourcePoint.applyEvent (point : SourcePoint) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (event : EventKind) : Except String SourcePoint := do
  return {point with source := ← point.source.eventAt env definitions (point.kernel.telescope.map (·.domain)) event}

/-- Derive runtime binders from actual core and replay only metadata for source
scope. Missing, duplicated, unreachable, and continuing-join events fail closed;
they are never erased just because the final runtime postcondition is provable.
The event list's order is significant at a shared statement boundary. -/
def derive (env : Lean.Environment) (functions : List FnDecl) (f : FnDecl)
    (post : Proverb.TypedPostcondition) (events : List Event)
    (parameters : List TypeParameter := []) (genericFns : List GenericFnDecl := [])
    (program : Program := {}) (bounds : List TraitApplication := [])
    (sharedSites : Bool := false) : Except String ControlPlan := do
  let plan ← obligationPlan functions f post parameters genericFns program bounds true
  let boundaries := plan.plan.points.map Prod.fst
  let mut ids : List SiteId := []
  for event in events do
    let count := (boundaries.filter (· == event.boundary)).length
    if count == 0 then throw "proof-control metadata: source event is unreachable or has no exact core boundary"
    if count != 1 then
      unless sharedSites && (match event.kind with
        | .proofSite _ | .enter .. | .leave .. => true
        | _ => false) do
        throw "proof-control metadata: continuing source joins are not represented"
    if let .proofSite id := event.kind then
      if ids.contains id then throw "proof-control metadata: source proof site is mapped more than once"
      ids := ids ++ [id]
  let points ← collect env program.logicalDefinitions events {} plan.plan
  return {conditionType := plan.conditionType,kernel := plan.plan,points}

end Proverb.ProofControl
