import Proverb.ProofLoopTrace
import Proverb.ProofJoin

/-! Source contexts over independently derived loop trace points. The trace
and ordinary core admission remain prerequisites. Specialization replaces only
an actual invariant binder by a checked predicate, transporting every dependent
domain and captured term. Its result is a specialized body context, not a proof
of the original existential loop VC; entry and every backedge still require
ProofLoop.dischargeInvariant. Source events reuse the ordinary lexical policy.

This layer represents explicit kept proofs, not permissions or arbitrary
logical values. It does not infer a kept template or expose private break facts
at the loop's shared source exit. -/
namespace Proverb.ProofLoopSource
open ProofLoopTrace
abbrev Term := ProofKernel.Term

private def apply (fn : Term) (arguments : List Term) := arguments.foldl ProofKernel.Term.app fn
private def checkAt (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (domains : List Term) (term type : Term) : Except String Unit :=
  ProofKernel.check env {
    definitions
    term := domains.foldr ProofKernel.Term.lam term
    type := domains.foldr ProofKernel.Term.pi type}

private def checkPoint (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (point : Point) : Except String Unit := do
  let domains := point.telescope.map (·.domain)
  checkAt env definitions domains point.goal (.sort 0)
  for (name,value) in point.state.locals do
    let some ty := point.state.types.lookup name | throw "loop source: local has no runtime type"
    if let some value := value then
      checkAt env definitions domains value (← RuntimeModel.captured env definitions domains point.state.models ty (some value))

private def stateUsing (images : List Term) (state : ProofLoop.State) : Except String ProofLoop.State := do
  let locals ← state.locals.mapM fun (name,value) => do
    let value ← value.mapM (ProofJoin.substitute images)
    pure (name,value)
  let models ← state.models.mapM fun (name,value) => return (name,← ProofJoin.substitute images value)
  let evidence ← state.evidence.mapM fun (application,value) => return (application,← ProofJoin.substitute images value)
  let entryInputs ← state.entryInputs.mapM fun (name,value) => return (name,← ProofJoin.substitute images value)
  return {state with locals,models,evidence,entryInputs}

structure Specialized where
  point : Point
  /-- Images of every original binder in the complete specialized telescope.
  They are substitution data, never a proof of the unspecialized body. -/
  images : List Term
  deriving Inhabited

/-- A predicate is written in the exact prefix before the named invariant.
All following domains, locals, generic evidence and frozen entry captures are
substituted together, including occurrences below Pi/lambda/let binders. -/
def specialize (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (point : Point) (path : TypedPostcondition.StatementPath) (label : String)
    (predicate : Term) : Except String Specialized := do
  let selected := point.telescope.filter (·.origin == .invariant path label)
  unless selected.length == 1 do throw "loop source: the exact invariant binder is absent or duplicated"
  let preceding := point.telescope.takeWhile (·.origin != .invariant path label)
  let binder := selected[0]!
  checkAt env definitions (preceding.map (·.domain)) predicate binder.domain
  let mut telescope := preceding
  let mut images := (List.range preceding.length).map (fun i => ProofKernel.Term.bound (preceding.length-1-i)) ++ [predicate]
  for binder in point.telescope.drop (preceding.length+1) do
    let domain ← ProofJoin.substitute images binder.domain
    telescope := telescope ++ [{binder with domain}]
    images := images.map (ProofLoop.shift 1) ++ [.bound 0]
  let point := {point with
    telescope
    state := ← stateUsing images point.state
    goal := ← ProofJoin.substitute images point.goal}
  checkPoint env definitions point
  return {point,images}

structure KeptBinding where
  id : Nat
  owner : ProofControl.ScopeId
  places : List (String × Ty)
  family : Term
  deriving Inhabited

structure Context where
  point : Point
  source : ProofControl.SourceView := {}
  kept : List KeptBinding := []
  deriving Inhabited

private def currentValues (point : Point) (places : List (String × Ty)) : Except String (List Term) :=
  places.mapM fun (name,ty) => do
    unless point.state.types.lookup name == some ty do throw "loop source: kept place changed its runtime type"
    point.state.read (.copy (.loc name))

private def familyType (env : Lean.Environment) (definitions : List ProofKernel.Definition) (point : Point) (places : List (String × Ty)) : Except String Term := do
  let domains ← places.zipIdx.mapM fun ((name,ty),index) => do
    let model ← RuntimeModel.captured env definitions (point.telescope.map (·.domain))
      point.state.models ty ((point.state.locals.lookup name).getD none)
    pure (ProofLoop.shift index model)
  return domains.foldr ProofKernel.Term.pi (.sort 0)

/-- Initialize only at a real function-entry telescope. Runtime guarantees
cannot be fabricated by constructing a later trace point as an entry. -/
def Context.initial (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (point : Point) : Except String Context := do
  unless point.boundary == {path := [],phase := .before} do
    throw "loop source: initial context is not the function-entry boundary"
  unless point.telescope.all (fun binder => match binder.origin with
    | .ordinary (.model _) | .ordinary (.snapshotType _) | .ordinary (.logicalEvidence _) | .ordinary (.parameter _ _) => true
    | _ => false) do throw "loop source: initial context contains non-entry premises"
  checkPoint env definitions point
  return {point}

def Context.event (context : Context) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (event : ProofControl.EventKind) : Except String Context := do
  let source ← context.source.eventAt env definitions (context.point.telescope.map (·.domain)) event
  return {context with source,kept := context.kept.filter (fun binding => source.scopes.contains binding.owner)}

private def enclosingLoops (path : TypedPostcondition.StatementPath) : List TypedPostcondition.StatementPath := Id.run do
  let mut parents := []
  let mut preceding := []
  for step in path do
    if step == .loopBody then parents := parents ++ [preceding]
    preceding := preceding ++ [step]
  return parents

private def enclosingArms (path : TypedPostcondition.StatementPath) : List TypedPostcondition.StatementPath := Id.run do
  let mut parents := []
  let mut preceding := []
  for step in path do
    preceding := preceding ++ [step]
    if let .arm _ := step then parents := parents ++ [preceding]
  return parents

private def forwardBoundary (current next : TypedPostcondition.Boundary) : Bool :=
  let rec ordered : TypedPostcondition.StatementPath → TypedPostcondition.StatementPath → Bool
    | [],[] => current.phase == .before || next.phase == .after
    | [],_::_ => current.phase == .before
    | _::_,[] => next.phase == .after
    | a::left,b::right => if a == b then ordered left right else a == .seqLeft && b == .seqRight
  ordered current.path next.path

/-- Advance along a represented ordinary prefix. Loop heads require enterHead
and joins require the independent shared-continuation machinery; neither is
silently treated as a straight edge. -/
def Context.advance (context : Context) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (next : Point) : Except String Context := do
  unless enclosingLoops context.point.boundary.path == enclosingLoops next.boundary.path do
    throw "loop source: a loop exit requires a shared source exit context"
  let arms := enclosingArms context.point.boundary.path
  unless (enclosingArms next.boundary.path).take arms.length == arms do
    throw "loop source: leaving a branch requires a shared source continuation"
  unless forwardBoundary context.point.boundary next.boundary do
    throw "loop source: ordinary source advancement cannot follow a backward or sibling-arm edge"
  if context.point.boundary == next.boundary then
    unless context.point.telescope == next.telescope && context.point.state == next.state && context.point.goal == next.goal do
      throw "loop source: one source boundary changed its actual trace context"
  unless next.telescope.take context.point.telescope.length == context.point.telescope do
    throw "loop source: continuation changed its predecessor telescope"
  let mut source := context.source
  let mut kept := context.kept
  let suffix := next.telescope.drop context.point.telescope.length
  for binder in suffix do
    let .ordinary origin := binder.origin | throw "loop source: loop head needs explicit kept specialization"
    if let .branchGuard path tag := origin then
      unless (path ++ [TypedPostcondition.PathStep.arm (if tag then "true" else "false")]).isPrefixOf next.boundary.path do
        throw "loop source: a completed conditional requires a shared source continuation"
    if let .enumGuard path tag := origin then
      unless (path ++ [TypedPostcondition.PathStep.arm tag]).isPrefixOf next.boundary.path do
        throw "loop source: a completed match requires a shared source continuation"
    source := source.enterBinder {origin,domain := binder.domain}
    kept := kept.map fun binding => {binding with family := ProofLoop.shift 1 binding.family}
  unless next.state.entryInputs == context.point.state.entryInputs.map (fun (name,value) =>
      (name,ProofLoop.shift suffix.length value)) do
    throw "loop source: continuation retargeted a frozen entry capture"
  checkPoint env definitions next
  return {point := next,source,kept}

/-- A kept declaration is an ordinary checked proof with an explicit template
over selected source places. A template is never inferred from a later goal. -/
def Context.declareKept (context : Context) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (id : Nat) (names : List String)
    (family proof : Term) : Except String Context := do
  unless names.eraseDups.length == names.length do throw "loop source: a kept template repeats a place"
  if context.kept.any (·.id == id) then throw "loop source: duplicate kept binding"
  let places ← names.mapM fun name => do
    let some ty := context.point.state.types.lookup name | throw "loop source: unknown kept place"
    pure (name,ty)
  let domains := context.point.telescope.map (·.domain)
  checkAt env definitions domains family (← familyType env definitions context.point places)
  let type := apply family (← currentValues context.point places)
  let next ← context.event env definitions (.boundProof id type proof)
  return {next with kept := next.kept ++ [{id,owner := next.source.scopes.getLast?.getD 0,places,family}]}

/-- Writing a place leaves a kept proof about its old capture. Reassignment
checks the declared family at the actual current contents before replacement. -/
def Context.assignKept (context : Context) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (id : Nat) (proof : Term) : Except String Context := do
  let some binding := context.kept.find? (·.id == id) | throw "loop source: unknown kept binding"
  unless context.source.scopes.contains binding.owner do throw "loop source: kept binding is out of scope"
  let type := apply binding.family (← currentValues context.point binding.places)
  checkAt env definitions (context.point.telescope.map (·.domain)) proof type
  let matching := context.source.facts.filter (fun fact => fact.origin == .named id && fact.owner == binding.owner)
  unless matching.length == 1 do throw "loop source: kept proof name is absent or ambiguous"
  let facts := context.source.facts.map fun fact =>
    if fact.origin == .named id && fact.owner == binding.owner then {fact with type,proof} else fact
  return {context with source := {context.source with facts}}

private def sourceShift (source : ProofControl.SourceView) (amount : Nat) : ProofControl.SourceView :=
  {source with
    facts := source.facts.map fun fact => {fact with type := ProofLoop.shift amount fact.type,proof := ProofLoop.shift amount fact.proof}
    rewrites := source.rewrites.map fun active => {active with
      model := ProofLoop.shift amount active.model
      left := ProofLoop.shift amount active.left
      right := ProofLoop.shift amount active.right
      proof := ProofLoop.shift amount active.proof}}

structure HeadContext where
  context : Context
  path : TypedPostcondition.StatementPath
  label : String
  outerTelescope : List Binder
  places : List (String × Ty)
  kept : ProofLoop.KeptInvariant
  entryProof : Term
  obligations : ProofLoop.InvariantGoals
  deriving Inhabited

/-- Recover only explicitly selected, already declared kept names at the
actual loop head. The entry proof is checked at current entry captures; fresh
head facts are projections of the genuine specialized head premise. -/
def enterHead (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (entry : Context) (cutpoint : LoopCutpoint) (head : Point) (ids : List Nat) : Except String HeadContext := do
  unless entry.point.boundary == {path := cutpoint.path,phase := .before} &&
      entry.point.telescope == cutpoint.telescope && entry.point.state == cutpoint.state do
    throw "loop source: invariant entry does not match its actual cutpoint"
  unless ids.eraseDups.length == ids.length do throw "loop source: repeated loop kept binding"
  let headPath := cutpoint.path ++ [.loopBody]
  unless head.boundary == {path := headPath,phase := .before} do
    throw "loop source: requested point is not the actual loop body entry"
  let arity := cutpoint.carried.length
  let expected := [.invariant cutpoint.path cutpoint.label] ++
    cutpoint.carried.map (fun (name,ty) => Origin.headValue cutpoint.path name ty) ++
    [.headPremise cutpoint.path cutpoint.label]
  unless head.telescope.take entry.point.telescope.length == entry.point.telescope &&
      (head.telescope.drop entry.point.telescope.length).map (·.origin) == expected do
    throw "loop source: loop head has an unexpected binder identity or order"
  let headDomains ← cutpoint.carried.zipIdx.mapM fun ((name,ty),index) => do
    let model ← RuntimeModel.captured env definitions (entry.point.telescope.map (·.domain))
      entry.point.state.models ty ((entry.point.state.locals.lookup name).getD none)
    pure (ProofLoop.shift index model)
  unless cutpoint.invariantType == headDomains.foldr ProofKernel.Term.pi (.sort 0) do
    throw "loop source: invariant type does not match carried places"
  let mut templates : List ProofLoop.KeptTemplate := []
  let mut entryProofs := []
  let mut owners := []
  for id in ids do
    let some binding := entry.kept.find? (·.id == id) | throw "loop source: loop names an undeclared kept proof"
    let matching := entry.source.facts.filter (fun fact => fact.origin == .named id && fact.owner == binding.owner)
    let [fact] := matching | throw "loop source: entry kept proof is absent or ambiguous"
    let arguments ← binding.places.mapM fun (name,ty) => do
      unless entry.point.state.types.lookup name == some ty do throw "loop source: kept place changed type"
      match cutpoint.carried.findIdx? (·.1 == name) with
      | some index => pure (ProofKernel.Term.bound (arity-1-index))
      | none => return ProofLoop.shift arity (← entry.point.state.read (.copy (.loc name)))
    let family := headDomains.foldr ProofKernel.Term.lam (apply (ProofLoop.shift arity binding.family) arguments)
    templates := templates ++ [{id := id,family := family}]
    entryProofs := entryProofs ++ [fact.proof]
    owners := owners ++ [(id,binding.owner)]
  let domains := entry.point.telescope.map (·.domain)
  let kept ← ProofLoop.keptInvariant env definitions domains cutpoint.invariantType templates
  let entryValues ← currentValues entry.point cutpoint.carried
  let entryProof ← kept.establish env definitions domains entryValues entryProofs
  let obligations ← ProofLoop.specializeInvariant env definitions domains entry.point.goal kept.predicate
  unless obligations.type == cutpoint.invariantType do throw "loop source: entry goal describes another invariant"
  let specialized ← specialize env definitions head cutpoint.path cutpoint.label kept.predicate
  let next := specialized.point
  let headGoal := (next.telescope.drop entry.point.telescope.length).foldr
    (fun binder goal => ProofKernel.Term.pi binder.domain goal) next.goal
  unless headGoal == obligations.body do
    throw "loop source: specialized head changed the actual body obligation"
  let values ← currentValues next cutpoint.carried
  let projected ← (kept.shift (arity+1)).project env definitions (next.telescope.map (·.domain)) values (.bound 0)
  let retained := entry.source.facts.filter fun fact => match fact.origin with
    | .named id => !ids.contains id
    | _ => true
  let source := sourceShift {entry.source with facts := retained} (arity+1)
  let fresh ← projected.mapM fun (id,type,proof) => do
    let some owner := owners.lookup id | throw "loop source: projected proof lost its source owner"
    return ({origin := .named id,owner,type,proof} : ProofControl.VisibleFact)
  let context := {
    point := next
    source := {source with facts := source.facts ++ fresh}
    kept := entry.kept.map fun binding => {binding with family := ProofLoop.shift (arity+1) binding.family}}
  return {
    context,path := cutpoint.path,label := cutpoint.label,outerTelescope := entry.point.telescope
    places := cutpoint.carried,kept,entryProof,obligations}

/-- A continue passes the currently stored values of the declared kept names.
It does not search the private path context for replacement proofs. The source
must already have assigned each stale binding, and all supplied arguments are
checked against the actual model-derived backedge goal. -/
def HeadContext.backedge (head : HeadContext) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (context : Context) (raw : JumpPoint) : Except String Term := do
  unless raw.kind == .continue_ && raw.targetPath == head.path && raw.label == head.label do
    throw "loop source: backedge does not target this actual loop"
  let rawPoint : Point := {
    boundary := {path := raw.path,phase := .before},state := raw.state
    telescope := raw.telescope,goal := raw.goal}
  let selected ← specialize env definitions rawPoint head.path head.label head.kept.predicate
  unless context.point.boundary == selected.point.boundary && context.point.telescope == selected.point.telescope &&
      context.point.state == selected.point.state && context.point.goal == selected.point.goal do
    throw "loop source: current kept arguments do not describe the actual backedge"
  unless context.point.telescope.take head.outerTelescope.length == head.outerTelescope do
    throw "loop source: backedge changed the invariant's outer captures"
  let amount := context.point.telescope.length - head.outerTelescope.length
  let current := head.kept.shift amount
  let values ← currentValues context.point head.places
  let proofs ← head.kept.templates.mapM fun template => do
    let some binding := context.kept.find? (·.id == template.id)
      | throw "loop source: backedge kept binding is no longer visible"
    let matching := context.source.facts.filter fun fact =>
      fact.origin == .named template.id && fact.owner == binding.owner
    let [fact] := matching | throw "loop source: backedge kept proof is absent or ambiguous"
    pure fact.proof
  let proof ← current.establish env definitions (context.point.telescope.map (·.domain)) values proofs
  checkAt env definitions (context.point.telescope.map (·.domain)) proof context.point.goal
  return proof

end Proverb.ProofLoopSource
