import Proverb.ProofControl

/-! Checked transport from one source proof-site telescope into its actual
runtime predecessors. This is the first P2b layer, not yet a source join finder.
The source proof is checked once without predecessor-private premises. Every
edge then checks a dependent telescope substitution and the transported proof
against that edge's independently supplied ordinary obligation. -/
namespace Proverb.ProofJoin
abbrev Term := ProofKernel.Term
abbrev Telescope := List Term

private def c (name : String) : Term := .constant name []
private def apply (fn : Term) (arguments : List Term) : Term := arguments.foldl ProofKernel.Term.app fn
private def boolEq (a b : Term) : Term := apply (.constant "Eq" [1]) [c "Bool",a,b]

/-- A guarded conditional needs a value only in the branch whose guard holds.
The model parameter is arbitrary: there is no Inhabited, default value, or
phantom result for the unexecuted branch, even for an empty generic model. -/
def guardedSelectType : Term :=
  .pi (.sort 1) (.pi (c "Bool")
    (.pi (.pi (boolEq (.bound 0) (c "Bool.true")) (.bound 2))
      (.pi (.pi (boolEq (.bound 1) (c "Bool.false")) (.bound 3)) (.bound 3))))

def guardedSelect : Term :=
  let motive := .lam (c "Bool") (.pi (boolEq (.bound 3) (.bound 0)) (.bound 5))
  let selected := apply (.constant "Bool.rec" [1]) [motive,.bound 0,.bound 1,.bound 2]
  let reflexive := apply (.constant "Eq.refl" [1]) [c "Bool",.bound 2]
  .lam (.sort 1) (.lam (c "Bool")
    (.lam (.pi (boolEq (.bound 0) (c "Bool.true")) (.bound 2))
      (.lam (.pi (boolEq (.bound 1) (c "Bool.false")) (.bound 3)) (.app selected reflexive))))

def selectedValue (model condition yes no : Term) : Term :=
  apply guardedSelect [model,condition,yes,no]

private def shift (amount : Nat) (term : Term) : Term :=
  let rec go (depth : Nat) : Term → Term
    | .bound i => .bound (if i < depth then i else i + amount)
    | .app f x => .app (go depth f) (go depth x)
    | .lam d b => .lam (go depth d) (go (depth + 1) b)
    | .pi d b => .pi (go depth d) (go (depth + 1) b)
    | .letE d v b => .letE (go depth d) (go depth v) (go (depth + 1) b)
    | t => t
  go 0 term

/-- Images are oldest source binder first and are all scoped over the complete
target telescope. Binder-local variables remain local; image terms shift when
entering a lambda, Pi, or let. A missing free variable is an error. -/
def substitute (images : List Term) (term : Term) : Except String Term :=
  let rec go (depth : Nat) : Term → Except String Term
    | .bound i => do
      if i < depth then return .bound i
      let free := i - depth
      unless free < images.length do throw "proof join: source binder has no predecessor image"
      return shift depth images[images.length - 1 - free]!
    | .app f x => return .app (← go depth f) (← go depth x)
    | .lam d b => return .lam (← go depth d) (← go (depth + 1) b)
    | .pi d b => return .pi (← go depth d) (← go (depth + 1) b)
    | .letE d v b => return .letE (← go depth d) (← go depth v) (← go (depth + 1) b)
    | t => pure t
  go 0 term

private def boolean (value : Bool) : Term := c (if value then "Bool.true" else "Bool.false")
private def equal (model a b : Term) : Term := apply (.constant "Eq" [1]) [model,a,b]

private def disjoint (left : Bool) (proof : Term) : Term :=
  let family := .lam (c "Bool") (apply (.constant "Bool.rec" [1])
    [.lam (c "Bool") (.sort 0),c (if left then "False" else "True"),
      c (if left then "True" else "False"),.bound 0])
  let motive := .lam (c "Bool") (.lam (boolEq (boolean left) (.bound 0)) (.app family (.bound 1)))
  apply (.constant "Eq.rec" [0,1]) [c "Bool",boolean left,motive,c "True.intro",boolean (!left),proof]

/-- The unexecuted branch's thunk is defined by its contradictory guard, not by
choosing an arbitrary value of the result model. -/
def impossibleBranch (model condition actualGuard : Term) (actual : Bool) : Term :=
  let condition' := shift 1 condition
  let motive := .lam (c "Bool") (.lam (boolEq (shift 1 condition') (.bound 0))
    (boolEq (.bound 1) (boolean (!actual))))
  let contrary := apply (.constant "Eq.rec" [0,1])
    [c "Bool",condition',motive,.bound 0,boolean actual,shift 1 actualGuard]
  .lam (boolEq condition (boolean (!actual)))
    (apply (.constant "False.elim" [1]) [shift 1 model,disjoint actual contrary])

private def bridgeGoal (model condition guard value : Term) (actual : Bool) : Term :=
  let present := .lam (boolEq condition (boolean actual)) (shift 1 value)
  let absent := impossibleBranch model condition guard actual
  let selected := if actual then selectedValue model condition present absent
    else selectedValue model condition absent present
  equal model value selected

def guardedBridgeType (actual : Bool) : Term :=
  .pi (.sort 1) (.pi (c "Bool") (.pi (boolEq (.bound 0) (boolean actual))
    (.pi (.bound 2) (bridgeGoal (.bound 3) (.bound 2) (.bound 1) (.bound 0) actual))))

/-- A checked join-value equation from one real predecessor. Its proof is
ordinary Bool elimination and Eq transport, and is valid for every model type. -/
def guardedBridge (actual : Bool) : Term :=
  let motive := .lam (c "Bool") (.pi (boolEq (.bound 0) (boolean actual))
    (.pi (.bound 3) (bridgeGoal (.bound 4) (.bound 2) (.bound 1) (.bound 0) actual)))
  let branch (tag : Bool) :=
    let goal := bridgeGoal (.bound 3) (boolean tag) (.bound 1) (.bound 0) actual
    let proof := if tag == actual then apply (.constant "Eq.refl" [1]) [.bound 3,.bound 0]
      else apply (.constant "False.elim" [0]) [goal,disjoint tag (.bound 1)]
    .lam (boolEq (boolean tag) (boolean actual)) (.lam (.bound 2) proof)
  .lam (.sort 1) (.lam (c "Bool")
    (apply (.constant "Bool.rec" [0]) [motive,branch false,branch true,.bound 0]))

private def selectionGoal (model condition yes no guard : Term) (actual : Bool) : Term :=
  equal model (.app (if actual then yes else no) guard) (selectedValue model condition yes no)

/-- Unlike guardedBridge, this retains any already-known value of the opposite
branch. It is the checked equation used when one or both branch values are
expressible in the shared source context. -/
def selectionEquationType (actual : Bool) : Term :=
  .pi (.sort 1) (.pi (c "Bool")
    (.pi (.pi (boolEq (.bound 0) (boolean true)) (.bound 2))
      (.pi (.pi (boolEq (.bound 1) (boolean false)) (.bound 3))
        (.pi (boolEq (.bound 2) (boolean actual))
          (selectionGoal (.bound 4) (.bound 3) (.bound 2) (.bound 1) (.bound 0) actual)))))

def selectionEquation (actual : Bool) : Term :=
  let motive := .lam (c "Bool")
    (.pi (.pi (boolEq (.bound 0) (boolean true)) (.bound 3))
      (.pi (.pi (boolEq (.bound 1) (boolean false)) (.bound 4))
        (.pi (boolEq (.bound 2) (boolean actual))
          (selectionGoal (.bound 5) (.bound 3) (.bound 2) (.bound 1) (.bound 0) actual))))
  let branch (tag : Bool) :=
    let goal := selectionGoal (.bound 4) (boolean tag) (.bound 2) (.bound 1) (.bound 0) actual
    let selected := .app (if actual then .bound 2 else .bound 1) (.bound 0)
    let proof := if tag == actual then apply (.constant "Eq.refl" [1]) [.bound 4,selected]
      else apply (.constant "False.elim" [0]) [goal,disjoint tag (.bound 0)]
    .lam (.pi (boolEq (boolean tag) (boolean true)) (.bound 2))
      (.lam (.pi (boolEq (boolean tag) (boolean false)) (.bound 3))
        (.lam (boolEq (boolean tag) (boolean actual)) proof))
  .lam (.sort 1) (.lam (c "Bool")
    (apply (.constant "Bool.rec" [0]) [motive,branch false,branch true,.bound 0]))

structure SourceLemma where
  /-- Each domain is scoped over its preceding prefix. -/
  domains : Telescope
  goal : Term
  proof : Term
  deriving Inhabited

structure Predecessor where
  domains : Telescope
  /-- One image per source domain, in source declaration order. -/
  arguments : List Term
  /-- The actual VC at this predecessor; not an assumed source proof fact. -/
  goal : Term
  deriving Inhabited

structure Instance where
  goal : Term
  proof : Term
  deriving Inhabited

private def checkAt (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (domains : Telescope) (proof type : Term) : Except String Unit :=
  ProofKernel.check env {
    definitions,term := domains.foldr ProofKernel.Term.lam proof,type := domains.foldr ProofKernel.Term.pi type}

/-- Produces no source fact from a branch: all source domains must be supplied
by typed actual arguments. In particular, inventing a False join premise does
not help; every continuing predecessor would have to prove it. -/
def instantiate (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (source : SourceLemma) (predecessors : List Predecessor) : Except String (List Instance) := do
  if predecessors.isEmpty then throw "proof join: a source proof site has no continuing predecessor"
  checkAt env definitions source.domains source.goal (.sort 0)
  checkAt env definitions source.domains source.proof source.goal
  predecessors.mapM fun edge => do
    unless edge.arguments.length == source.domains.length do
      throw "proof join: predecessor substitution has the wrong arity"
    for (domain,index) in source.domains.zipIdx do
      let instantiated ← substitute (edge.arguments.take index) domain
      checkAt env definitions edge.domains edge.arguments[index]! instantiated
    let proof ← substitute edge.arguments source.proof
    let goal ← substitute edge.arguments source.goal
    checkAt env definitions edge.domains goal (.sort 0)
    checkAt env definitions edge.domains proof edge.goal
    return {goal := edge.goal,proof}

/-! The first source-join derivation covers unchanged mathematical captures,
including separately assigned equal values. Differing/branch-private captures
are explicitly pending the conditional-value telescope, never replayed as a
source proof separately on each predecessor. -/

private def lower (removed : Nat) (term : Term) : Except String Term :=
  let rec go (depth : Nat) : Term → Except String Term
    | .bound i => do
      if i < depth then return .bound i
      if i - depth < removed then throw "proof join: a private predecessor capture remains"
      return .bound (i - removed)
    | .app f x => return .app (← go depth f) (← go depth x)
    | .lam d b => return .lam (← go depth d) (← go (depth+1) b)
    | .pi d b => return .pi (← go depth d) (← go (depth+1) b)
    | .letE d v b => return .letE (← go depth d) (← go depth v) (← go (depth+1) b)
    | t => pure t
  go 0 term

private def sharedPrefix : List TypedPostcondition.PlanBinder → List TypedPostcondition.PlanBinder →
    List TypedPostcondition.PlanBinder
  | a::as,b::bs => if a == b then a :: sharedPrefix as bs else []
  | _,_ => []

structure Edge where
  domains : Telescope
  arguments : List Term
  deriving Inhabited

structure JoinedPoint where
  point : ProofControl.SourcePoint
  edges : List Edge
  deriving Inhabited

private def shiftPoint (state : TypedPostcondition.PointState) (binder : TypedPostcondition.PlanBinder) : TypedPostcondition.PointState :=
  {state with
    telescope := state.telescope ++ [binder]
    models := state.models.map fun (n,t) => (n,shift 1 t)
    evidence := state.evidence.map fun (a,t) => (a,shift 1 t)
    entryInputs := state.entryInputs.map fun (n,t) => (n,shift 1 t)
    locals := state.locals.map fun l => {l with value := l.value.map (shift 1)}}
private def shiftFact (fact : ProofControl.VisibleFact) : ProofControl.VisibleFact :=
  {fact with type := shift 1 fact.type,proof := shift 1 fact.proof}
private def shiftRewrite (r : ProofControl.ActiveRewrite) : ProofControl.ActiveRewrite :=
  {r with model := shift 1 r.model,left := shift 1 r.left,right := shift 1 r.right,proof := shift 1 r.proof}

/-- Extend an existing source telescope without rebuilding or discarding any
older capture. Every new dependent argument is checked on every predecessor.
This is the primitive used by persistent source contexts: earlier proof terms
only shift, even if their formerly current runtime place is later overwritten. -/
def JoinedPoint.extend (joined : JoinedPoint) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (binder : TypedPostcondition.PlanBinder)
    (arguments : List Term) : Except String JoinedPoint := do
  unless arguments.length == joined.edges.length && !joined.edges.isEmpty do
    throw "proof join: context extension has the wrong predecessor arity"
  let domains := joined.point.kernel.telescope.map (·.domain)
  checkAt env definitions domains (.pi binder.domain (c "True")) (.sort 0)
  for (edge,argument) in joined.edges.zip arguments do
    checkAt env definitions edge.domains argument (← substitute edge.arguments binder.domain)
  return {
    point := {joined.point with
      kernel := shiftPoint joined.point.kernel binder
      source := {joined.point.source with
        facts := joined.point.source.facts.map shiftFact
        rewrites := joined.point.source.rewrites.map shiftRewrite}}
    edges := (joined.edges.zip arguments).map fun (edge,argument) =>
      {edge with arguments := edge.arguments ++ [argument]}}

/-- Goal-independent common-context merge. Original fact types are used as-is;
active rewrites are never applied while finding common facts. Every added common
fact binder has an independently checked proof on each incoming edge. -/
def mergeCommon (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (points : List ProofControl.SourcePoint) : Except String JoinedPoint := do
  let first :: _ := points | throw "proof join: missing source predecessor"
  unless points.all (fun p => p.id == first.id && p.boundary == first.boundary && p.source.scopes == first.source.scopes) do
    throw "proof join: predecessors disagree about the source site or lexical scopes"
  if points.length == 1 then
    return {point := first,edges := [{
      domains := first.kernel.telescope.map (·.domain)
      arguments := (List.range first.kernel.telescope.length).map fun i => .bound (first.kernel.telescope.length - 1 - i)}]}
  let shared := points.foldl (fun out p => sharedPrefix out p.kernel.telescope) first.kernel.telescope
  let losses := points.map fun p => p.kernel.telescope.length - shared.length
  let lowerPairs := fun (pairs : List (String × Term)) n => pairs.mapM fun (name,value) => do
    return (name,← lower n value)
  let models ← lowerPairs first.kernel.models losses.head!
  let inputs ← lowerPairs first.kernel.entryInputs losses.head!
  let evidence ← first.kernel.evidence.mapM fun (a,t) => do return (a,← lower losses.head! t)
  for (p,loss) in points.zip losses do
    unless (← lowerPairs p.kernel.models loss) == models && (← lowerPairs p.kernel.entryInputs loss) == inputs do
      throw "proof join: generic models or entry captures disagree"
    let supplied ← p.kernel.evidence.mapM fun (a,t) => do return (a,← lower loss t)
    unless supplied == evidence do throw "proof join: logical evidence identity differs"
  let mut locals := []
  let mut readable := []
  for binding in first.kernel.locals do
    let bindings := points.filterMap fun p => p.kernel.locals.find? (·.name == binding.name)
    if bindings.length != points.length then continue
    unless bindings.all (·.ty == binding.ty) do throw "proof join: source place types disagree"
    if !(points.all fun p => p.kernel.readable.contains binding.name) || bindings.any (·.value.isNone) then
      locals := locals ++ [{binding with value := none}]
      continue
    let values ← (bindings.zip losses).mapM fun (b,n) => lower n b.value.get!
    unless values.all (· == values.head!) do
      throw "proof join: differing source capture values are not represented"
    locals := locals ++ [{binding with value := some values.head!}]
    readable := readable ++ [binding.name]
  let mut state : TypedPostcondition.PointState := {
    telescope := shared,models,evidence,entryInputs := inputs,locals,readable}
  let mut view : ProofControl.SourceView := {scopes := first.source.scopes}
  let mut edges := points.map fun p => ({
    domains := p.kernel.telescope.map (·.domain)
    arguments := (List.range shared.length).map fun i => .bound (p.kernel.telescope.length - 1 - i)} : Edge)
  for rewriteEntry in first.source.rewrites do
    let convert (r : ProofControl.ActiveRewrite) (loss : Nat) : Except String ProofControl.ActiveRewrite := do
      return {r with
        model := ← lower loss r.model
        left := ← lower loss r.left
        right := ← lower loss r.right
        proof := ← lower loss r.proof}
    let candidate ← convert rewriteEntry losses.head!
    let mut agrees := true
    for (p,loss) in points.zip losses do
      let candidates := p.source.rewrites.filter (·.id == rewriteEntry.id)
      let [other] := candidates | agrees := false; continue
      unless (← convert other loss) == candidate do agrees := false
    if agrees then view := {view with rewrites := view.rewrites ++ [candidate]}
  for candidate in first.source.facts do
    let .ok baseType := lower losses.head! candidate.type | continue
    let mut witnesses : List Term := []
    for (p,loss) in points.zip losses do
      let matching := p.source.facts.find? fun f =>
        f.origin == candidate.origin && f.owner == candidate.owner && (lower loss f.type).toOption == some baseType
      let some fact := matching | continue
      witnesses := witnesses ++ [fact.proof]
    if witnesses.length != points.length then continue
    let count := state.telescope.length - shared.length
    let domain := shift count baseType
    let commonProofs := (witnesses.zip losses).map fun (proof,loss) => (lower loss proof).toOption
    if let some proof := commonProofs.head! then
      if commonProofs.all (· == some proof) then
        view := {view with facts := view.facts ++ [{candidate with type := domain,proof := shift count proof}]}
        continue
    for (edge,witness) in edges.zip witnesses do
      let expected ← substitute edge.arguments domain
      checkAt env definitions edge.domains witness expected
    let binder : TypedPostcondition.PlanBinder := {origin := .sourceJoinFact first.id count,domain}
    state := shiftPoint state binder
    view := {view with
      facts := view.facts.map shiftFact ++ [{candidate with type := shift 1 domain,proof := .bound 0}]
      rewrites := view.rewrites.map shiftRewrite}
    edges := (edges.zip witnesses).map fun (edge,proof) => {edge with arguments := edge.arguments ++ [proof]}
  return {point := {first with kernel := state,source := view},edges}

private def runtimeModel (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (state : TypedPostcondition.PointState) (ty : Ty) (value : Option Term) : Except String Term :=
  RuntimeModel.captured env definitions (state.telescope.map (·.domain)) state.models ty value

private def guardCondition (tag : Bool) : Term → Except String Term
  | .app (.app (.app (.constant "Eq" [1]) (.constant "Bool" [])) value) rhs =>
    if rhs == boolean tag then pure value else throw "proof join: guard has the wrong Boolean constructor"
  | _ => throw "proof join: divergent predecessor is not a Boolean guard"

private def choice (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (points : List ProofControl.SourcePoint) (shared : Nat) (condition : Term)
    (tags : List Bool) (name : String) (ty : Ty) (tag : Bool)
    (joined : JoinedPoint) : Except String (JoinedPoint × Term) := do
  let some index := tags.idxOf? tag | throw "proof join: missing conditional predecessor"
  let p := points[index]!
  let value ← p.kernel.capture name
  let extra := joined.point.kernel.telescope.length - shared
  let test := shift extra condition
  let originalModel ← runtimeModel env definitions p.kernel ty (some value)
  let model := shift extra (← lower (p.kernel.telescope.length - shared) originalModel)
  if let .ok commonValue := lower (p.kernel.telescope.length - shared) value then
    return (joined,.lam (boolEq test (boolean tag)) (shift (extra+1) commonValue))
  let domain := .pi (boolEq test (boolean tag)) (shift 1 model)
  let mut arguments := []
  for ((edge,predecessor),actual) in joined.edges.zip points |>.zip tags do
    let actualTest ← substitute edge.arguments test
    let actualModel ← substitute edge.arguments model
    let guard : Term := .bound (predecessor.kernel.telescope.length - 1 - shared)
    let argument ← if tag == actual then do
      let v ← predecessor.kernel.capture name
      pure (.lam (boolEq actualTest (boolean tag)) (shift 1 v))
    else pure (impossibleBranch actualModel actualTest guard actual)
    arguments := arguments ++ [argument]
  let extended ← joined.extend env definitions
    {origin := .sourceJoinChoice joined.point.id name tag,domain} arguments
  return (extended,.bound 0)

/-- Enum continuations retain a checked current value without inventing a
payload for an arm which was not taken. A constructor reconstruction can also
retain its equality to the common scrutinee, proved by the actual arm premise.
No ordinary callee or source-learned fact is promoted into such an equation. -/
def mergeEnum (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (points : List ProofControl.SourcePoint) : Except String JoinedPoint := do
  let first :: _ := points | throw "proof enum join: missing predecessor"
  let shared := points.foldl (fun out p => sharedPrefix out p.kernel.telescope) first.kernel.telescope
  let mut origin := none
  let mut tags : List String := []
  for point in points do
    let suffix := point.kernel.telescope.drop shared.length
    let payloads := suffix.takeWhile fun b => match b.origin with
      | .enumPayload .. => true
      | _ => false
    let some guard := suffix[payloads.length]? | throw "proof enum join: missing constructor premise"
    let .enumGuard path tag := guard.origin | throw "proof enum join: divergence is not an enum arm"
    if tags.contains tag then throw "proof enum join: repeated variant predecessor"
    if let some old := origin then
      unless old == path do throw "proof enum join: predecessors name different matches"
    origin := some path
    tags := tags ++ [tag]
    unless payloads.all (fun b => match b.origin with
      | .enumPayload p t _ _ => p == path && t == tag
      | _ => false) do throw "proof enum join: payload origins differ from the guard"
  let mut changed : List (String × Ty) := []
  for binding in first.kernel.locals do
    let bindings := points.filterMap fun p => p.kernel.locals.find? (·.name == binding.name)
    if bindings.length != points.length then continue
    unless bindings.all (·.ty == binding.ty) do throw "proof enum join: place types disagree"
    unless (points.all fun p => p.kernel.readable.contains binding.name) && bindings.all (·.value.isSome) do continue
    let values := (points.zip bindings).map fun (p,b) =>
      (lower (p.kernel.telescope.length - shared.length) b.value.get!).toOption
    unless values.head!.isSome && values.all (· == values.head!) do
      changed := changed ++ [(binding.name,binding.ty)]
  let names := changed.map Prod.fst
  let skeleton := points.map fun p => {p with kernel := {p.kernel with
    locals := p.kernel.locals.map fun l => if names.contains l.name then {l with value := none} else l
    readable := p.kernel.readable.filter (!names.contains ·)}}
  let mut joined ← mergeCommon env definitions skeleton
  for (name,ty) in changed do
    let actualValues ← points.mapM fun p => p.kernel.capture name
    let model ← runtimeModel env definitions first.kernel ty (some actualValues.head!)
    let model ← lower (first.kernel.telescope.length - shared.length) model
    let model := shift (joined.point.kernel.telescope.length - shared.length) model
    joined ← joined.extend env definitions {origin := .sourceJoinValue first.id name,domain := model} actualValues
    joined := {joined with point := {joined.point with kernel := {joined.point.kernel with
      locals := joined.point.kernel.locals.map fun l => if l.name == name then {l with value := some (.bound 0)} else l
      readable := joined.point.kernel.readable ++ [name]}}}
    let mut anchors : List Term := []
    for fact in first.source.facts do
      let .runtime (.enumGuard ..) := fact.origin | continue
      let .app (.app (.app (.constant "Eq" [1]) _) a) b := fact.type | continue
      for candidate in [a,b] do
        if let .ok anchor := lower (first.kernel.telescope.length - shared.length) candidate then
          if !anchors.contains anchor then anchors := anchors ++ [anchor]
    for anchor in anchors do
      let extra := joined.point.kernel.telescope.length - shared.length
      let model := shift 1 model
      let equation := equal model (.bound 0) (shift extra anchor)
      let mut witnesses : List Term := []
      for (point,edge) in points.zip joined.edges do
        let target ← substitute edge.arguments equation
        let mut found := none
        for fact in point.source.facts do
          let .runtime (.enumGuard ..) := fact.origin | continue
          let .app (.app (.app (.constant "Eq" [1]) m) a) b := fact.type | continue
          let motive := .lam m (.lam (equal (shift 1 m) (shift 1 a) (.bound 0))
            (equal (shift 2 m) (.bound 1) (shift 2 a)))
          let reversed := apply (.constant "Eq.rec" [0,1])
            [m,a,motive,apply (.constant "Eq.refl" [1]) [m,a],b,fact.proof]
          for proof in [fact.proof,reversed] do
            if (checkAt env definitions edge.domains proof target).isOk then found := some proof
        if let some proof := found then witnesses := witnesses ++ [proof]
      if witnesses.length != points.length then continue
      joined ← joined.extend env definitions
        {origin := .sourceJoinFact first.id (joined.point.kernel.telescope.length - shared.length),domain := equation} witnesses
      joined := {joined with point := {joined.point with source := {joined.point.source with
        facts := joined.point.source.facts ++ [{
          origin := .joinValue first.id name,owner := joined.point.source.scopes.getLast?.getD 0,type := shift 1 equation,proof := .bound 0}]}}}
      break
  return joined

/-- A binary source join with changed current values. The source proof sees a
single fresh value and its conditional equality, never either private branch
context. Unknown branch results are guarded functions, so an unexecuted call
does not require an invented inhabitant of its possibly empty model type.

This operation creates one join context. Continuing later source events must
extend this context persistently; independently recomputing it after a mutation
would lose earlier logical captures and is not an implementation of source flow. -/
def mergeConditional (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (points : List ProofControl.SourcePoint) : Except String JoinedPoint := do
  if let .ok common := mergeCommon env definitions points then return common
  let sharedAll := points.foldl (fun out p => sharedPrefix out p.kernel.telescope)
    (points.head?.map (·.kernel.telescope) |>.getD [])
  if points.head?.bind (·.kernel.telescope[sharedAll.length]?) |>.any (fun b => match b.origin with
      | .enumPayload .. | .enumGuard .. => true
      | _ => false) then
    return ← mergeEnum env definitions points
  let [left,right] := points | throw "proof join: nested conditional source captures are not represented"
  let shared := sharedPrefix left.kernel.telescope right.kernel.telescope
  let some lb := left.kernel.telescope[shared.length]? | throw "proof join: missing first branch guard"
  let some rb := right.kernel.telescope[shared.length]? | throw "proof join: missing second branch guard"
  let .branchGuard lp lt := lb.origin | throw "proof join: first divergence is not a control guard"
  let .branchGuard rp rt := rb.origin | throw "proof join: first divergence is not a control guard"
  unless lp == rp && lt != rt do throw "proof join: predecessors are not opposite arms of the same branch"
  let condition ← guardCondition lt lb.domain
  unless (← guardCondition rt rb.domain) == condition do
    throw "proof join: predecessor guards name different captures"
  let tags := [lt,rt]
  let mut changed : List (String × Ty) := []
  for binding in left.kernel.locals do
    let some other := right.kernel.locals.find? (·.name == binding.name) | continue
    unless binding.ty == other.ty do throw "proof join: source place types disagree"
    unless left.kernel.readable.contains binding.name && right.kernel.readable.contains binding.name do continue
    let some lv := binding.value | continue
    let some rv := other.value | continue
    let lc := (lower (left.kernel.telescope.length - shared.length) lv).toOption
    let rc := (lower (right.kernel.telescope.length - shared.length) rv).toOption
    unless lc.isSome && lc == rc do changed := changed ++ [(binding.name,binding.ty)]
  let names := changed.map Prod.fst
  let skeleton := points.map fun p => {p with kernel := {p.kernel with
    locals := p.kernel.locals.map fun l => if names.contains l.name then {l with value := none} else l
    readable := p.kernel.readable.filter (!names.contains ·)}}
  let mut joined ← mergeCommon env definitions skeleton
  for (name,ty) in changed do
    let (next,yes) ← choice env definitions points shared.length condition tags name ty true joined
    joined := next
    let before := joined.point.kernel.telescope.length
    let (next,no) ← choice env definitions points shared.length condition tags name ty false joined
    let yes := shift (next.point.kernel.telescope.length - before) yes
    joined := next
    let originalModel ← runtimeModel env definitions left.kernel ty (some (← left.kernel.capture name))
    let model := shift (joined.point.kernel.telescope.length - shared.length)
      (← lower (left.kernel.telescope.length - shared.length) originalModel)
    let values ← points.mapM fun p => p.kernel.capture name
    joined ← joined.extend env definitions {origin := .sourceJoinValue joined.point.id name,domain := model} values
    let model := shift 1 model
    let test := shift (joined.point.kernel.telescope.length - shared.length) condition
    let yes := shift 1 yes
    let no := shift 1 no
    let equation := equal model (.bound 0) (selectedValue model test yes no)
    let mut witnesses := []
    for ((edge,predecessor),actual) in joined.edges.zip points |>.zip tags do
      let model ← substitute edge.arguments model
      let test ← substitute edge.arguments test
      let yes ← substitute edge.arguments yes
      let no ← substitute edge.arguments no
      let guard : Term := .bound (predecessor.kernel.telescope.length - 1 - shared.length)
      witnesses := witnesses ++ [apply (selectionEquation actual) [model,test,yes,no,guard]]
    let index := joined.point.kernel.telescope.length - shared.length
    joined ← joined.extend env definitions {origin := .sourceJoinFact joined.point.id index,domain := equation} witnesses
    let state := joined.point.kernel
    let view := joined.point.source
    joined := {joined with point := {joined.point with
      kernel := {state with
        locals := state.locals.map fun l => if l.name == name then {l with value := some (.bound 1)} else l
        readable := state.readable ++ [name]}
      source := {view with facts := view.facts ++ [{
        origin := .joinValue joined.point.id name,owner := view.scopes.getLast?.getD 0
        type := shift 1 equation,proof := .bound 0}]}}}
  return joined

/-- A persistent source state plus the exact runtime contexts its checked edge
substitutions target. Runtime predecessor order is stable along straight-line
continuations; a later split needs a separate control-flow operation. -/
structure FlowState where
  joined : JoinedPoint
  predecessors : List ProofControl.SourcePoint
  deriving Inhabited

/-- Inverse substitution is simultaneous across all edges. A term is represented
by a source binder only when every predecessor has that binder's actual image.
No local rewrite or goal-directed proof search changes the captured expression. -/
partial def abstractImages (edges : List Edge) (terms : List Term) : Except String Term := do
  unless !edges.isEmpty && edges.length == terms.length do
    throw "proof join: capture abstraction has the wrong predecessor arity"
  let arity := edges.head!.arguments.length
  unless edges.all (·.arguments.length == arity) do throw "proof join: capture substitutions disagree in arity"
  let rec go (depth : Nat) (values : List Term) : Except String Term := do
    for index in (List.range arity).reverse do
      if (edges.zip values).all (fun (edge,value) => value == shift depth edge.arguments[index]!) then
        return .bound (depth + arity - 1 - index)
    let first := values.head!
    match first with
    | .bound i =>
      if i < depth && values.all (· == first) then return first
      throw "proof join: current capture has no shared source image"
    | .app .. =>
      let parts ← values.mapM fun t => match t with
        | .app f a => pure (f,a)
        | _ => throw "proof join: current capture shapes differ"
      return .app (← go depth (parts.map Prod.fst)) (← go depth (parts.map Prod.snd))
    | .lam .. | .pi .. =>
      let lambda := match first with | .lam .. => true | _ => false
      let parts ← values.mapM fun t => match t,lambda with
        | .lam d b,true | .pi d b,false => pure (d,b)
        | _,_ => throw "proof join: capture binder shapes differ"
      let domain ← go depth (parts.map Prod.fst)
      let body ← go (depth+1) (parts.map Prod.snd)
      return if lambda then .lam domain body else .pi domain body
    | .letE .. =>
      let parts ← values.mapM fun t => match t with
        | .letE d v b => pure (d,v,b)
        | _ => throw "proof join: capture let shapes differ"
      return .letE (← go depth (parts.map (·.1))) (← go depth (parts.map (·.2.1)))
        (← go (depth+1) (parts.map (·.2.2)))
    | _ =>
      unless values.all (· == first) do throw "proof join: current capture constants differ"
      return first
  go 0 terms

/-- The type of a stored context value, without unfolding any source body.
The domain of a context variable is shifted from its declaration telescope.
Literal values have their fixed logical model. Other expression shapes are
visited structurally rather than guessed to have a particular model. -/
private def captureType (edge : Edge) : Term → Except String Term
  | .bound index => do
    unless index < edge.domains.length do throw "proof join: historical capture is out of scope"
    return shift (index+1) edge.domains[edge.domains.length-1-index]!
  | .nat _ => pure (c "Nat")
  | .constant "Bool.true" [] | .constant "Bool.false" [] => pure (c "Bool")
  | .constant "PUnit.unit" [1] => pure (.constant "PUnit" [1])
  | _ => throw "proof join: historical capture is not a context value"

/-- Infer a compound historical value under its actual predecessor telescope.
Every domain is checked by the native kernel through the closed lambda. -/
private def inferredCaptureType (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (edge : Edge) (value : Term) : Except String Term := do
  let mut type ← ProofKernel.infer env definitions (edge.domains.foldr ProofKernel.Term.lam value)
  for _ in edge.domains do
    let .pi _ body := type | throw "proof join: inferred capture telescope differs"
    type := body
  return type

/-- Locate a missing immutable value in the same proposition structure on all
paths. Lambda-local variables are never promoted into the outer telescope. -/
private partial def missingCapture (env : Lean.Environment) (definitions : List ProofKernel.Definition) (edges : List Edge) (terms : List Term)
    (depth : Nat := 0) : Except String (List Term × List Term) := do
  unless !edges.isEmpty && edges.length == terms.length do
    throw "proof join: historical capture predecessor arity differs"
  let arity := edges.head!.arguments.length
  for index in List.range arity do
    if (edges.zip terms).all (fun (edge,t) => t == shift depth edge.arguments[index]!) then
      throw "proof join: historical capture already has an image"
  if let .ok values := terms.mapM (lower depth) then
    unless (abstractImages edges values).isOk do
      if let .ok domains := (edges.zip values).mapM (fun (edge,value) => captureType edge value) then
        return (values,domains)
  -- Preserve common proposition/family structure before abstracting a whole
  -- expression. In particular, And components must not become an opaque Prop.
  let structural : Except String (List Term × List Term) := do
    let first := terms.head!
    match first with
    | .app .. =>
      let parts ← terms.mapM fun t => match t with
        | .app f a => pure (f,a)
        | _ => throw "proof join: named proposition shapes differ"
      match missingCapture env definitions edges (parts.map Prod.fst) depth with
      | .ok pair => pure pair
      | .error _ => missingCapture env definitions edges (parts.map Prod.snd) depth
    | .lam .. | .pi .. =>
      let lambda := match first with | .lam .. => true | _ => false
      let parts ← terms.mapM fun t => match t,lambda with
        | .lam d b,true | .pi d b,false => pure (d,b)
        | _,_ => throw "proof join: named proposition binder shapes differ"
      match missingCapture env definitions edges (parts.map Prod.fst) depth with
      | .ok pair => pure pair
      | .error _ => missingCapture env definitions edges (parts.map Prod.snd) (depth+1)
    | .letE .. =>
      let parts ← terms.mapM fun t => match t with
        | .letE d v b => pure (d,v,b)
        | _ => throw "proof join: named proposition let shapes differ"
      match missingCapture env definitions edges (parts.map (·.1)) depth with
      | .ok pair => pure pair
      | .error _ =>
        match missingCapture env definitions edges (parts.map (·.2.1)) depth with
        | .ok pair => pure pair
        | .error _ => missingCapture env definitions edges (parts.map (·.2.2)) (depth+1)
    | _ => throw "proof join: named proposition has no recoverable historical capture"
  if let .ok found := structural then return found
  let values ← terms.mapM (lower depth)
  if (abstractImages edges values).isOk then
    throw "proof join: historical capture already has a common expression"
  -- Distinct universe numerals cannot share an exact type; recursively lifting
  -- their types would only increase both numerals forever.
  if values.any (fun t => match t with | .sort _ => true | _ => false) then
    throw "proof join: historical universe numerals differ"
  let domains ← (edges.zip values).mapM fun (edge,value) => inferredCaptureType env definitions edge value
  return (values,domains)

/-- Add explicit erased arguments for historical values which have no current
runtime-place image. Dependent model arguments are recovered first. Each value
is checked on every actual edge, and later occurrences reuse its exact images.
No source fact or current runtime place is retargeted to the historical value. -/
partial def recoverImages (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (joined : JoinedPoint) (terms : List Term) (pending : List (List Term) := []) : Except String (JoinedPoint × Term) := do
  if let .ok term := abstractImages joined.edges terms then return (joined,term)
  unless !pending.contains terms do throw "proof join: cyclic historical model dependency"
  let (values,domains) ← missingCapture env definitions joined.edges terms
  let (joined,domain) ← recoverImages env definitions joined domains (terms :: pending)
  let joined ← joined.extend env definitions
    {origin := .sourceJoinFact joined.point.id joined.point.kernel.telescope.length,domain} values
  recoverImages env definitions joined terms pending

/-- Recover named proof bindings whose captured proposition changes with the
runtime values merged above. The declaration identity and lexical owner must
agree on every predecessor. The proposition is inverted through the actual
edge substitutions, never proved afresh from private branch facts. A capture
that has no shared image is reported rather than silently discarded. -/
def mergeNamedInto (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (initial : JoinedPoint) (points : List ProofControl.SourcePoint) : Except String JoinedPoint := do
  unless points.length == initial.edges.length && !points.isEmpty do
    throw "proof join: named predecessors differ from the supplied source context"
  unless (points.zip initial.edges).all (fun (p,e) => p.kernel.telescope.map (·.domain) == e.domains) do
    throw "proof join: named predecessor telescope differs"
  unless points.all (fun p => p.id == initial.point.id && p.boundary == initial.point.boundary &&
      p.source.scopes == initial.point.source.scopes) do
    throw "proof join: named predecessor source site or scopes differ"
  let mut joined := initial
  let first :: _ := points | throw "proof join: missing named-proof predecessor"
  for candidate in first.source.facts do
    let .named id := candidate.origin | continue
    let mut matching := []
    for point in points do
      let facts := point.source.facts.filter fun f => f.origin == .named id && f.owner == candidate.owner
      if facts.length > 1 then throw "proof join: duplicate named proof on a predecessor"
      if let [fact] := facts then
        unless point.source.scopes.contains fact.owner do throw "proof join: named proof has no active owner"
        let domains := point.kernel.telescope.map (·.domain)
        checkAt env definitions domains fact.type (.sort 0)
        checkAt env definitions domains fact.proof fact.type
        matching := matching ++ [fact]
    if matching.length != points.length then continue
    if joined.point.source.facts.any (·.origin == candidate.origin) then continue
    let (recovered,domain) ← recoverImages env definitions joined (matching.map (·.type))
    joined := recovered
    let ordinal := joined.point.kernel.telescope.length
    joined ← joined.extend env definitions
      {origin := .sourceJoinFact joined.point.id ordinal,domain} (matching.map (·.proof))
    joined := {joined with point := {joined.point with source := {joined.point.source with
      facts := joined.point.source.facts ++ [{candidate with type := shift 1 domain,proof := .bound 0}]}}}
  return joined

def mergeNamed (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (points : List ProofControl.SourcePoint) : Except String JoinedPoint := do
  mergeNamedInto env definitions (← mergeConditional env definitions points) points

/-- Replace a previously declared proof while retaining its lexical owner.
The source frontend separately checks the declaration template at current
captures; this transport layer checks the supplied proposition and witness. -/
def replaceNamed (view : ProofControl.SourceView) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (domains : List Term)
    (id : Nat) (type proof : Term) : Except String ProofControl.SourceView := do
  let matching := view.facts.filter (·.origin == .named id)
  let [prior] := matching | throw "proof join: assigned named proof is absent or ambiguous"
  unless view.scopes.contains prior.owner do throw "proof join: assigned named proof has no active owner"
  checkAt env definitions domains type (.sort 0)
  checkAt env definitions domains proof type
  return {view with facts := view.facts.map fun fact =>
    if fact.origin == .named id then {fact with type,proof} else fact}

/-- Advance already merged source state through a straight-line continuation.
Old model binders and explicit proof captures never disappear or retarget.
New runtime binders are reconstructed from matching actual model origins and
checked on every edge; private branch facts are not promoted to source facts.
Lexical event replay remains explicit via applyEvent. -/
private def FlowState.advanceRuntime (flow : FlowState) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (next : List ProofControl.SourcePoint) (enumArm : Bool) : Except String FlowState := do
  unless !next.isEmpty && next.length == flow.predecessors.length && next.length == flow.joined.edges.length do
    throw "proof join: persistent continuation changes predecessor count"
  let first := next.head!
  unless next.all (fun p => p.id == first.id && p.boundary == first.boundary &&
      p.source.scopes == flow.joined.point.source.scopes) do
    throw "proof join: persistent lexical transition is not represented"
  let mut suffixes := []
  let mut edges := []
  for ((previous,following),edge) in (flow.predecessors.zip next).zip flow.joined.edges do
    let old := previous.kernel.telescope
    unless following.kernel.telescope.take old.length == old &&
        edge.domains == old.map (·.domain) do
      throw "proof join: continuation does not extend its exact runtime predecessor"
    let suffix := following.kernel.telescope.drop old.length
    suffixes := suffixes ++ [suffix]
    edges := edges ++ [({
      domains := following.kernel.telescope.map (·.domain)
      arguments := edge.arguments.map (shift suffix.length)} : Edge)]
  let shape := suffixes.head!.map (·.origin)
  unless suffixes.all (fun s => s.map (·.origin) == shape) do
    throw "proof join: divergent continuation binders are not represented"
  let oldView := flow.joined.point.source
  let retained := oldView.facts.filter fun fact => match fact.origin with
    | .runtime origin => next.all fun p => p.source.facts.any (·.origin == .runtime origin)
    | _ => true
  let mut joined := {flow.joined with edges,point := {flow.joined.point with
    id := first.id,boundary := first.boundary,source := {oldView with facts := retained}}}
  for (origin,index) in shape.zipIdx do
    match origin with
    | .callFinal .. | .callResult .. | .callGuarantee .. | .comparisonResult .. | .comparisonFacts .. =>
      if enumArm then throw "proof join: match entry includes an unrelated runtime binder"
    | .enumPayload .. | .enumGuard .. =>
      unless enumArm do throw "proof join: match entry requires explicit arm transport"
    | _ => throw "proof join: continuing source branches are not represented by straight-line advance"
    let domains := suffixes.map fun suffix => shift (suffix.length - index) suffix[index]!.domain
    let domain ← abstractImages joined.edges domains
    let arguments := suffixes.map fun suffix => (ProofKernel.Term.bound (suffix.length - 1 - index))
    joined ← joined.extend env definitions {origin,domain} arguments
    let isFact := match origin with | .callGuarantee .. | .comparisonFacts .. | .enumGuard .. => true | _ => false
    if isFact && next.all (fun p => p.source.facts.any (·.origin == .runtime origin)) then
      let view := joined.point.source
      joined := {joined with point := {joined.point with source := {view with
        facts := view.facts ++ [{
          origin := .runtime origin,owner := view.scopes.getLast?.getD 0
          type := shift 1 domain,proof := .bound 0}]}}}
  let mut locals := []
  let mut readable := []
  for binding in first.kernel.locals do
    let all := next.filterMap fun p => p.kernel.locals.find? (·.name == binding.name)
    unless all.length == next.length do continue
    unless all.all (·.ty == binding.ty) do throw "proof join: continuing source place types disagree"
    if !(next.all fun p => p.kernel.readable.contains binding.name) || all.any (·.value.isNone) then
      locals := locals ++ [{binding with value := none}]
      continue
    let value ← abstractImages joined.edges (all.map (·.value.get!))
    let model ← runtimeModel env definitions joined.point.kernel binding.ty (some value)
    for (edge,actual) in joined.edges.zip all do
      let type ← substitute edge.arguments model
      let image ← substitute edge.arguments value
      let actual := actual.value.get!
      checkAt env definitions edge.domains (apply (.constant "Eq.refl" [1]) [type,actual]) (equal type image actual)
    locals := locals ++ [{binding with value := some value}]
    readable := readable ++ [binding.name]
  joined := {joined with point := {joined.point with kernel := {joined.point.kernel with locals,readable}}}
  return {joined,predecessors := next}

/-- Ordinary advancement cannot cross a match boundary implicitly. -/
def FlowState.advanceStraight (flow : FlowState) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (next : List ProofControl.SourcePoint) : Except String FlowState :=
  flow.advanceRuntime env definitions next false

/-- Enter the actual payload telescope followed by the selected-constructor
premise. Every binder and image is checked; no arbitrary body fact is promoted. -/
def FlowState.enterEnumBranch (flow : FlowState) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (next : List ProofControl.SourcePoint) : Except String FlowState := do
  for (previous,following) in flow.predecessors.zip next do
    let suffix := following.kernel.telescope.drop previous.kernel.telescope.length
    let some guard := suffix.getLast? | throw "proof join: match entry has no constructor premise"
    let .enumGuard path tag := guard.origin | throw "proof join: match entry ends with a different premise"
    unless following.boundary.phase == .before &&
        (path ++ [TypedPostcondition.PathStep.arm tag]).isPrefixOf following.boundary.path do
      throw "proof join: match entry is outside its actual arm"
    let mut names := []
    for binder in suffix.dropLast do
      let .enumPayload actual variant name _ := binder.origin | throw "proof join: match entry contains a non-payload binder"
      unless actual == path && variant == tag && (name.all fun n => !names.contains n) do
        throw "proof join: match payload origins differ or repeat"
      if let some n := name then names := n :: names
  flow.advanceRuntime env definitions next true

/-- Proof/binding/rewrite events are checked once in the shared source context;
the edge substitution remains available for ordinary final certificate checking. -/
def FlowState.applyEvent (flow : FlowState) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (event : ProofControl.EventKind) : Except String FlowState := do
  let point ← flow.joined.point.applyEvent env definitions event
  return {flow with joined := {flow.joined with point}}

/-- Enter one arm of a later source branch without forgetting earlier joins.
The supplied raw points are the immediate post-guard contexts, before arm body
statements. This only adds the actual control premise; source lexical scopes
continue to be managed explicitly by their own events. -/
def FlowState.enterBranch (flow : FlowState) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (next : List ProofControl.SourcePoint) : Except String FlowState := do
  unless !next.isEmpty && next.length == flow.predecessors.length && next.length == flow.joined.edges.length do
    throw "proof join: branch changes its incoming predecessor count"
  let first := next.head!
  unless next.all (fun p => p.id == first.id && p.boundary == first.boundary &&
      p.source.scopes == flow.joined.point.source.scopes) do
    throw "proof join: branch source scopes disagree"
  let mut edges := []
  let mut guards : List TypedPostcondition.PlanBinder := []
  for ((previous,following),edge) in (flow.predecessors.zip next).zip flow.joined.edges do
    let old := previous.kernel.telescope
    unless following.kernel.telescope.take old.length == old &&
        following.kernel.telescope.length == old.length + 1 && edge.domains == old.map (·.domain) do
      throw "proof join: branch must extend its exact predecessor by one guard"
    let guard := following.kernel.telescope.getLast!
    guards := guards ++ [guard]
    edges := edges ++ [({
      domains := following.kernel.telescope.map (·.domain)
      arguments := edge.arguments.map (shift 1)} : Edge)]
  let origin := guards.head!.origin
  unless guards.all (·.origin == origin) do throw "proof join: branch guards have different origins"
  let .branchGuard _ tag := origin | throw "proof join: branch premise is not a model-derived guard"
  let tests ← guards.mapM fun guard => shift 1 <$> guardCondition tag guard.domain
  let domain := boolEq (← abstractImages edges tests) (boolean tag)
  let joined := {flow.joined with edges,point := {flow.joined.point with id := first.id,boundary := first.boundary}}
  let joined ← joined.extend env definitions {origin,domain} (next.map fun _ => .bound 0)
  let state := joined.point.kernel
  let view := joined.point.source
  let joined := {joined with point := {joined.point with
    kernel := {state with readable := state.readable.filter fun name => next.all (·.kernel.readable.contains name)}
    source := {view with facts := view.facts ++ [{
      origin := .runtime origin,owner := view.scopes.getLast?.getD 0
      type := shift 1 domain,proof := .bound 0}]}}}
  return {joined,predecessors := next}

/-- Merge continuing arm SOURCE contexts, then compose both checked transports
to their real runtime predecessors. Earlier virtual source binders are in the
shared prefix and therefore survive a second or nested branch.

The explicit order is the actual control plan's predecessor order. Every arm
edge must occur exactly once; omitted, duplicated or unrelated paths fail. A
sole continuing arm keeps its control facts, as required for early returns. -/
def composeContinuations (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (source : JoinedPoint) (arms : List FlowState) (order : List ProofControl.SourcePoint) : Except String FlowState := do
  unless !arms.isEmpty do throw "proof join: there is no continuing source arm"
  unless source.edges.length == arms.length do throw "proof join: source cutpoint omitted an arm"
  let mut flattened : List (ProofControl.SourcePoint × Edge) := []
  for (arm,transport) in arms.zip source.edges do
    unless transport.domains == arm.joined.point.kernel.telescope.map (·.domain) &&
        arm.joined.edges.length == arm.predecessors.length do
      throw "proof join: arm substitution does not target its source context"
    for (predecessor,edge) in arm.predecessors.zip arm.joined.edges do
      unless edge.domains == predecessor.kernel.telescope.map (·.domain) do
        throw "proof join: arm edge changed the actual predecessor telescope"
      let arguments ← transport.arguments.mapM (substitute edge.arguments)
      let domains := source.point.kernel.telescope.map (·.domain)
      unless arguments.length == domains.length do throw "proof join: composed edge has the wrong arity"
      for (domain,index) in domains.zipIdx do
        checkAt env definitions edge.domains arguments[index]! (← substitute (arguments.take index) domain)
      flattened := flattened ++ [(predecessor,{edge with arguments})]
  unless order.length == flattened.length do throw "proof join: continuing predecessor coverage differs"
  let mut edges := []
  for predecessor in order do
    let matching := flattened.filter fun (p,_) => p == predecessor
    let [(_,edge)] := matching | throw "proof join: continuing predecessor is missing or duplicated"
    edges := edges ++ [edge]
    flattened := flattened.filter fun (p,_) => p != predecessor
  unless flattened.isEmpty do throw "proof join: an arm predecessor was omitted"
  return {joined := {source with edges},predecessors := order}

def joinContinuations (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (arms : List FlowState) (order : List ProofControl.SourcePoint) : Except String FlowState := do
  composeContinuations env definitions (← mergeNamed env definitions (arms.map (·.joined.point))) arms order

structure JoinedPlan where
  conditionType : Term
  kernel : TypedPostcondition.Plan
  points : List JoinedPoint

/-- An initial real join traversal for unchanged captures. Other joins remain
explicitly unsupported until the conditional-value source telescope is derived.
There is one source point per site, never one proof search per incoming path. -/
def deriveCommon (env : Lean.Environment) (functions : List FnDecl) (f : FnDecl)
    (post : Proverb.TypedPostcondition) (events : List ProofControl.Event)
    (parameters : List TypeParameter := []) (genericFns : List GenericFnDecl := [])
    (program : Program := {}) (bounds : List TraitApplication := []) : Except String JoinedPlan := do
  let raw ← ProofControl.derive env functions f post events parameters genericFns program bounds true
  let mut ids : List Nat := []
  let mut output := []
  for point in raw.points do
    if ids.contains point.id then continue
    ids := ids ++ [point.id]
    let incoming := raw.points.filter (·.id == point.id)
    output := output ++ [← mergeCommon env program.logicalDefinitions incoming]
  return {conditionType := raw.conditionType,kernel := raw.kernel,points := output}

/-- A first persistent source-control traversal: its first proof action may be
at a binary join, and subsequent actions share a straight-line continuation.
Lexical events are processed in source order; proof events are checked once in
the shared context. A subsequent fork, loop, or kept assignment fails closed.
The ordinary kernel obligation is unchanged and retained for final checking. -/
def derivePersistent (env : Lean.Environment) (functions : List FnDecl) (f : FnDecl)
    (post : Proverb.TypedPostcondition) (events : List ProofControl.Event)
    (parameters : List TypeParameter := []) (genericFns : List GenericFnDecl := [])
    (program : Program := {}) (bounds : List TraitApplication := []) : Except String JoinedPlan := do
  let firstUnused := (events.filterMap fun event => match event.kind with
    | .proofSite id => some id | _ => none).foldl max 0 + 1
  let mut nextId := firstUnused
  let mut started := false
  let mut rawEvents := []
  let mut actions : List (Nat × ProofControl.EventKind) := []
  for event in events do
    match event.kind with
    | .proofSite id =>
      started := true
      rawEvents := rawEvents ++ [event]
      actions := actions ++ [(id,event.kind)]
    | .enter .. | .leave .. =>
      if started then
        rawEvents := rawEvents ++ [{event with kind := .proofSite nextId}]
        actions := actions ++ [(nextId,event.kind)]
        nextId := nextId + 1
      rawEvents := rawEvents ++ [event]
    | _ =>
      started := true
      rawEvents := rawEvents ++ [{event with kind := .proofSite nextId}]
      actions := actions ++ [(nextId,event.kind)]
      nextId := nextId + 1
  let raw ← ProofControl.derive env functions f post rawEvents parameters genericFns program bounds true
  let mut flow : Option FlowState := none
  let mut output := []
  for (id,action) in actions do
    let incoming := raw.points.filter (·.id == id)
    let next : FlowState ← match flow with
      | none => do
        let joined ← mergeConditional env program.logicalDefinitions incoming
        pure {joined,predecessors := incoming}
      | some previous => previous.advanceStraight env program.logicalDefinitions incoming
    match action with
    | .proofSite _ =>
      output := output ++ [next.joined]
      flow := some next
    | _ => flow := some (← next.applyEvent env program.logicalDefinitions action)
  return {conditionType := raw.conditionType,kernel := raw.kernel,points := output}

end Proverb.ProofJoin
