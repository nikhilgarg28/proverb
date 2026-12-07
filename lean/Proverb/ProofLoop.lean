import Proverb.TypedPostcondition

/-! Independent loop-certificate derivation for represented whole-place
scalar/generic code. The invariant is an ordinary proof witness, encoded using Pi
and application; source metadata never asserts it. Entry, every backedge,
every break and every return are obligations derived from the actual body.

Ordinary program admission selects this derivation for actual loops while
retaining runtime ownership/type and all callee checks. Explicit kept
proofs have a separate source-control layer; permission and other logical-value
loop parameters, and carried places unavailable on entry, remain unsupported. -/
namespace Proverb.ProofLoop
abbrev Term := ProofKernel.Term

private def c (name : String) : Term := .constant name []
private def apply (f : Term) (xs : List Term) : Term := xs.foldl ProofKernel.Term.app f
private def equalBool (x y : Term) : Term := apply (.constant "Eq" [1]) [c "Bool",x,y]
private def conjunction (p q : Term) : Term := apply (c "And") [p,q]

def shift (n : Nat) (term : Term) (cutoff : Nat := 0) : Term :=
  let rec go (depth : Nat) : Term → Term
    | .bound i => .bound (if i < depth then i else i+n)
    | .app f x => .app (go depth f) (go depth x)
    | .lam d b => .lam (go depth d) (go (depth+1) b)
    | .pi d b => .pi (go depth d) (go (depth+1) b)
    | .letE d v b => .letE (go depth d) (go depth v) (go (depth+1) b)
    | t => t
  go cutoff term

def model (models : LogicalWitness.Models) (ty : Ty) (program : Program := {}) : Except String Term :=
  RuntimeModel.type program models ty

def shiftModels (n : Nat) (models : LogicalWitness.Models) : LogicalWitness.Models :=
  models.map fun (name,term) => (name,shift n term)
def shiftEvidence (n : Nat) (evidence : LogicalWitness.Evidence) : LogicalWitness.Evidence :=
  evidence.map fun (application,term) => (application,shift n term)

structure State where
  tokenReturns : Bool := false
  sharedPayloads : List String := []
  types : List (String × Ty)
  locals : List (String × Option Term)
  resultType : Ty
  finalNames : List String := []
  models : LogicalWitness.Models := []
  evidence : LogicalWitness.Evidence := []
  /-- Frozen function input captures, distinct from mutable current places. -/
  entryInputs : List (String × Term) := []
  resourceSnapshots : TypedPostcondition.Snapshots := []
  deriving BEq, Inhabited

def State.shift (state : State) (n : Nat) : State :=
  {state with
    locals := state.locals.map fun (name,value) => (name,value.map (ProofLoop.shift n))
    models := shiftModels n state.models,evidence := shiftEvidence n state.evidence
    entryInputs := state.entryInputs.map fun (name,value) => (name,ProofLoop.shift n value)
    resourceSnapshots := shiftModels n state.resourceSnapshots}

def State.read (state : State) (operand : Operand) (program : Program := {}) : Except String Term :=
  TypedPostcondition.runtimeValue program state.models state.types state.locals operand

def State.operandType (state : State) (operand : Operand) (program : Program := {}) : Except String Ty :=
  match operand with
  | .copy (.loc name) | .move (.loc name) => match state.types.lookup name with
    | some ty => pure ty | _ => throw "proof loop: unknown operand place"
  | .copy (.field parent field) | .move (.field parent field) => do
    let some ty := state.types.lookup parent | throw "proof loop: unknown field parent"
    let (shape,_) ← RuntimeModel.structModel program state.models ty
    let some fieldTy := shape.fields.lookup field | throw "proof loop: unknown field"
    pure fieldTy
  | .bool _ => pure .bool
  | .nat _ => pure (.int 32)
  | .integer bits signed _ => pure (if signed then .sint bits else .int bits)
  | .targetInteger bits signed _ => pure (.targetInt bits signed)
  | .unit => pure .unit
  | _ => throw "proof loop: this operand type is not represented"

structure TokenTransition where
  state : State
  requirement : Option Term := none
  binder : Option (Option String × Term) := none

def State.tokenTransition (state : State) (context : Generics.Scope)
    (action : TokenStep) : Except String TokenTransition := do
  if let .captureSnapshot name ty capture := action then
    let operand := Operand.copy (.loc name)
    unless (← state.operandType operand) == ty do
      throw "resource proof snapshot type differs from its place"
    let (range,snapshot) ← TypedPostcondition.observedSnapshot ty (← state.read operand)
    let next := if range.isSome then state.shift 1 else state
    let resourceSnapshots ← TypedPostcondition.recordSnapshot next.resourceSnapshots capture snapshot
    return {state := {next with resourceSnapshots},binder := range.map (none, ·)}
  let predicate := TypedPostcondition.resourcePremise context state.models state.evidence state.resourceSnapshots
  if let .exportValue name _ family := action then
    let domain ← predicate family
    let next := state.shift 1
    let captures ← TypedPostcondition.recordSnapshot next.resourceSnapshots name (.bound 0)
    return {state := {next with resourceSnapshots := captures}, binder := some (some name,domain)}
  let requirement ← action.requiredProof.mapM (predicate ∘ Prod.snd)
  if let some (name,proof) := action.exportedProof then
    return {state := state.shift 1, requirement, binder := some (some name, ← predicate proof)}
  return {state,requirement}

def State.assign (state : State) (name : String) (value : Option Term) : State :=
  {state with locals := state.locals.map fun (other,old) => (other,if other == name then value else old)}

def State.consume (state : State) (operand : Operand) (program : Program := {}) : Except String State := do
  discard <| state.read operand program
  return match operand with
    | .move (.loc name) | .move (.field name _) => state.assign name none
    | _ => state

def State.construct (state : State) (program : Program) (name : String) (ty : Ty)
    (fields : List (String × Operand)) : Except String State := do
  unless state.types.lookup name == some ty do throw "proof loop: constructor destination type mismatch"
  let value ← TypedPostcondition.runtimeConstruct program state.models state.types state.locals ty fields
  let next ← fields.foldlM (fun state (_,operand) => state.consume operand program) state
  pure (next.assign name (some value))

def State.variant (state : State) (program : Program) (name : String) (ty : Ty)
    (tag : String) (arguments : List Operand) : Except String State := do
  unless state.types.lookup name == some ty do throw "proof loop: enum destination type mismatch"
  let value ← TypedPostcondition.runtimeVariant program state.models state.types state.locals ty tag arguments
  let next ← arguments.foldlM (fun state operand => state.consume operand program) state
  pure (next.assign name (some value))

structure Frame where
  label : String
  types : List (String × Ty)
  carried : List (String × Ty)
  invariant : Term
  continuation : List Stmt
  deriving Inhabited

private inductive EffectExit where
  | normal | returned | break_ (label : String) | continue_ (label : String)
  deriving BEq

private abbrev Effects := List (EffectExit × List String)

private def mergeEffects (left right : Effects) : Effects :=
  right.foldl (fun paths (exit,names) =>
    if paths.any (fun (e,_) => e == exit) then
      paths.map fun (e,old) => (e,if e == exit then (old ++ names).eraseDups else old)
    else paths ++ [(exit,names)]) left

private def consumed : Operand → Except String (List String)
  | .move (.loc name) | .move (.field name _) => pure [name]
  | .move _ => throw "proof loop: projected move effects are not represented"
  | _ => pure []

private def argumentEffects : Arg → Except String (List String)
  | .val operand => consumed operand
  | .shr _ => pure []
  | .mut (.loc x) => pure [x]
  | .mut _ => throw "proof loop: projected mutable call effects are not represented"

private def valueEffects : RVal → Except String (List String)
  | .use operand => consumed operand
  | .struct _ fields | .construct _ fields => return (← fields.mapM (fun (_,o) => consumed o)).flatten
  | .enum _ _ arguments | .variant _ _ arguments => return (← arguments.mapM consumed).flatten
  | .prim _ a b => return (← consumed a) ++ (← consumed b)
  | .call _ args _ _ | .instance _ args _ _ => return (← args.mapM argumentEffects).flatten
  | _ => throw "proof loop: runtime value effects are not represented"

mutual
private def effects : Stmt → Except String Effects
  | .tokenStep (.runtimeReturn ..) => pure [(.returned,[])]
  | .tokenStep action =>
    match (Stmt.tokenStep action).runtimeTokenAssignment? with
    | some (.assign (.loc name) value) => do return [(.normal,name :: (← valueEffects value))]
    | some _ => throw "proof loop: projected call destinations are not represented"
    | none => pure [(.normal,[])]
  | .skip | .var _ _ => pure [(.normal,[])]
  | .assign (.loc name) value => return [(.normal,name :: (← valueEffects value))]
  | .drop (.loc name) | .end_ name | .release name => pure [(.normal,[name])]
  | .eliminateFalse | .ret _ _ => pure [(.returned,[])]
  | .brk label => pure [(.break_ label,[])]
  | .cont label => pure [(.continue_ label,[])]
  | .seq first second => do
    let first ← effects first
    unless first.any (fun (exit,_) => exit == .normal) do return first
    let second ← effects second
    let mut paths := first.filter (fun (exit,_) => exit != .normal)
    for (exit,names) in first do
      if exit == .normal then
        paths := mergeEffects paths (second.map fun (e,more) => (e,(names ++ more).eraseDups))
    return paths
  | .casePlace .moveBound p arms => armEffects arms (some p)
  | .casePlace _ _ arms => armEffects arms none
  | .caseE operand arms => do
    let branches ← armEffects arms none
    let used ← consumed operand
    return branches.map fun (exit,names) => (exit,(used ++ names).eraseDups)
  | .loop label body => do
    let inner ← effects body
    let repeated := (inner.filterMap fun (exit,names) =>
      if exit == .continue_ label then some names else none).flatten
    let mut paths := []
    for (exit,names) in inner do
      match exit with
      | .normal => pure ()
      | .continue_ target =>
        if target != label then paths := mergeEffects paths [(exit,(repeated ++ names).eraseDups)]
      | .break_ target =>
        paths := mergeEffects paths [(if target == label then .normal else exit,(repeated ++ names).eraseDups)]
      | .returned => paths := mergeEffects paths [(exit,(repeated ++ names).eraseDups)]
    return paths
  | _ => throw "proof loop: statement effects are not represented"
private def armEffects : Arms → Option Place → Except String Effects
  | .nil, _ => pure []
  | .cons _ names body rest, place => do
    let mut paths ← effects body
    if let some p := place then
      unless names.isEmpty do
        let used ← consumed (.move p)
        paths := paths.map fun (exit,writes) => (exit,(used ++ writes).eraseDups)
    return mergeEffects paths (← armEffects rest place)
end

/-- Carry exactly the entry places whose contents or availability can change
in the represented body. Nested targets and terminal edges prevent unreachable
suffixes from creating fictitious writes. A terminal return consumes no place
in a later loop state. Untouched unavailable places remain unavailable; this
analysis never invents a model value or a default inhabitant. -/
def carriedPlaces (state : State) (body : Stmt) : Except String (List (String × Ty)) := do
  let changed := ((← effects body).filterMap fun (exit,names) => if exit == .returned then none else some names).flatten
  pure (state.types.filter fun (name,_) => changed.contains name)

def State.freshen (state : State) (carried : List (String × Ty)) (contents : List Term) : State :=
  let replacements := carried.map Prod.fst |>.zip contents
  {state with locals := state.locals.map fun (name,old) =>
    (name,match replacements.lookup name with | some value => some value | none => old)}

private def shiftFrames (n : Nat) (frames : List Frame) : List Frame :=
  frames.map fun frame => {frame with invariant := shift n frame.invariant}

private def target : List Frame → String → Except String (Frame × List Frame)
  | [],_ => throw "proof loop: jump has no enclosing loop"
  | frame::outer,label => if frame.label == label then pure (frame,outer) else target outer label

private def values (state : State) (types : List (String × Ty)) : Except String (List Term) :=
  types.mapM fun (name,ty) => do
    unless (state.locals.lookup name).any (·.isSome) do
      throw "proof loop: unavailable carried places are not represented"
    unless state.types.lookup name == some ty do throw "proof loop: a carried place changed its declared type"
    state.read (.copy (.loc name))

/-- Church existential over invariant functions. `property` is in the context
extended by that function; the fresh result proposition is inserted below it.
All uses of the witness still require its full independently derived property. -/
def existsInvariant (type property : Term) : Term :=
  .pi (.sort 0) (.pi (.pi (shift 1 type) (.pi (shift 1 property 1) (.bound 2))) (.bound 1))

private def removeBinder (index : Nat) (term : Term) : Except String Term :=
  let rec go (depth : Nat) : Term → Except String Term
    | .bound i =>
      if i == depth + index then throw "proof loop: existential result proposition escapes its scope"
      else pure (.bound (if i > depth + index then i-1 else i))
    | .app f a => return .app (← go depth f) (← go depth a)
    | .lam d b => return .lam (← go depth d) (← go (depth+1) b)
    | .pi d b => return .pi (← go depth d) (← go (depth+1) b)
    | .letE d v b => return .letE (← go depth d) (← go depth v) (← go (depth+1) b)
    | t => pure t
  go 0 term

private def instantiate (replacement term : Term) : Term :=
  let rec go (depth : Nat) : Term → Term
    | .bound i => if i == depth then shift depth replacement else .bound (if i > depth then i-1 else i)
    | .app f a => .app (go depth f) (go depth a)
    | .lam d b => .lam (go depth d) (go (depth+1) b)
    | .pi d b => .pi (go depth d) (go (depth+1) b)
    | .letE d v b => .letE (go depth d) (go depth v) (go (depth+1) b)
    | t => t
  go 0 term

/-- Beta-reduce only explicit template lambdas; source definitions remain
opaque. Callers check the projected witness against this result. -/
def applyFamily (family : Term) (values : List Term) : Term :=
  values.foldl (fun f value => match f with
    | .lam _ body => instantiate value body
    | _ => .app f value) family

private def checkAt (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (domains : List Term) (term type : Term) : Except String Unit :=
  ProofKernel.check env {
    definitions,term := domains.foldr ProofKernel.Term.lam term
    type := domains.foldr ProofKernel.Term.pi type}

structure InvariantGoals where
  type : Term
  entry : Term
  body : Term
  deriving Inhabited

structure KeptTemplate where
  id : Nat
  /-- A proposition-valued function of every carried whole-place model, in
  the exact order of the actual derived loop head telescope. -/
  family : Term
  deriving Inhabited

structure KeptInvariant where
  type : Term
  predicate : Term
  templates : List KeptTemplate
  arity : Nat
  deriving Inhabited

def KeptInvariant.shift (kept : KeptInvariant) (amount : Nat) : KeptInvariant :=
  {kept with
    type := ProofLoop.shift amount kept.type
    predicate := ProofLoop.shift amount kept.predicate
    templates := kept.templates.map fun t => {t with family := ProofLoop.shift amount t.family}}

private def stateDomains : Term → Except String (List Term)
  | .pi domain body => return domain :: (← stateDomains body)
  | .sort 0 => pure []
  | _ => throw "proof loop: a kept proof template must end in Prop"

def KeptInvariant.headDomains (kept : KeptInvariant) : Except String (List Term) :=
  stateDomains kept.type

private def conjunctions : List Term → Term
  | [] => c "True"
  | first::rest => conjunction first (conjunctions rest)

/-- Encode the owner's explicit kept PROOF templates as one checked invariant.
This does not infer templates, export a source fact, or model linear logical
values. Names, visibility and source assignment sites belong to the source
control plan; these ordinary logical values still require entry/backedge proofs. -/
def keptInvariant (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (domains : List Term) (type : Term) (templates : List KeptTemplate) : Except String KeptInvariant := do
  unless (templates.map (·.id)).eraseDups.length == templates.length do
    throw "proof loop: duplicate kept proof binding"
  let headDomains ← stateDomains type
  for template in templates do checkAt env definitions domains template.family type
  let arity := headDomains.length
  let headValues := (List.range arity).map fun index => ProofKernel.Term.bound (arity - 1 - index)
  let propositions := templates.map fun template => apply (shift arity template.family) headValues
  let predicate := headDomains.foldr ProofKernel.Term.lam (conjunctions propositions)
  checkAt env definitions domains predicate type
  return {type,predicate,templates,arity}

/-- Every kept proof on entry or a backedge is checked at the actual current
contents. Reusing a proof about an older version fails this ordinary type check. -/
def KeptInvariant.establish (kept : KeptInvariant) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (domains : List Term)
    (values proofs : List Term) : Except String Term := do
  unless values.length == kept.arity && proofs.length == kept.templates.length do
    throw "proof loop: kept proof arguments have the wrong arity"
  let propositions := kept.templates.map fun template => apply template.family values
  for (proposition,proof) in propositions.zip proofs do checkAt env definitions domains proof proposition
  let rec assemble : List Term → List Term → Except String Term
    | [],[] => pure (c "True.intro")
    | proposition::rest,proof::tail => do
      return apply (c "And.intro") [proposition,conjunctions rest,proof,← assemble rest tail]
    | _,_ => throw "proof loop: kept conjunction has inconsistent arity"
  let proof ← assemble propositions proofs
  checkAt env definitions domains proof (apply kept.predicate values)
  return proof

/-- Recover typed ordinary proof values from the genuine invariant premise at
a loop head. No source name becomes visible merely by requesting a projection. -/
def KeptInvariant.project (kept : KeptInvariant) (env : Lean.Environment)
    (definitions : List ProofKernel.Definition) (domains : List Term)
    (values : List Term) (proof : Term) : Except String (List (Nat × Term × Term)) := do
  unless values.length == kept.arity do throw "proof loop: head model arguments have the wrong arity"
  checkAt env definitions domains proof (apply kept.predicate values)
  let propositions := kept.templates.map fun template => apply template.family values
  let mut remaining := propositions
  let mut restProof := proof
  let mut result := []
  for template in kept.templates do
    let first :: rest := remaining | throw "proof loop: missing kept head proposition"
    let tail := conjunctions rest
    let selected := apply (c "And.left") [first,tail,restProof]
    checkAt env definitions domains selected first
    result := result ++ [(template.id,first,selected)]
    restProof := apply (c "And.right") [first,tail,restProof]
    remaining := rest
  return result

/-- Specialize a loop's ACTUAL derived goal with an ordinary checked invariant
predicate. This exposes entry and head/body obligations, never an assumed proof
of either. The result proposition of the Church encoding cannot escape into
the invariant or its premises. -/
def specializeInvariant (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (domains : List Term) (goal predicate : Term) : Except String InvariantGoals := do
  let .pi (.sort 0) (.pi (.pi invariantType (.pi property (.bound 2))) (.bound 1)) := goal
    | throw "proof loop: this goal is not a derived invariant cutpoint"
  let type ← removeBinder 0 invariantType
  let property ← removeBinder 1 property
  checkAt env definitions domains goal (.sort 0)
  checkAt env definitions domains predicate type
  let .app (.app (.constant "And" []) entry) body := instantiate predicate property
    | throw "proof loop: invariant premises are not entry and body obligations"
  checkAt env definitions domains entry (.sort 0)
  checkAt env definitions domains body (.sort 0)
  return {type,entry,body}

/-- Reconstruct an ordinary proof of the original loop goal only after both
specialized premises check. Source kept templates may construct the predicate;
no extra invariant declaration or source-only assertion enters the kernel. -/
def dischargeInvariant (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (domains : List Term) (goal predicate entryProof bodyProof : Term) : Except String Term := do
  let obligations ← specializeInvariant env definitions domains goal predicate
  checkAt env definitions domains entryProof obligations.entry
  checkAt env definitions domains bodyProof obligations.body
  let .pi proposition (.pi handler _) := goal | throw "proof loop: missing invariant handler"
  let package := apply (c "And.intro") [shift 2 obligations.entry,shift 2 obligations.body,
    shift 2 entryProof,shift 2 bodyProof]
  let proof := .lam proposition (.lam handler (apply (.bound 0) [shift 2 predicate,package]))
  checkAt env definitions domains proof goal
  return proof

/-- A call captures its inputs before writing fresh mutable finals, then writes
    its result. The caller must prove its requirement in the pre-call state. -/
structure CallTransition where
  state : State
  outputs : List TypedPostcondition.CallOutput
  guarantee : Option Term
  requirement : Option Term

def callTransition (p : Program) (context : Generics.Scope) (state : State) (dst : String)
    (call : RVal) : Except String CallTransition := do
  let (callee,args) ← TypedPostcondition.runtimeCallee p call
  unless TypedPostcondition.representedSignature callee && state.types.lookup dst == some callee.ret do
    throw "proof loop: this call signature or destination is not represented"
  let outputs ← TypedPostcondition.callOutputs p state.models callee args dst
  let mut next := state
  let mut arguments := []
  for (arg,param) in args.zip callee.params do
    let operand ← TypedPostcondition.entryOperand arg
    unless (← next.operandType operand p) == param.ty do throw "proof loop: call argument type mismatch"
    arguments := arguments ++ [← next.read operand p]
    next ← next.consume operand p
  for output in outputs do
    next := (next.shift 1).assign output.place (some (.bound 0))
  let some post := callee.typedPostcondition | return ⟨next,outputs,none,none⟩
  let guarantee ← TypedPostcondition.callGuarantee p context state.models state.evidence post arguments outputs.length
  let requirement ← TypedPostcondition.requirementAt p context state.models state.evidence post arguments
  return ⟨next.shift 1,outputs,some guarantee,requirement⟩

private partial def body (program : Program) (context : Generics.Scope) (state : State) (inputs : List Term) (post : Term)
    (frames : List Frame) : List Stmt → Except String Term
  | [] => throw "proof loop: a path does not return or jump"
  | .seq a b :: rest => body program context state inputs post frames (a::b::rest)
  | .tokenStep action :: rest => do
    let stmt := Stmt.tokenStep action
    let runtime := TypedPostcondition.runtimeEffect state.tokenReturns stmt
    if !(runtime matches .tokenStep _) then
      return ← body program context state inputs post frames (runtime :: rest)
    let transition ← state.tokenTransition context action
    let count := if transition.binder.isSome then 1 else 0
    let continuation ← body program context transition.state (inputs.map (shift count)) (shift count post)
      (shiftFrames count frames) rest
    let goal := transition.binder.elim continuation (fun (_,domain) => .pi domain continuation)
    return transition.requirement.elim goal (fun required => conjunction required goal)
  | .skip :: rest => body program context state inputs post frames rest
  | .var name ty :: rest => do
    discard <| model state.models ty program
    if state.types.lookup name |>.isSome then throw "proof loop: duplicate local"
    body program context {state with types := state.types ++ [(name,ty)],locals := state.locals ++ [(name,none)]} inputs post frames rest
  | .assign (.loc name) (.use operand) :: rest => do
    let some ty := state.types.lookup name | throw "proof loop: assignment has no declared place"
    unless ty == (← state.operandType operand program) do throw "proof loop: assignment changes the place type"
    let value ← state.read operand program
    let state ← state.consume operand program
    body program context (state.assign name (some value)) inputs post frames rest
  | .assign (.loc name) (.struct ty fields) :: rest => do
    let next ← state.construct program name (.named ty) fields
    body program context next inputs post frames rest
  | .assign (.loc name) (.construct ty fields) :: rest => do
    let next ← state.construct program name ty fields
    body program context next inputs post frames rest
  | .assign (.loc name) (.enum ty tag arguments) :: rest => do
    let next ← state.variant program name (.named ty) tag arguments
    body program context next inputs post frames rest
  | .assign (.loc name) (.variant ty tag arguments) :: rest => do
    let next ← state.variant program name ty tag arguments
    body program context next inputs post frames rest
  | .assign (.loc name) (.prim op a b) :: rest => do
    unless state.types.lookup name == some .bool do throw "proof loop: comparison destination is not Bool"
    let ty ← state.operandType a program
    unless ty == (← state.operandType b program) do throw "proof loop: comparison operand types differ"
    let left ← state.read a program
    let consumed ← state.consume a program
    let right ← consumed.read b program
    let consumed ← consumed.consume b program
    let fact ← TypedPostcondition.primitiveComparisonFacts op ty (shift 1 left) (shift 1 right) (.bound 0)
    let next := ((consumed.shift 1).assign name (some (.bound 0))).shift 1
    let goal ← body program context next (inputs.map (shift 2)) (shift 2 post) (shiftFrames 2 frames) rest
    return .pi (c "Bool") (.pi fact goal)
  | .assign (.loc name) call :: rest => do
    let step ← callTransition program context state name call
    let domains := step.outputs.map (·.domain) ++ step.guarantee.toList
    let n := domains.length
    let tail ← body program context step.state (inputs.map (shift n)) (shift n post) (shiftFrames n frames) rest
    let goal := domains.foldr ProofKernel.Term.pi tail
    return step.requirement.elim goal (fun r => conjunction r goal)
  | .drop (.loc name) :: rest => do
    unless state.types.lookup name |>.isSome do throw "proof loop: unknown disposed place"
    body program context (state.assign name none) inputs post frames rest
  | .release name :: rest => do
    unless state.sharedPayloads.contains name do throw "typed release requires a selected shared payload"
    body program context state inputs post frames (.end_ name :: rest)
  | .end_ name :: rest =>
    body program context {state with
      sharedPayloads := state.sharedPayloads.erase name
      types := state.types.filter (·.1 != name),locals := state.locals.filter (·.1 != name)} inputs post frames rest
  | .eliminateFalse :: _ => pure (.constant "False" [])
  | .ret operand names :: _ => do
    unless names.isEmpty || state.tokenReturns do
      throw "proof loop: permission return is not represented"
    unless (← state.operandType operand program) == state.resultType do
      throw "proof loop: return has the wrong runtime type"
    TypedPostcondition.returnGoal program state.models state.types state.locals state.finalNames inputs post operand
  | subject@(.caseE ..) :: rest | subject@(.casePlace ..) :: rest => do
    let some (operand,arms,access) := EnumBranch.observation subject | throw "typed loop: missing case"
    let ty ← state.operandType operand program
    if access.isSome || ty != .bool then
      let branches ← EnumBranch.derive program state.models ty (← state.read operand program) arms access
      let goals ← branches.mapM fun branch => do
        let consumed ← state.consume (EnumBranch.branchOperand subject operand branch.names) program
        unless branch.names.all (fun name => (state.types.lookup name).isNone) do
          throw "proof loop: payload binding shadows an existing place"
        let count := branch.domains.length+1
        let next := consumed.shift count
        let next := {next with
          sharedPayloads := if access == some .shareBound then branch.names ++ next.sharedPayloads else next.sharedPayloads
          types := next.types ++ branch.names.zip branch.types
          locals := next.locals ++ branch.names.zip (branch.values.map some)}
        let goal ← body program context next (inputs.map (shift count)) (shift count post)
          (shiftFrames count frames) (branch.body::rest)
        pure (branch.domains.foldr ProofKernel.Term.pi (.pi branch.equation goal))
      return goals.foldr (fun goal rest => if let some rest := rest then some (conjunction goal rest) else some goal) none
        |>.getD (c "True")
    let (yes,no) ← match arms with
      | .cons "true" [] yes (.cons "false" [] no .nil)
      | .cons "false" [] no (.cons "true" [] yes .nil) => pure (yes,no)
      | _ => throw "proof loop: Boolean branch is incomplete"
    let value ← state.read operand program
    let state ← state.consume operand program
    let arm (tag : Bool) (code : Stmt) := do
      let guard := equalBool value (c (if tag then "Bool.true" else "Bool.false"))
      let next ← body program context (state.shift 1) (inputs.map (shift 1)) (shift 1 post) (shiftFrames 1 frames) (code::rest)
      pure (ProofKernel.Term.pi guard next)
    return conjunction (← arm true yes) (← arm false no)
  | .cont label :: _ => do
    let (frame,_) ← target frames label
    return apply frame.invariant (← values state frame.carried)
  | .brk label :: _ => do
    let (frame,outer) ← target frames label
    discard <| values state frame.carried
    let state := {state with types := frame.types,locals := state.locals.filter (fun (name,_) => (frame.types.map Prod.fst).contains name)}
    body program context state inputs post outer frame.continuation
  | .loop label code :: rest => do
    if frames.any (·.label == label) then throw "proof loop: duplicate enclosing loop label"
    let carried ← carriedPlaces state code
    let entry ← values state carried
    let domains ← carried.zipIdx.mapM fun ((_,ty),index) => model (shiftModels index state.models) ty program
    let invariantType := domains.foldr ProofKernel.Term.pi (.sort 0)
    let count := domains.length
    let headValues := (List.range count).map fun index => ProofKernel.Term.bound (count - 1 - index)
    let head := (state.shift (count+1)).freshen carried headValues
    let invariant : Term := .bound count
    let premise := apply invariant headValues
    let frame : Frame := {label,types := state.types,carried,invariant,continuation := rest}
    let headGoal ← body program context (head.shift 1) (inputs.map (shift (count+2))) (shift (count+2) post)
      (shiftFrames 1 (frame :: shiftFrames (count+1) frames)) [code]
    let stepDomains := domains.zipIdx.map fun (domain,index) => shift 1 domain index
    let step := stepDomains.foldr ProofKernel.Term.pi (.pi premise headGoal)
    let entryGoal := apply (.bound 0) (entry.map (shift 1))
    return existsInvariant invariantType (conjunction entryGoal step)
  | _ => throw "proof loop: this runtime statement is not represented"

/-- Initial function-level model entry. The represented slice has scalar value
parameters and a plain typed postcondition. No source event or assumed lemma is
used in deriving the goal. -/
def obligation (f : FnDecl) (post : Proverb.TypedPostcondition) (functions : List FnDecl := [])
    (parameters : List TypeParameter := []) (genericFns : List GenericFnDecl := [])
    (program : Program := {}) (bounds : List TraitApplication := []) : Except String (Term × Term) := do
  let program := {program with fns := functions,genericFns}
  let (scope,domains,result) ← TypedPostcondition.representedContractScope program f parameters bounds
  let some code := f.body | throw "proof loop: missing runtime body"
  let inputs := (List.range domains.length).map fun index => ProofKernel.Term.bound (domains.length - 1 - index)
  let state : State := {
    tokenReturns := f.tokenContract.isSome
    types := f.params.map fun p => (p.name,p.ty)
    locals := (f.params.map (·.name)).zip (inputs.map some)
    entryInputs := (f.params.map (·.name)).zip inputs
    resultType := f.ret,finalNames := (f.params.filter (·.mode == .mut)).map (·.name)
    models := shiftModels domains.length scope.models
    evidence := shiftEvidence domains.length scope.evidence}
  let condition ← TypedPostcondition.predicateInScope program {parameters,bounds} state.models state.evidence post post.condition
  let goal ← body program {parameters,bounds} state inputs condition [] [code]
  let close (term : Term) := scope.domains.foldr ProofKernel.Term.pi (domains.foldr ProofKernel.Term.pi term)
  let required ← TypedPostcondition.requirementAt program {parameters,bounds} state.models state.evidence post inputs
  let goal := required.elim goal (fun r => .pi r (shift 1 goal))
  let goal := (← TypedPostcondition.entryRangePremise program state.models f post).elim goal (fun r => .pi r (shift 1 goal))
  return (close result,close goal)

/-- Check this certificate after ordinary core admission has independently
validated runtime ownership/types and every supplied callee declaration and
body. Like TypedPostcondition.check, this is a certificate component, not whole
program admission: an arbitrary caller-supplied function list is not authority
for assuming a new callee guarantee. Integration must preserve that seam. -/
def check (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (f : FnDecl) (post : Proverb.TypedPostcondition) (functions : List FnDecl := [])
    (parameters : List TypeParameter := []) (genericFns : List GenericFnDecl := [])
    (program : Program := {}) (bounds : List TraitApplication := []) : Except String Unit := do
  let (conditionType,goal) ← obligation f post functions parameters genericFns program bounds
  let program := {program with fns := functions,genericFns}
  TypedPostcondition.checkRequirement env definitions program f parameters bounds post
  let scope ← LogicalWitness.scope program parameters bounds
  let condition ← TypedPostcondition.predicateInScope program {parameters,bounds} scope.models scope.evidence post post.condition
  let proofPost := match post.proofArguments with
    | none => post
    | some arguments => {post with models := arguments.models,evidence := arguments.evidence}
  let proof ← TypedPostcondition.predicateInScope program {parameters,bounds} scope.models scope.evidence proofPost post.proof
  let close (term : Term) := scope.domains.foldr ProofKernel.Term.lam term
  ProofKernel.check env {definitions,term := close condition,type := conditionType}
  ProofKernel.check env {definitions,term := goal,type := .sort 0}
  ProofKernel.check env {definitions,term := close proof,type := goal}

end Proverb.ProofLoop
