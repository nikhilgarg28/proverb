import Proverb.ProofLoop

/-! Read-only source-point/loop/jump metadata over the checked loop VC.
No event grants a premise. The erased goal must equal the independent ordinary
ProofLoop obligation exactly. The source controller must still specialize the
invariant, respect lexical fact visibility and check a shared exit once. -/
namespace Proverb.ProofLoopTrace
open TypedPostcondition ProofLoop
abbrev Term := ProofKernel.Term
abbrev Work := List (StatementPath × Option Stmt)

private def c (name : String) : Term := .constant name []
private def apply (fn : Term) (args : List Term) := args.foldl ProofKernel.Term.app fn
private def andP (a b : Term) := apply (c "And") [a,b]
private def boolEq (a b : Term) := apply (.constant "Eq" [1]) [c "Bool",a,b]

inductive Origin where
  | ordinary (origin : BinderOrigin)
  | invariant (path : StatementPath) (label : String)
  | headValue (path : StatementPath) (name : String) (ty : Ty)
  | headPremise (path : StatementPath) (label : String)
  deriving BEq, Repr, Inhabited

structure Binder where
  origin : Origin
  domain : Term
  deriving BEq, Repr, Inhabited

structure Point where
  boundary : Boundary
  state : ProofLoop.State
  telescope : List Binder
  goal : Term
  deriving Inhabited

structure LoopCutpoint where
  path : StatementPath
  label : String
  state : ProofLoop.State
  telescope : List Binder
  carried : List (String × Ty)
  invariantType : Term
  /-- Entry and body goals live under the additional invariant binder. -/
  entryGoal : Term
  headGoal : Term
  deriving Inhabited

inductive JumpKind where
  | break_ | continue_
  deriving BEq, Repr, Inhabited

structure JumpPoint where
  path : StatementPath
  targetPath : StatementPath
  label : String
  kind : JumpKind
  actualValues : List Term
  state : ProofLoop.State
  telescope : List Binder
  goal : Term
  deriving Inhabited

structure Report where
  goal : Term
  points : List Point := []
  loops : List LoopCutpoint := []
  jumps : List JumpPoint := []
  deriving Inhabited

private def Report.point (report : Report) (requested : Option (List Boundary)) (boundary : Boundary) (state : ProofLoop.State)
    (telescope : List Binder) : Report :=
  if requested.any (fun boundaries => !boundaries.contains boundary) then report
  else {report with points := {boundary,state,telescope,goal := report.goal} :: report.points}

private def Report.introduce (report : Report) (domains : List Term) : Report :=
  {report with goal := domains.foldr ProofKernel.Term.pi report.goal}

private def together (yes no : Report) : Report := {
  goal := andP yes.goal no.goal,points := yes.points ++ no.points
  loops := yes.loops ++ no.loops,jumps := yes.jumps ++ no.jumps}

private structure Frame where
  path : StatementPath
  label : String
  types : List (String × Ty)
  carried : List (String × Ty)
  invariant : Term
  continuation : Work

private def shiftFrames (n : Nat) (frames : List Frame) :=
  frames.map fun frame => {frame with invariant := shift n frame.invariant}

private def target : List Frame → String → Except String (Frame × List Frame)
  | [],_ => throw "proof loop trace: jump has no enclosing loop"
  | frame::rest,label => if frame.label == label then pure (frame,rest) else target rest label

private def values (state : ProofLoop.State) (types : List (String × Ty)) : Except String (List Term) :=
  types.mapM fun (name,ty) => do
    unless (state.locals.lookup name).any (·.isSome) do
      throw "proof loop trace: unavailable carried places are not represented"
    unless state.types.lookup name == some ty do throw "proof loop trace: carried place type changed"
    state.read (.copy (.loc name))

private partial def analyze (requested : Option (List Boundary)) (program : Program) (context : Generics.Scope) (state : ProofLoop.State)
    (telescope : List Binder) (inputs : List Term) (post : Term) (frames : List Frame) : Work → Except String Report
  | [] => throw "proof loop trace: a path does not return or jump"
  | (path,none)::rest => do
    return (← analyze requested program context state telescope inputs post frames rest).point requested {path,phase := .after} state telescope
  | (path,some (.seq a b))::rest => do
    let result ← analyze requested program context state telescope inputs post frames
      ((path ++ [.seqLeft],some a)::(path ++ [.seqRight],some b)::(path,none)::rest)
    return result.point requested {path,phase := .before} state telescope
  | (path,some code)::rest => do
    unless state.entryInputs.map Prod.snd == inputs do
      throw "proof loop trace: frozen entry captures disagree with the ordinary VC"
    let after (next : ProofLoop.State) (binders : List Binder) (nextInputs : List Term)
        (nextPost : Term) (nextFrames : List Frame) : Except String Report := do
      return (← analyze requested program context next binders nextInputs nextPost nextFrames rest).point requested
        {path,phase := .after} next binders
    let result ← match code with
      | .skip => after state telescope inputs post frames
      | .var name ty => do
        discard <| model state.models ty program
        if state.types.lookup name |>.isSome then throw "proof loop trace: duplicate local"
        after {state with types := state.types ++ [(name,ty)],locals := state.locals ++ [(name,none)]}
          telescope inputs post frames
      | .assign (.loc name) (.use operand) => do
        let some ty := state.types.lookup name | throw "proof loop trace: unknown destination"
        unless ty == (← state.operandType operand program) do throw "proof loop trace: assignment type mismatch"
        let value ← state.read operand program
        let consumed ← state.consume operand program
        after (consumed.assign name (some value)) telescope inputs post frames
      | .assign (.loc name) (.struct ty fields) => do
        let next ← state.construct program name (.named ty) fields
        after next telescope inputs post frames
      | .assign (.loc name) (.construct ty fields) => do
        let next ← state.construct program name ty fields
        after next telescope inputs post frames
      | .assign (.loc name) (.enum ty tag arguments) => do
        let next ← state.variant program name (.named ty) tag arguments
        after next telescope inputs post frames
      | .assign (.loc name) (.variant ty tag arguments) => do
        let next ← state.variant program name ty tag arguments
        after next telescope inputs post frames
      | .assign (.loc name) (.prim op a b) => do
        unless state.types.lookup name == some .bool do throw "proof loop trace: comparison destination is not Bool"
        let ty ← state.operandType a program
        unless ty == (← state.operandType b program) do throw "proof loop trace: comparison operand types differ"
        let left ← state.read a program
        let consumed ← state.consume a program
        let right ← consumed.read b program
        let consumed ← consumed.consume b program
        let fact ← TypedPostcondition.primitiveComparisonFacts op ty (shift 1 left) (shift 1 right) (.bound 0)
        let next := ((consumed.shift 1).assign name (some (.bound 0))).shift 1
        let binders := telescope ++ [{origin := .ordinary (.comparisonResult path name),domain := c "Bool"},
          {origin := .ordinary (.comparisonFacts path),domain := fact}]
        let report ← after next binders (inputs.map (shift 2)) (shift 2 post) (shiftFrames 2 frames)
        pure (report.introduce [c "Bool",fact])
      | .assign (.loc name) call => do
        let step ← ProofLoop.callTransition program context state name call
        let outputBinders := step.outputs.zipIdx.map fun (out,i) => ({
          origin := .ordinary (if i+1 == step.outputs.length then .callResult path out.place out.ty else .callFinal path out.place out.ty)
          domain := out.domain} : Binder)
        let facts : List Binder := step.guarantee.toList.map fun domain =>
          ⟨.ordinary (.callGuarantee path),domain⟩
        let snapshots : List Binder := step.snapshots.map fun (output,domain) =>
          ⟨.ordinary (TypedPostcondition.callSnapshotOrigin path output),domain⟩
        let binders := outputBinders ++ facts ++ snapshots
        let n := binders.length
        let report ← after step.state (telescope ++ binders) (inputs.map (shift n)) (shift n post) (shiftFrames n frames)
        let tail := report.introduce (binders.map (·.domain))
        pure (step.requirement.elim tail fun r => together {goal := r} tail)
      | .drop (.loc name) => do
        unless state.types.lookup name |>.isSome do throw "proof loop trace: unknown disposed place"
        after (state.assign name none) telescope inputs post frames
      | .end_ name | .release name => do
        if let .release _ := code then
          unless state.sharedPayloads.contains name do throw "typed release requires a selected shared payload"
        after {state with
          sharedPayloads := state.sharedPayloads.erase name
          types := state.types.filter (·.1 != name),locals := state.locals.filter (·.1 != name)} telescope inputs post frames
      | .eliminateFalse => pure {goal := .constant "False" []}
      | .ret operand [] => do
        unless (← state.operandType operand program) == state.resultType do throw "proof loop trace: return type mismatch"
        pure {goal := ← TypedPostcondition.returnGoal program state.models state.types state.locals state.finalNames inputs post operand}
      | subject@(.caseE ..) | subject@(.casePlace ..) => do
        let some (operand,arms,access) := EnumBranch.observation subject | throw "proof loop trace: missing case"
        let ty ← state.operandType operand program
        if access.isSome || ty != .bool then
          let branches ← EnumBranch.derive program state.models ty (← state.read operand program) arms access
          let reports ← branches.mapM fun branch => do
            let consumed ← state.consume (EnumBranch.branchOperand subject operand branch.names) program
            unless branch.names.all (fun name => (state.types.lookup name).isNone) do
              throw "proof loop trace: payload binding shadows an existing place"
            let count := branch.domains.length+1
            let next := consumed.shift count
            let next := {next with
              sharedPayloads := if access == some .shareBound then branch.names ++ next.sharedPayloads else next.sharedPayloads
              types := next.types ++ branch.names.zip branch.types
              locals := next.locals ++ branch.names.zip (branch.values.map some)}
            let payloads := (branch.types.zip branch.domains).zipIdx.map fun ((ty,domain),i) =>
              ({origin := .ordinary (.enumPayload path branch.tag branch.names[i]? ty),domain} : Binder)
            let added := payloads ++ [{origin := .ordinary (.enumGuard path branch.tag),domain := branch.equation}]
            let report ← analyze requested program context next (telescope ++ added)
              (inputs.map (shift count)) (shift count post) (shiftFrames count frames)
              ((path ++ [.arm branch.tag],some branch.body)::(path,none)::rest)
            pure (report.introduce (added.map (·.domain)))
          pure <| reports.foldr (fun report rest => if let some rest := rest then some (together report rest) else some report) none
            |>.getD {goal := c "True"}
        else
          let (yes,no) ← match arms with
            | .cons "true" [] yes (.cons "false" [] no .nil)
            | .cons "false" [] no (.cons "true" [] yes .nil) => pure (yes,no)
            | _ => throw "proof loop trace: Boolean branch is incomplete"
          let value ← state.read operand program
          let consumed ← state.consume operand program
          let arm (tag : Bool) (code : Stmt) := do
            let guard := boolEq value (c (if tag then "Bool.true" else "Bool.false"))
            let binders := telescope ++ [{origin := .ordinary (.branchGuard path tag),domain := guard}]
            let report ← analyze requested program context (consumed.shift 1) binders (inputs.map (shift 1)) (shift 1 post)
              (shiftFrames 1 frames) ((path ++ [.arm (if tag then "true" else "false")],some code)::(path,none)::rest)
            pure (report.introduce [guard])
          pure (together (← arm true yes) (← arm false no))
      | .cont label => do
        let (frame,_) ← target frames label
        let current ← values state frame.carried
        let goal := apply frame.invariant current
        pure {goal,jumps := [{path,targetPath := frame.path,label,kind := .continue_,actualValues := current,state,telescope,goal}]}
      | .brk label => do
        let (frame,outer) ← target frames label
        let current ← values state frame.carried
        let exit := {state with types := frame.types,locals := state.locals.filter (fun (name,_) => (frame.types.map Prod.fst).contains name)}
        let report ← analyze requested program context exit telescope inputs post outer frame.continuation
        pure {report with jumps := {
          path,targetPath := frame.path,label,kind := .break_,actualValues := current,state,telescope
          goal := report.goal} :: report.jumps}
      | .loop label body => do
        if frames.any (·.label == label) then throw "proof loop trace: duplicate enclosing label"
        let carried ← ProofLoop.carriedPlaces state body
        let entry ← values state carried
        let domains ← carried.zipIdx.mapM fun ((_,ty),index) => model (shiftModels index state.models) ty program
        let invariantType := domains.foldr ProofKernel.Term.pi (.sort 0)
        let count := domains.length
        let headValues := (List.range count).map fun index => ProofKernel.Term.bound (count - 1 - index)
        let head := (state.shift (count+1)).freshen carried headValues
        let invariant : Term := .bound count
        let premise := apply invariant headValues
        let stepDomains := domains.zipIdx.map fun (domain,index) => shift 1 domain index
        let headBinders := (carried.zip stepDomains).map fun ((name,ty),domain) =>
          ({origin := .headValue path name ty,domain} : Binder)
        let binders := telescope ++ [{origin := .invariant path label,domain := invariantType}] ++ headBinders ++
          [{origin := .headPremise path label,domain := premise}]
        let frame : Frame := {path,label,types := state.types,carried,invariant,continuation := (path,none)::rest}
        let report ← analyze requested program context (head.shift 1) binders (inputs.map (shift (count+2))) (shift (count+2) post)
          (shiftFrames 1 (frame :: shiftFrames (count+1) frames)) [(path ++ [.loopBody],some body)]
        let headGoal := stepDomains.foldr ProofKernel.Term.pi (.pi premise report.goal)
        let entryGoal := apply (.bound 0) (entry.map (shift 1))
        pure {report with
          goal := existsInvariant invariantType (andP entryGoal headGoal)
          loops := {path,label,state,telescope,carried,invariantType,entryGoal,headGoal} :: report.loops}
      | _ => throw "proof loop trace: statement is not represented"
    return result.point requested {path,phase := .before} state telescope

structure Result where
  conditionType : Term
  report : Report

/-- Derive all metadata from actual core and check exact erasure against the
ordinary loop VC. All runtime and generic binder identities remain present. -/
def derive (f : FnDecl) (post : Proverb.TypedPostcondition) (functions : List FnDecl := [])
    (parameters : List TypeParameter := []) (genericFns : List GenericFnDecl := [])
    (program : Program := {}) (bounds : List TraitApplication := [])
    (requested : Option (List Boundary) := none) : Except String Result := do
  let program := {program with fns := functions,genericFns}
  let (scope,domains,_) ← TypedPostcondition.representedContractScope program f parameters bounds
  let some code := f.body | throw "proof loop trace: missing body"
  let inputs := (List.range domains.length).map fun index => ProofKernel.Term.bound (domains.length - 1 - index)
  let state : ProofLoop.State := {
    types := f.params.map fun p => (p.name,p.ty)
    locals := (f.params.map (·.name)).zip (inputs.map some),resultType := f.ret
    finalNames := (f.params.filter (·.mode == .mut)).map (·.name)
    callRanges := ← TypedPostcondition.callRanges post
    entryInputs := (f.params.map (·.name)).zip inputs
    models := shiftModels domains.length scope.models
    evidence := TypedPostcondition.shiftEvidence domains.length (TypedPostcondition.Evidence.ofScope scope)}
  let genericBinders := parameters.zipIdx |>.map fun (p,index) =>
    ({origin := .ordinary (.model p.name),domain := scope.domains[index]!} : Binder)
  let snapshotBinders := scope.snapshots.zipIdx |>.map fun ((name,_),index) =>
    ({origin := .ordinary (.snapshotType name),domain := scope.domains[parameters.length+index]!} : Binder)
  let evidenceBinders := scope.evidence.zipIdx |>.map fun ((application,_),index) =>
    ({origin := .ordinary (.logicalEvidence application),domain := scope.domains[parameters.length+snapshotBinders.length+index]!} : Binder)
  let inputsBinders := (f.params.zip domains).map fun (p,domain) =>
    ({origin := .ordinary (.parameter p.name p.ty),domain} : Binder)
  let telescope := genericBinders ++ snapshotBinders ++ evidenceBinders ++ inputsBinders
  let condition ← TypedPostcondition.predicateInScope program {parameters,bounds} state.models state.evidence post post.condition
  let range ← TypedPostcondition.entryRangePremise program state.models f post
  let snapshots ← TypedPostcondition.entrySnapshots program state.models state.evidence.snapshots f post range.isSome
  let (state,telescope,inputs,condition) := match range with
    | none => (state,telescope,inputs,condition)
    | some domain => (state.shift 1,telescope ++ [({origin := .ordinary .entryRanges,domain} : Binder)],
        inputs.map (shift 1),shift 1 condition)
  let telescope := telescope ++ snapshots.domains.map (fun domain => ({origin := .ordinary .entrySnapshot,domain} : Binder))
  let state := {state.shift snapshots.domains.length with callSnapshots := snapshots.results}
  let inputs := inputs.map (shift snapshots.domains.length)
  let condition := shift snapshots.domains.length condition
  let required ← TypedPostcondition.requirementAt program {parameters,bounds} state.models state.evidence post inputs
  let report ← match required with
    | none => analyze requested program {parameters,bounds} state telescope inputs condition [] [([],some code)]
    | some r => do
      let binder : Binder := {origin := .ordinary .entryRequirement,domain := r}
      let inner ← analyze requested program {parameters,bounds} (state.shift 1) (telescope ++ [binder])
        (inputs.map (shift 1)) (shift 1 condition) [] [([],some code)]
      pure (inner.introduce [r])
  let report := report.introduce (telescope.map (·.domain))
  let (conditionType,ordinary) ← ProofLoop.obligation f post functions parameters genericFns program bounds
  unless report.goal == ordinary do throw "proof loop trace: metadata erasure changed the ordinary obligation"
  if let some boundaries := requested then
    unless boundaries.eraseDups.length == boundaries.length do
      throw "proof loop trace: a requested source boundary is duplicated"
    for boundary in boundaries do
      unless report.points.any (·.boundary == boundary) do
        throw "proof loop trace: a requested source boundary is unreachable or absent"
  return {conditionType,report}

end Proverb.ProofLoopTrace
