import Proverb.GenericDeclarations
import Proverb.LogicalWitness
import Proverb.EnumBranch
import Proverb.RecordEdit

/-! Typed obligations for represented bodies, Boolean/enum branches and typed direct calls.
The checker derives the proposition from the actual runtime body. Neither a
frontend-provided goal nor the legacy boolean search supplies a premise.
Unsupported bodies fail closed; this pass does not replace ownership checking.
-/
namespace Proverb.TypedPostcondition
abbrev LTerm := ProofKernel.Term
abbrev Locals := List (String × Option LTerm)
abbrev Types := List (String × Ty)

private def c (n : String) : LTerm := .constant n []
abbrev Models := List (String × LTerm)
private def modelType (p : Program) (models : Models) (ty : Ty) : Except String LTerm :=
  RuntimeModel.type p models ty

private def value (locals : Locals) (operand : Operand) (p : Program := {}) (models : Models := []) (types : Types := []) : Except String LTerm :=
  match operand with
  | .copy (.loc x) | .move (.loc x) =>
    match locals.lookup x with
    | some (some t) => .ok t
    | _ => .error s!"typed postcondition: {x} has no model value"
  | .copy (.field x field) | .move (.field x field) => do
    let some (some parent) := locals.lookup x | throw "typed postcondition: field parent has no model value"
    let some ty := types.lookup x | throw "typed postcondition: field parent has no runtime type"
    let (shape,fields) ← RuntimeModel.structModel p models ty
    let some index := shape.fields.findIdx? (·.1 == field) | throw "typed postcondition: unknown field"
    RuntimeModel.project fields (RuntimeModel.marker shape.origin).1 parent index
  | .nat n => .ok (.nat (toString n))
  | .char n => if n.isValidChar then .ok (.nat (toString n))
               else .error "typed postcondition: invalid Unicode scalar value"
  | .integer _ false n | .targetInteger _ false n =>
    if n < 0 then .error "typed postcondition: negative unsigned literal"
    else .ok (.nat (toString n.toNat))
  | .bool b => .ok (c (if b then "Bool.true" else "Bool.false"))
  | .integer _ true n | .targetInteger _ true n =>
    match n with
    | .ofNat k => pure (.app (c "Int.ofNat") (.nat (toString k)))
    | .negSucc k => pure (.app (c "Int.negSucc") (.nat (toString k)))
  | .unit => .ok (.constant "PUnit.unit" [1])
  | _ => .error "typed postcondition: this operand is not represented"

/-- Models read from actual runtime operand syntax and declared field layouts. -/
def runtimeValue (p : Program) (models : Models) (types : Types) (locals : Locals) (operand : Operand) : Except String LTerm :=
  value locals operand p models types

#guard (runtimeValue {} [] [] [] (.char 0x1F642)).toOption == some (.nat "128578")
#guard !(runtimeValue {} [] [] [] (.char 0xD800)).isOk
#guard !(runtimeValue {} [] [] [] (.char 0x110000)).isOk

def runtimeConstruct (p : Program) (models : Models) (types : Types) (locals : Locals)
    (ty : Ty) (values : List (String × Operand)) : Except String LTerm := do
  let (shape,fields) ← RuntimeModel.structModel p models ty
  unless values.length == shape.fields.length && (values.map (·.1)).eraseDups.length == values.length do
    throw "typed postcondition: wrong constructor fields"
  let arguments ← shape.fields.mapM fun (name,_) => do
    let some operand := values.lookup name | throw "typed postcondition: missing constructor field"
    value locals operand p models types
  let (tail,marker) := RuntimeModel.marker shape.origin
  RuntimeModel.productValue fields tail arguments marker

def runtimeVariant (p : Program) (models : Models) (types : Types) (locals : Locals)
    (ty : Ty) (name : String) (arguments : List Operand) : Except String LTerm := do
  RuntimeModel.variantValue p models ty name (← arguments.mapM (value locals · p models types))

private def shift (n : Nat) (t : LTerm) : LTerm :=
  let rec go (depth : Nat) : LTerm → LTerm
    | .bound i => .bound (if i < depth then i else i+n)
    | .app f a => .app (go depth f) (go depth a)
    | .lam d b => .lam (go depth d) (go (depth+1) b)
    | .pi d b => .pi (go depth d) (go (depth+1) b)
    | .letE d v b => .letE (go depth d) (go depth v) (go (depth+1) b)
    | t => t
  go 0 t
private def shiftModels (n : Nat) (models : Models) : Models :=
  models.map fun (x,t) => (x,shift n t)

abbrev Snapshots := List (String × LTerm)

def resourcePremise (context : Generics.Scope) (models : Models)
    (evidence : LogicalWitness.Evidence) (snapshots : Snapshots) (proof : TokenProof) : Except String LTerm := do
  let arguments ← context.parameters.mapM fun param => do
    let some model := models.lookup param.name | throw "resource proof is missing a generic model"
    pure model
  let captures ← proof.captures.mapM fun name => do
    let some value := snapshots.lookup name | throw "resource proof snapshot is unavailable"
    pure value
  return (arguments ++ evidence.map Prod.snd ++ captures).foldl ProofKernel.Term.app proof.predicate

def recordSnapshot (snapshots : Snapshots) (name : String) (value : LTerm) :
    Except String Snapshots := do
  if (snapshots.lookup name).isSome then throw "resource proof snapshot is already recorded"
  return (name,value) :: snapshots

def observedSnapshot (ty : Ty) (value : LTerm) : Except String (Option LTerm × LTerm) := do
  let (width,signed) ← match ty with
    | .bool | .unit => return (none,value)
    | .int width => pure (width,false)
    | .sint width => pure (width,true)
    | .targetInt width signed =>
      if width == 32 || width == 64 then pure (width,signed) else throw "invalid target snapshot width"
    | _ => throw "this runtime snapshot type is not represented"
  unless [8,16,32,64,128].contains width do throw "invalid integer snapshot width"
  let (domain,range) := RuntimeModel.integerSnapshot width signed
  let capture := [domain,range,shift 1 value,.bound 0].foldl ProofKernel.Term.app (.constant "PSigma.mk" [1,0])
  return (some (.app range value),capture)
private def applyModels (p : Program) (models : Models) (arguments : List Ty) (term : LTerm) : Except String LTerm := do
  return (← arguments.mapM (modelType p models)).foldl ProofKernel.Term.app term
abbrev Evidence := List (TraitApplication × LTerm)
private def shiftEvidence (n : Nat) (evidence : Evidence) : Evidence :=
  evidence.map fun (a,t) => (a,shift n t)


private def applyEvidence (p : Program) (context : Generics.Scope) (models : Models) (evidence : Evidence)
    (post : Proverb.TypedPostcondition) (term : LTerm) : Except String LTerm := do
  let term ← applyModels p models post.models term
  return (← post.evidence.mapM (LogicalWitness.selected p context models evidence)).foldl ProofKernel.Term.app term

private abbrev Scope := LogicalWitness.Scope
private def scope := LogicalWitness.scope

private def shiftLocals (locals : Locals) : Locals :=
  locals.map fun (x,v) => (x,v.map (shift 1))
private def eqBool (a b : LTerm) : LTerm :=
  [c "Bool",a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])

private def operandType (types : Types) (operand : Operand) (p : Program := {}) (models : Models := []) : Except String Ty :=
  match operand with
  | .copy (.loc x) | .move (.loc x) =>
    match types.lookup x with
    | some t => .ok t
    | none => .error s!"typed postcondition: undeclared operand {x}"
  | .copy (.field parent field) | .move (.field parent field) => do
    let some ty := types.lookup parent | throw "typed postcondition: missing field parent"
    let (shape,_) ← RuntimeModel.structModel p models ty
    let some fieldTy := shape.fields.lookup field | throw "typed postcondition: unknown field"
    pure fieldTy
  | .nat _ => .ok (.int 32)
  | .char _ => .ok .char
  | .integer w signed _ => .ok (if signed then .sint w else .int w)
  | .targetInteger w signed _ => .ok (.targetInt w signed)
  | .bool _ => .ok .bool
  | _ => .error "typed postcondition: this comparison operand is not represented"

private def eqAt (t a b : LTerm) : LTerm :=
  [t,a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def andP (a b : LTerm) : LTerm := .app (.app (c "And") a) b
private def le (a b : LTerm) : LTerm := .app (.app (c "Nat.le") a) b
private def implies (a b : LTerm) : LTerm := .pi a (shift 1 b)

/-- Facts of the actual primitive result, never a user-provided proposition.
Unsigned order uses its mathematical Nat values; Boolean order is false < true. -/
private def comparisonFacts (op : String) (ty : Ty) (a b result : LTerm) : Except String LTerm := do
  let model ← match ty with
    | .int _ | .targetInt _ false | .char => pure (c "Nat")
    | .sint _ | .targetInt _ true =>
      if op == "eq" || op == "ne" then pure (c "Int")
      else throw "typed postcondition: signed order is not represented"
    | .bool => pure (c "Bool")
    | _ => throw "typed postcondition: this primitive comparison type is not represented"
  let equal := eqAt model a b
  let positive ← match op with
    | "eq" => pure equal
    | "ne" => pure (implies equal (c "False"))
    | "lt" => pure (if ty == .bool then andP (eqBool a (c "Bool.false")) (eqBool b (c "Bool.true"))
      else le (.app (c "Nat.succ") a) b)
    | _ => throw "typed postcondition: this primitive is not represented"
  let negative := if op == "ne" then equal
    else if op == "lt" && ty != .bool then le b a
    else implies positive (c "False")
  return andP (implies (eqBool result (c "Bool.true")) positive)
    (implies (eqBool result (c "Bool.false")) negative)

/-- The ordinary Core checker resolves borrowed permissions and checks their
    modes and indices. Borrowing them introduces no formula in the typed VC. -/
private def representedContract (f : FnDecl) : Bool :=
  f.lresults.isEmpty && f.needs.all (·.mode == .shr) &&
  f.needsP.isEmpty && f.gives.isEmpty && f.givesP.isEmpty && (f.retMode == .val ||
    f.typedPostcondition.isSome)

/-- Calls returning exclusive views need a delayed restoration transition. -/
def representedSignature (f : FnDecl) : Bool :=
  f.retMode != .mut && representedContract f

private def borrowedArguments (args : List LArg) : Bool :=
  args.all fun arg => match arg with | .shr _ => true | _ => false

private def callee (p : Program) : RVal → Except String (FnDecl × List Arg)
  | .call name args loans [] => do
    unless borrowedArguments loans do throw "typed postcondition: this permission transfer is not represented"
    let some f := p.fns.find? (·.name == name) | throw "typed postcondition: unknown callee"
    return (f,args)
  | .instance (.function name types indices) args loans [] => do
    unless borrowedArguments loans do throw "typed postcondition: this permission transfer is not represented"
    let some f := p.genericFns.find? (·.definition.name == name) | throw "typed postcondition: unknown generic callee"
    unless f.parameters.length == types.length && f.definition.lparams.length == indices.length do
      throw "typed postcondition: wrong generic argument count"
    return (Generics.substFn ((f.parameters.map (·.name)).zip types) (f.definition.lparams.zip indices) {f.definition with body := none},args)
  | .instance (.member application name types []) args loans [] => do
    unless borrowedArguments loans do throw "typed postcondition: this permission transfer is not represented"
    let some tr := p.traits.find? (·.name == application.name)
      | throw "typed postcondition: unknown trait"
    unless application.types.length == tr.parameters.length && application.indices.isEmpty && tr.indices.isEmpty do
      throw "typed postcondition: this trait application is not represented"
    let some declared := tr.members.find? (·.definition.name == name)
      | throw "typed postcondition: unknown trait member"
    let member := Generics.memberAt tr application declared
    unless member.parameters.length == types.length && member.definition.lparams.isEmpty do
      throw "typed postcondition: wrong member argument count"
    return (Generics.substFn ((member.parameters.map (·.name)).zip types) [] {member.definition with body := none},args)
  | _ => .error "typed postcondition: this call is not represented"

private def heldCall? : Stmt → Option (String × RVal)
  | .holdCall x f args loans binds => some (x,.call f args loans binds)
  | .holdCallInstance x f args loans binds => some (x,.instance f args loans binds)
  | _ => none

private def sharedResultType (p : Program) (types : Types) (name : String) (call : RVal) : Except String Ty := do
  let (f,_) ← callee p call
  unless f.retMode == .shr && f.typedPostcondition.isSome && f.params.all (·.mode != .mut) do
    throw "typed hold-call requires a contracted shared accessor"
  if (types.lookup name).isSome then throw "typed hold shadows an existing place"
  pure f.ret

/-- Shared model definition of the checked finite primitive comparison fact.
Control-flow VC extensions use this same relation on their actual operands;
the independently implemented Rust checker still derives its own terms. -/
def primitiveComparisonFacts (op : String) (ty : Ty) (left right result : LTerm) : Except String LTerm :=
  comparisonFacts op ty left right result

/-- Resolve the already declared runtime call identity for an independent
control-flow VC extension. This supplies a signature, never a body proof. -/
def runtimeCallee (program : Program) (call : RVal) : Except String (FnDecl × List Arg) :=
  callee program call

def predicateInScope (program : Program) (context : Generics.Scope) (models : Models) (evidence : Evidence)
    (post : Proverb.TypedPostcondition) (term : LTerm) : Except String LTerm :=
  applyEvidence program context models evidence post term

def requirementAt (p : Program) (context : Generics.Scope) (models : Models)
    (evidence : Evidence) (post : Proverb.TypedPostcondition) (arguments : List LTerm) :
    Except String (Option LTerm) := do
  let some predicate := post.requirement | return none
  let requirement ← applyEvidence p context models evidence post predicate
  return some (arguments.foldl ProofKernel.Term.app requirement)

private def finalParameters (f : FnDecl) : List Param := f.params.filter (fun param => param.mode == .mut)

def returnGoal (p : Program) (models : Models) (types : Types) (locals : Locals)
    (finalNames : List String) (inputs : List LTerm) (post : LTerm) (result : Operand) :
    Except String LTerm := do
  let finals ← finalNames.mapM fun name => value locals (.copy (.loc name)) p models types
  return (inputs ++ finals ++ [← value locals result p models types]).foldl ProofKernel.Term.app post

/-- The exclusive caller may leave any whole payload of the declared type.
    At return, quantify over that future value and rebuild the parent model
    using the tag identified by the active pattern. -/
private def placeGoal (p : Program) (models : Models) (types : Types) (locals : Locals)
    (payloads : List (String × (String × Ty × String))) (finalNames : List String)
    (inputs : List LTerm) (post : LTerm) (place : Place) : Except String LTerm := do
  if let .loc alias := place then
    if let some (parent, ty, tag) := payloads.lookup alias then
      unless finalNames == [parent] do throw "typed exclusive return: unexpected parent"
      let some fieldTy := types.lookup alias | throw "typed exclusive return: missing payload type"
      let initial ← value locals (.copy place) p models types
      let rebuilt ← RuntimeModel.variantValue p (shiftModels 1 models) ty tag [.bound 0]
      let entry := inputs.foldl ProofKernel.Term.app post
      return .pi (← modelType p models fieldTy)
        ([rebuilt,shift 1 initial,.bound 0].foldl ProofKernel.Term.app (shift 1 entry))
  returnGoal p models types locals finalNames inputs post (.copy place)

structure CallOutput where
  place : String
  ty : Ty
  domain : LTerm

/-- Domain of each fresh post-call value, in its preceding telescope. -/
def callOutputs (p : Program) (models : Models) (callee : FnDecl) (args : List Arg)
    (dst : String) : Except String (List CallOutput) := do
  unless callee.params.length == args.length do throw "typed postcondition: wrong call arity"
  let mut outputs : List CallOutput := []
  for (formal, actual) in callee.params.zip args do
    match formal.mode,actual with
    | .mut,.mut (.loc x) =>
      let domain ← modelType p (shiftModels outputs.length models) formal.ty
      outputs := outputs ++ [{place := x, ty := formal.ty, domain}]
    | .val,.val _ | .shr,.shr _ => pure ()
    | _,_ => throw "typed postcondition: unsupported argument mode or mutable projection"
  let domain ← modelType p (shiftModels outputs.length models) callee.ret
  return outputs ++ [{place := dst, ty := callee.ret, domain}]

def entryOperand : Arg → Except String Operand
  | .val o => pure o
  | .shr (.loc x) | .mut (.loc x) => pure (.copy (.loc x))
  | .shr (.field parent field) => pure (.copy (.field parent field))
  | _ => throw "typed postcondition: projected argument"

example : entryOperand (.shr (.field "record" "field")) =
    .ok (.copy (.field "record" "field")) := rfl
example : (entryOperand (.mut (.field "record" "field"))).isOk = false := rfl

def callGuarantee (p : Program) (context : Generics.Scope) (models : Models)
    (evidence : Evidence) (contract : Proverb.TypedPostcondition) (arguments : List LTerm) (count : Nat) :
    Except String LTerm := do
  let condition ← applyEvidence p context models evidence contract contract.condition
  let captured := arguments.foldl ProofKernel.Term.app condition
  return (List.range count).reverse.foldl (fun pred i => .app pred (.bound i)) (shift count captured)

private def holdParent : Mode → Place → Except String String
  | .mut, .loc n | .shr, .loc n | .shr, .field n _ => pure n
  | _, _ => throw "typed hold requires a whole local or a shared field of a whole record"

private def unaryPayloadParent (subject : Stmt) (names : List String) : Except String (Option (String × String)) := do
  if let .casePlace .mut place _ := subject then
    if let [alias] := names then
      let .loc parent := place | throw "typed exclusive enum match requires a whole local"
      return some (alias, parent)
  return none

/-- A delayed accessor predicate is closed over the parent's entry value.
    The captured yield value survives subsequent assignments to the view. -/
structure PendingRelease where
  parent : String
  predicate : LTerm
  yielded : LTerm
  deriving BEq, Repr, Inhabited

private def PendingRelease.lift (r : PendingRelease) (n : Nat) : PendingRelease :=
  {r with predicate := shift n r.predicate, yielded := shift n r.yielded}

private def PendingRelease.fact (r : PendingRelease) (latest : LTerm) : LTerm :=
  ([.bound 0, shift 1 r.yielded, shift 1 latest] : List LTerm).foldl .app (shift 1 r.predicate)

/-- Only a conjunct independent of both future values holds at yield. The
    innermost binders are final result, initial result and final parent.
    All binder domains and local binders count when checking dependence. -/
private def mentionsFinal (depth : Nat) : LTerm → Bool
  | .bound i => i == depth || i == depth+2
  | .app f a => mentionsFinal depth f || mentionsFinal depth a
  | .pi d b | .lam d b => mentionsFinal depth d || mentionsFinal (depth+1) b
  | .letE d v b => mentionsFinal depth d || mentionsFinal depth v || mentionsFinal (depth+1) b
  | _ => false

private def yieldPart : LTerm → Option LTerm
  | .app (.app (.constant "And" []) a) b =>
    match yieldPart a, yieldPart b with
    | some x,some y => some (andP x y)
    | x,none | none,x => x
  | t => if mentionsFinal 0 t then none else some t

private def yieldPredicate : Nat → LTerm → Option LTerm
  | 0,t => yieldPart t
  | n+1,.lam _ b => yieldPredicate n b
  | _,_ => none

-- A nested predicate's own variable can coincide numerically with the
-- outer final result. A free reference to either future value cannot escape.
#guard yieldPart (.pi (c "Nat") (.bound 0)) == some (.pi (c "Nat") (.bound 0))
#guard (yieldPart (.pi (c "Nat") (.bound 1))).isNone
#guard (yieldPart (.letE (c "Nat") (.nat "1") (.bound 3))).isNone
#guard (yieldPart (.lam (.bound 2) (c "True"))).isNone

private def exclusiveCall (p : Program) (context : Generics.Scope) (models : Models) (evidence : Evidence)
    (types : Types) (locals : Locals) (alias : String) (f : FnDecl) (args : List Arg) :
    Except String (PendingRelease × LTerm × Option LTerm × Option LTerm) := do
  unless f.params.length == args.length do throw "typed exclusive accessor: wrong argument count"
  let some contract := f.typedPostcondition | throw "typed exclusive accessor requires a contract"
  unless representedContract f && f.retMode == .mut && (types.lookup alias).isNone do
    throw "invalid exclusive accessor signature or alias"
  let positions ← (f.params.zip args).filterMapM fun (formal,actual) => do
    match formal.mode,actual with
    | .mut,.mut (.loc x) =>
      unless types.lookup x == some formal.ty do throw "typed exclusive accessor: wrong parent type"
      return some x
    | .val,.val _ => return none
    | _,_ => throw "typed exclusive accessor requires an owned argument or a mutable local"
  let [parent] := positions | throw "typed exclusive accessor requires one mutable parent"
  let entries ← args.mapM fun arg => do value locals (← entryOperand arg) p models types
  let parentEntry ← value locals (.copy (.loc parent)) p models types
  let predicate ← applyEvidence p context models evidence contract contract.condition
  let required ← requirementAt p context models evidence contract entries
  let rec supplied (args : List LTerm) : LTerm → LTerm × List LTerm
    | .app fn arg => supplied (arg::args) fn
    | t => (t,args)
  let (head,closed) := supplied [] contract.condition
  let early ← (yieldPredicate (closed.length + contract.models.length + contract.evidence.length + entries.length + 3) head).mapM fun term => do
    let ms ← contract.models.mapM (modelType p models)
    let es ← contract.evidence.mapM (LogicalWitness.selected p context models evidence)
    let inputs := (ms ++ es ++ entries ++ [parentEntry]).map (shift 1)
    RuntimeModel.substitute (closed ++ inputs ++ [.bound 0,.bound 0]) term
  return (⟨parent, shift 1 (entries.foldl .app predicate), .bound 0⟩, ← modelType p models f.ret, required, early)

-- The resource ledger checks the exact logical and token results. The
-- runtime certificate must account for the operand at the same return.
def runtimeEffect (tokenReturns : Bool) (stmt : Stmt) : Stmt :=
  if tokenReturns then
    match stmt with
    | .ret o _ | .tokenStep (.runtimeReturn o ..) => .ret o []
    | _ => stmt.runtimeTokenAssignment?.getD stmt
  else stmt.runtimeTokenAssignment?.getD stmt

private structure HoldModels where
  tokenReturns : Bool := false
  pending : List (String × PendingRelease) := []
  payloads : List (String × (String × Ty × String)) := []
  shared : List String := []
  /-- Each exclusive whole-place alias restores its immediate parent. -/
  parents : List (String × String) := []
  resourceSnapshots : Snapshots := []

private def HoldModels.lift (h : HoldModels) (n : Nat) : HoldModels :=
  {h with
    pending := h.pending.map fun (x,r) => (x,r.lift n)
    resourceSnapshots := h.resourceSnapshots.map fun (x,t) => (x,shift n t)}

/-- Symbolically follow both sides of a boolean branch, carrying the remaining
statements into each side. The only new premise is the branch's actual test. -/
private partial def body (holds : HoldModels) (finalNames : List String) (p : Program) (context : Generics.Scope) (models : Models) (evidence : Evidence) (types : Types) (locals : Locals) (inputs : List LTerm) (post : LTerm)
    (code : List Stmt) (edit : Option RecordEdit.OpenRecord := none) : Except String LTerm := do
  let code := match code with
    | statement :: rest => runtimeEffect holds.tokenReturns statement :: rest
    | [] => []
  let edit := code.head?.bind (RecordEdit.extractionState edit)
  if let .tokenStep action :: rest := code then
    if let .captureSnapshot place ty name := action then
      unless types.lookup place == some ty do throw "resource proof snapshot type differs from its place"
      let current ← value locals (.copy (.loc place)) p models types
      let (range,captured) ← observedSnapshot ty current
      if let some range := range then
        let lifted := holds.lift 1
        let snapshots ← recordSnapshot lifted.resourceSnapshots name captured
        let goal ← body {lifted with resourceSnapshots := snapshots} finalNames p context
          (shiftModels 1 models) (shiftEvidence 1 evidence) types (shiftLocals locals)
          (inputs.map (shift 1)) (shift 1 post) rest (edit.map (RecordEdit.OpenRecord.underBinders 1))
        return .pi range goal
      else
        let snapshots ← recordSnapshot holds.resourceSnapshots name captured
        return ← body {holds with resourceSnapshots := snapshots} finalNames p context models evidence
          types locals inputs post rest edit
    if let .exportValue name _ family := action then
      let domain ← resourcePremise context models evidence holds.resourceSnapshots family
      let next := holds.lift 1
      let captures ← recordSnapshot next.resourceSnapshots name (.bound 0)
      let goal ← body {next with resourceSnapshots := captures} finalNames p context
        (shiftModels 1 models) (shiftEvidence 1 evidence) types (shiftLocals locals)
        (inputs.map (shift 1)) (shift 1 post) rest
        (edit.map (RecordEdit.OpenRecord.underBinders 1))
      return .pi domain goal
    if action.requiredProof.isSome || action.exportedProof.isSome then
      let premise proof := resourcePremise context models evidence holds.resourceSnapshots proof
      let goal ← match action.exportedProof with
        | some (_,proof) => do
          let next ← body (holds.lift 1) finalNames p context (shiftModels 1 models) (shiftEvidence 1 evidence)
            types (shiftLocals locals) (inputs.map (shift 1)) (shift 1 post) rest
            (edit.map (RecordEdit.OpenRecord.underBinders 1))
          pure (.pi (← premise proof) next)
        | none => body holds finalNames p context models evidence types locals inputs post rest edit
      if let some (_,proof) := action.requiredProof then
        return andP (← premise proof) goal
      return goal
  if let stmt :: rest := code then
    unless stmt matches .seq .. do
      if let some action := RecordEdit.transition p models types edit stmt (fun o => operandType types o p models) (fun o => value locals o p models types) then
        let (next,changes) ← action
        let mut ts := types
        let mut ls := locals
        for change in changes do
          match change with
          | .declare x ty =>
            discard <| modelType p models ty
            ts := (x,ty)::ts
            ls := (x,none)::ls
          | .forget x =>
            ts := ts.filter (fun b => b.1 != x)
            ls := ls.filter (fun b => b.1 != x)
          | .set x v => ls := (x,v)::ls.filter (fun binding => binding.1 != x)
        return ← body holds finalNames p context models evidence ts ls inputs post rest next
    if let some (name,call) := heldCall? stmt then
      let (f,args) ← callee p call
      if f.retMode == .mut then
        let (release, domain, required, early) ← exclusiveCall p context models evidence types locals name f args
        let held := holds.lift 1
        let next := (name,some (.bound 0 : LTerm)) :: (release.parent,none) :: shiftLocals (locals.filter (·.1 != release.parent))
        let held := {held with pending := (name,release)::held.pending}
        let n := if early.isSome then 2 else 1
        let goal ← body (if early.isSome then held.lift 1 else held) finalNames p context
          (shiftModels n models) (shiftEvidence n evidence) ((name,f.ret)::types)
          (if early.isSome then shiftLocals next else next) (inputs.map (shift n)) (shift n post) rest
        let cont := ProofKernel.Term.pi domain (early.elim goal (.pi · goal))
        return required.elim cont (andP · cont)
      let ty ← sharedResultType p types name call
      return ← body {holds with shared := name::holds.shared} finalNames p context models evidence
        ((name,ty)::types) ((name,none)::locals) inputs post (.assign (.loc name) call :: rest)
  match code with
  | [] => .error "typed postcondition: the body does not return a value"
  -- Token actions have their own ledger check. They leave runtime models alone.
  | .skip :: rest | .tokenStep _ :: rest =>
    body holds finalNames p context models evidence types locals inputs post rest
  | .seq a b :: rest => body holds finalNames p context models evidence types locals inputs post (a::b::rest) edit
  | .var x t :: rest => do
    let _ ← modelType p models t
    if (locals.lookup x).isSome then throw s!"typed postcondition: duplicate local {x}"
    body holds finalNames p context models evidence ((x,t)::types) ((x,none)::locals) inputs post rest
  | .assign (.loc x) (.use o) :: rest => do
    if (locals.lookup x).isNone then throw s!"typed postcondition: undeclared local {x}"
    let v ← value locals o p models types
    body holds finalNames p context models evidence types ((x,some v)::locals.filter (fun p => p.1 != x)) inputs post rest
  | .assign (.loc x) (.construct ty fields) :: rest => do
    if (locals.lookup x).isNone then throw "typed postcondition: undeclared constructor destination"
    let v ← runtimeConstruct p models types locals ty fields
    body holds finalNames p context models evidence types ((x,some v)::locals.filter (fun p => p.1 != x)) inputs post rest
  | .assign (.loc x) (.struct name fields) :: rest =>
    body holds finalNames p context models evidence types locals inputs post (.assign (.loc x) (.construct (.named name) fields)::rest)
  | .assign (.loc x) (.variant ty name arguments) :: rest => do
    if (locals.lookup x).isNone then throw "typed postcondition: undeclared enum destination"
    let v ← runtimeVariant p models types locals ty name arguments
    body holds finalNames p context models evidence types ((x,some v)::locals.filter (fun p => p.1 != x)) inputs post rest
  | .assign (.loc x) (.enum ty name arguments) :: rest =>
    body holds finalNames p context models evidence types locals inputs post (.assign (.loc x) (.variant (.named ty) name arguments)::rest)
  | .assign (.loc x) (.prim op a b) :: rest => do
    unless types.lookup x == some .bool do throw "typed postcondition: comparison destination must be bool"
    let ty ← operandType types a p models
    unless ty == (← operandType types b p models) do throw "typed postcondition: comparison operand types differ"
    let read (o : Operand) := value locals o p models types
    let (left,edit) ← RecordEdit.observeOperand edit a read
    let (right,edit) ← RecordEdit.observeOperand edit b read
    let result := ProofKernel.Term.bound 0
    let facts ← comparisonFacts op ty (shift 1 left) (shift 1 right) result
    let next := (x,some result)::(shiftLocals locals).filter (fun p => p.1 != x)
    let goal ← body (holds.lift 2) finalNames p context (shiftModels 2 models) (shiftEvidence 2 evidence) types (shiftLocals next)
      (inputs.map (shift 2)) (shift 2 post) rest (edit.map (RecordEdit.OpenRecord.underBinders 2))
    return .pi (c "Bool") (.pi facts goal)
  | .assign (.loc x) call :: rest => do
    if (locals.lookup x).isNone then throw s!"typed postcondition: undeclared local {x}"
    let (callee,args) ← callee p call
    unless representedSignature callee do
      throw "typed postcondition: this call signature is not represented"
    let outputs ← callOutputs p models callee args x
    let arguments ← args.mapM fun a => do value locals (← entryOperand a) p models types
    let n := outputs.length
    let next := outputs.foldl (fun ls out =>
      (out.place,some (ProofKernel.Term.bound 0))::(shiftLocals ls).filter (fun q => q.1 != out.place)) locals
    let bind (goal : LTerm) := outputs.foldr (fun out g => ProofKernel.Term.pi out.domain g) goal
    let some contract := callee.typedPostcondition | do
      return bind (← body (holds.lift n) finalNames p context (shiftModels n models) (shiftEvidence n evidence) types next
        (inputs.map (shift n)) (shift n post) rest)
    let guarantee ← callGuarantee p context models evidence contract arguments n
    let goal ← body (holds.lift (n+1)) finalNames p context (shiftModels (n+1) models) (shiftEvidence (n+1) evidence)
      types (shiftLocals next) (inputs.map (shift (n+1))) (shift (n+1) post) rest
    let required ← requirementAt p context models evidence contract arguments
    let continuation := bind (.pi guarantee goal)
    return required.elim continuation (andP · continuation)
  | .drop (.loc x) :: rest | .drop (.field x _) :: rest => do
    if (locals.lookup x).isNone then throw "typed postcondition: undeclared disposed local"
    body holds finalNames p context models evidence types ((x,none)::locals.filter (fun p => p.1 != x)) inputs post rest
  | .hold alias mode place :: rest => do
    let parent ← holdParent mode place
    if (types.lookup alias).isSome then throw "typed hold shadows an existing place"
    let ty ← operandType types (.copy place) p models
    let current ← value locals (.copy place) p models types
    let (active, remaining) := if mode == .mut then
      ({holds with parents := (alias,parent)::holds.parents}, (parent,none)::locals.filter (fun b => b.1 != parent))
      else ({holds with shared := alias::holds.shared}, locals)
    body active finalNames p context models evidence ((alias,ty)::types)
      ((alias,some current)::remaining) inputs post rest
  | .release x :: rest => do
    if let some r := holds.pending.lookup x then
      let some ty := types.lookup r.parent | throw "typed release: missing parent"
      let latest ← value locals (.copy (.loc x)) p models types
      let next := (r.parent,some (.bound 1 : LTerm)) :: shiftLocals (shiftLocals (locals.filter (·.1 != x)))
      let held := {holds with pending := holds.pending.filter (·.1 != x)}
      let goal ← body (held.lift 2) finalNames p context (shiftModels 2 models) (shiftEvidence 2 evidence)
        (types.filter (·.1 != x)) next (inputs.map (shift 2)) (shift 2 post) rest
      return .pi (← modelType p models ty) (.pi (r.fact latest) goal)
    if let some (parent, ty, tag) := holds.payloads.lookup x then
      let field ← value locals (.copy (.loc x)) p models types
      let restored ← RuntimeModel.variantValue p models ty tag [field]
      let next := (parent,some restored)::locals.filter (fun b => b.1 != parent && b.1 != x)
      body {holds with payloads := holds.payloads.filter (·.1 != x)} finalNames p context
        models evidence (types.filter (·.1 != x)) next inputs post rest
    else if let some parent := holds.parents.lookup x then
      let current ← value locals (.copy (.loc x)) p models types
      let next := (parent,some current)::locals.filter (fun b => b.1 != parent && b.1 != x)
      body {holds with parents := holds.parents.filter (fun b => b.1 != x)} finalNames p context
        models evidence (types.filter (fun b => b.1 != x)) next inputs post rest
    else
      unless holds.shared.contains x do throw "typed release requires an active hold"
      body holds finalNames p context models evidence types locals inputs post (.end_ x :: rest)
  | .end_ x :: rest => body {holds with shared := holds.shared.erase x} finalNames p context models evidence (types.filter (fun p => p.1 != x)) (locals.filter (fun p => p.1 != x)) inputs post rest
  | .eliminateFalse :: _ => pure (.constant "False" [])
  | .returnPlace place [] :: _ => placeGoal p models types locals holds.payloads finalNames inputs post place
  | .ret o [] :: _ => returnGoal p models types locals finalNames inputs post o
  | subject@(.caseE ..) :: rest | subject@(.casePlace ..) :: rest => do
    let some (o,arms,access) := EnumBranch.observation subject | throw "typed match: missing case"
    let ty ← operandType types o p models
    if access.isSome || ty != .bool then
      let branches ← EnumBranch.derive p models ty (← value locals o p models types) arms access true
      let goals ← branches.mapM fun branch => do
        unless branch.names.all (fun name => (types.lookup name).isNone) do
          throw "typed postcondition: payload binding shadows an existing place"
        let count := branch.domains.length + 1
        let nextTypes := branch.names.zip branch.types ++ types
        let nextLocals := (branch.names.zip (branch.values.map some)) ++
          locals.map (fun (name,value) => (name,value.map (shift count)))
        let held := if access == some .shareBound then {holds with shared := branch.names ++ holds.shared} else holds
        let (held, nextLocals) ← match ← unaryPayloadParent subject branch.names with
          | some (alias,parent) => pure ({held with payloads := (alias,(parent,ty,branch.tag))::held.payloads},
              (parent,none)::nextLocals.filter (·.1 != parent))
          | none => pure (held,nextLocals)
        let goal ← body (held.lift count) finalNames p context (shiftModels count models) (shiftEvidence count evidence)
          nextTypes nextLocals (inputs.map (shift count)) (shift count post)
          (branch.body :: rest)
        pure (branch.domains.foldr ProofKernel.Term.pi (.pi branch.equation goal))
      return goals.foldr (fun goal rest => if let some rest := rest then some (andP goal rest) else some goal) none
        |>.getD (c "True")
    let (yes,no) ← match arms with
      | .cons "true" [] a (.cons "false" [] b .nil) => pure (a,b)
      | .cons "false" [] b (.cons "true" [] a .nil) => pure (a,b)
      | _ => throw "typed postcondition: only complete boolean branches are represented"
    let (test,edit) ← RecordEdit.observeOperand edit o (fun op => value locals op p models types)
    let branch (b : Bool) (code : Stmt) := do
      let premise := eqBool test (c (if b then "Bool.true" else "Bool.false"))
      let goal ← body (holds.lift 1) finalNames p context (shiftModels 1 models) (shiftEvidence 1 evidence) types (shiftLocals locals) (inputs.map (shift 1)) (shift 1 post) (code::rest) (edit.map (RecordEdit.OpenRecord.underBinders 1))
      pure (ProofKernel.Term.pi premise goal)
    return .app (.app (c "And") (← branch true yes)) (← branch false no)
  | _ => .error "typed postcondition: this runtime statement is not represented"

private def contractScope (p : Program) (f : FnDecl) (parameters : List TypeParameter)
    (bounds : List TraitApplication) : Except String (Scope × List LTerm × LTerm) := do
  unless representedContract f do
    throw "typed postcondition: resources or mixed contracts are not represented"
  unless (f.params.map (·.name)).eraseDups.length == f.params.length do
    throw "typed postcondition: duplicate parameter"
  let scope ← scope p parameters bounds
  let domains ← f.params.zipIdx.mapM fun (parameter,i) => modelType p (shiftModels i scope.models) parameter.ty
  let resultType ← modelType p (shiftModels f.params.length scope.models) f.ret
  return (scope,domains,resultType)

/-- The result predicate receives all entry models, then the final value of each
mutable formal in declaration order, then the result at yield. An exclusive
accessor also receives the value left in its result at release. -/
private def resultPredicate (p : Program) (f : FnDecl) (scope : Scope) (resultType : LTerm) :
    Except String LTerm := do
  let finals := finalParameters f
  let ds ← finals.zipIdx.mapM fun (param,i) => modelType p (shiftModels (f.params.length + i) scope.models) param.ty
  let finalResult := if f.retMode == .mut then .pi (shift (finals.length+1) resultType) (.sort 0) else .sort 0
  return ds.foldr ProofKernel.Term.pi (.pi (shift finals.length resultType) finalResult)

def representedContractScope (program : Program) (f : FnDecl) (parameters : List TypeParameter)
    (bounds : List TraitApplication) : Except String (Scope × List LTerm × LTerm) := do
  let (scope,domains,result) ← contractScope program f parameters bounds
  return (scope,domains,← resultPredicate program f scope result)

/-- An entry range follows from the physical parameter type. The certificate
selects positions, and the checker derives the propositions independently. -/
def entryRangePremise (program : Program) (models : RuntimeModel.Models)
    (f : FnDecl) (post : Proverb.TypedPostcondition) :
    Except String (Option LTerm) := do
  let parameters := post.entryRangeParameters
  let fields := post.entryRangeFields
  let pathLE (a b : Nat × List Nat) : Bool :=
    a.1 < b.1 || (a.1 == b.1 && (a.2 == b.2 || a.2.lex b.2))
  unless parameters == parameters.mergeSort && parameters == parameters.eraseDups &&
      fields == fields.mergeSort pathLE && fields == fields.eraseDups do
    throw "typed postcondition: entry range positions must be strictly increasing"
  unless fields.all (fun (_,path) => !path.isEmpty) do
    throw "typed postcondition: empty entry range field path"
  let positions := (parameters.map fun i => (i,[])) ++ fields
  let facts ← positions.mapM fun (i,path) => do
    let some parameter := f.params[i]? | throw "typed postcondition: unknown entry range parameter"
    let root := ProofKernel.Term.bound (f.params.length - 1 - i)
    let (physical,value) ← path.foldlM (init := (parameter.ty,root)) fun (ty,value) field => do
      let (shape,types) ← RuntimeModel.structModel program models ty
      let some (_,fieldType) := shape.fields[field]? | throw "typed postcondition: unknown entry range field"
      let fieldValue ← RuntimeModel.project types (RuntimeModel.marker shape.origin).1 value field
      return (fieldType,fieldValue)
    let (width,signed) ← match physical with
      | .int w => pure (w,false)
      | .sint w => pure (w,true)
      | .targetInt w s => if w == 32 || w == 64 then pure (w,s) else throw "invalid target snapshot width"
      | _ => throw "typed postcondition: entry range requires a concrete integer"
    unless [8,16,32,64,128].contains width do throw "invalid integer snapshot width"
    let (_,range) := RuntimeModel.integerSnapshot width signed
    return ProofKernel.Term.app range value
  return facts.head?.map fun head =>
    facts.drop 1 |>.foldl (fun a b => .app (.app (c "And") a) b) head

def checkRequirement (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (p : Program) (f : FnDecl) (parameters : List TypeParameter) (bounds : List TraitApplication)
    (post : Proverb.TypedPostcondition) : Except String Unit := do
  if let some predicate := post.requirement then
    let (scope,domains,_) ← contractScope p f parameters bounds
    let signature := scope.domains.foldr ProofKernel.Term.pi (domains.foldr ProofKernel.Term.pi (.sort 0))
    let predicate ← applyEvidence p {parameters,bounds} scope.models scope.evidence post predicate
    ProofKernel.check env {definitions, term := scope.domains.foldr ProofKernel.Term.lam predicate, type := signature}

/-- Check a required trait predicate as a signature, without assuming a proof
of an absent body. Implementations and defaults must prove it independently. -/
def checkDeclaration (env : Lean.Environment) (p : Program) (f : FnDecl)
    (parameters : List TypeParameter) (bounds : List TraitApplication) : Except String Unit := do
  let some post := f.typedPostcondition | return ()
  checkRequirement env p.logicalDefinitions p f parameters bounds post
  let (scope,domains,resultType) ← contractScope p f parameters bounds
  let _ ← entryRangePremise p (shiftModels f.params.length scope.models) f post
  let type := scope.domains.foldr ProofKernel.Term.pi
    (domains.foldr ProofKernel.Term.pi (← resultPredicate p f scope resultType))
  let condition ← applyEvidence p {parameters,bounds} scope.models scope.evidence post post.condition
  let term := scope.domains.foldr ProofKernel.Term.lam condition
  ProofKernel.check env {definitions := p.logicalDefinitions,term,type}

/-- The predicate's required type and the certificate's exact obligation.
Input names are replaced by stable entry values before any assignment. -/
def obligation (functions : List FnDecl) (f : FnDecl) (post : Proverb.TypedPostcondition)
    (parameters : List TypeParameter := []) (genericFns : List GenericFnDecl := [])
    (program : Program := {}) (bounds : List TraitApplication := []) : Except String (LTerm × LTerm) := do
  let p := {program with fns := functions,genericFns}
  let (scope,domains,resultType) ← contractScope p f parameters bounds
  let boundModels := shiftModels f.params.length scope.models
  let boundEvidence := shiftEvidence f.params.length scope.evidence
  let some code := f.body | throw "typed postcondition: a checked body is required"
  let values := f.params.zipIdx |>.map fun (p,i) => (p.name,some (ProofKernel.Term.bound (f.params.length - 1 - i)))
  let inputs := values.map (fun (_,v) => v.getD (c "False"))
  let condition ← applyEvidence p {parameters,bounds} boundModels boundEvidence post post.condition
  let goal ← body {tokenReturns := f.tokenContract.isSome} ((finalParameters f).map (·.name)) p {parameters,bounds} boundModels boundEvidence (f.params.map fun p => (p.name,p.ty)) values inputs condition [code]
  let required ← requirementAt p {parameters,bounds} boundModels boundEvidence post inputs
  let goal := required.elim goal (implies · goal)
  let goal := (← entryRangePremise p boundModels f post).elim goal (implies · goal)
  let close (t : LTerm) := scope.domains.foldr ProofKernel.Term.pi (domains.foldr ProofKernel.Term.pi t)
  pure (close (← resultPredicate p f scope resultType),close goal)

def check (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (functions : List FnDecl) (f : FnDecl) (parameters : List TypeParameter := []) (genericFns : List GenericFnDecl := [])
    (program : Program := {}) (bounds : List TraitApplication := []) : Except String Unit := do
  let some post := f.typedPostcondition | pure ()
  let (conditionType,goal) ← obligation functions f post parameters genericFns program bounds
  let p := {program with fns := functions,genericFns}
  checkRequirement env definitions p f parameters bounds post
  let scope ← scope p parameters bounds
  let close (t : LTerm) := scope.domains.foldr ProofKernel.Term.lam t
  let condition ← applyEvidence p {parameters,bounds} scope.models scope.evidence post post.condition
  let proofPost := match post.proofArguments with
    | none => post
    | some a => {post with models := a.models, evidence := a.evidence}
  let proof ← applyEvidence p {parameters,bounds} scope.models scope.evidence proofPost post.proof
  ProofKernel.check env {definitions,term := close condition,type := conditionType}
  -- The closed obligation must itself be a proposition, independently of the
  -- certificate. This is stronger than accepting an arbitrary typed value.
  ProofKernel.check env {definitions,term := goal,type := .sort 0}
  ProofKernel.check env {definitions,term := close proof,type := goal}


/-- Compiler-only addresses within the original sequence tree. They are not
part of serialized core and do not grant a source name any scope or access. -/
inductive PathStep where
  | seqLeft | seqRight | arm (variant : String) | loopBody
  deriving BEq, Repr, Inhabited
abbrev StatementPath := List PathStep
inductive PointPhase where
  | before | after
  deriving BEq, Repr, Inhabited
structure Boundary where
  path : StatementPath
  phase : PointPhase
  deriving BEq, Repr, Inhabited

inductive BinderOrigin where
  | model (name : String)
  | logicalEvidence (application : TraitApplication)
  | parameter (name : String) (ty : Ty)
  | callFinal (site : StatementPath) (name : String) (ty : Ty)
  | callResult (site : StatementPath) (name : String) (ty : Ty)
  | entryRequirement
  | entryRanges
  | callGuarantee (site : StatementPath)
  | resourceProof (site : StatementPath) (name : String)
  | resourceValue (site : StatementPath) (name : String)
  | resourceSnapshotRange (site : StatementPath)
  | comparisonResult (site : StatementPath) (name : String)
  | comparisonFacts (site : StatementPath)
  | branchGuard (site : StatementPath) (value : Bool)
  | enumPayload (site : StatementPath) (variant : String) (name : Option String) (ty : Ty)
  | enumGuard (site : StatementPath) (variant : String)
  | sourceJoinFact (site : Nat) (index : Nat)
  | sourceJoinChoice (site : Nat) (name : String) (arm : Bool)
  | sourceJoinValue (site : Nat) (name : String)
  deriving BEq, Repr, Inhabited
structure PlanBinder where
  origin : BinderOrigin
  /-- This type is scoped over the preceding telescope prefix. -/
  domain : LTerm
  deriving BEq, Repr, Inhabited
structure LocalModel where
  name : String
  ty : Ty
  value : Option LTerm
  deriving BEq, Repr, Inhabited
structure PointState where
  tokenReturns : Bool := false
  pending : List (String × PendingRelease) := []
  exclusivePayloads : List (String × (String × Ty × String)) := []
  exclusiveParents : List (String × String) := []
  sharedHolds : List String := []
  resourceSnapshots : Snapshots := []
  telescope : List PlanBinder
  models : Models
  evidence : Evidence
  entryInputs : List (String × LTerm)
  locals : List LocalModel
  /-- Source captures require readability in addition to a symbolic value.
  A moved value can still occur in an earlier immutable logical capture. -/
  readable : List String
  deriving BEq, Repr, Inhabited

def PointState.capture (s : PointState) (name : String) : Except String LTerm := do
  unless s.readable.contains name do throw "proof-site plan: place is not readable"
  let some binding := s.locals.find? (·.name == name) | throw "proof-site plan: unknown place"
  let some value := binding.value | throw "proof-site plan: place is uninitialized"
  return value

inductive Plan where
  | goal (type : LTerm)
  | intro (binder : PlanBinder) (next : Plan)
  | split (yes no : Plan)
  | point (boundary : Boundary) (state : PointState) (next : Plan)
  deriving Inhabited

/-- Metadata erasure reproduces an ordinary typed certificate obligation. -/
def Plan.erase : Plan → LTerm
  | .goal t => t
  | .intro b next => .pi b.domain next.erase
  | .split yes no => andP yes.erase no.erase
  | .point _ _ next => next.erase

def Plan.points : Plan → List (Boundary × PointState)
  | .goal _ => []
  | .intro _ next => next.points
  | .split yes no => yes.points ++ no.points
  | .point boundary state next => (boundary,state) :: next.points

structure ObligationPlan where
  conditionType : LTerm
  plan : Plan

private def PointState.symbols (s : PointState) : Locals := s.locals.map fun l => (l.name,l.value)
private def PointState.types (s : PointState) : Types := s.locals.map fun l => (l.name,l.ty)
def PointState.enter (s : PointState) (binder : PlanBinder) : PointState :=
  {s with
    pending := s.pending.map fun (x,r) => (x,r.lift 1)
    resourceSnapshots := s.resourceSnapshots.map fun (x,t) => (x,shift 1 t)
    telescope := s.telescope ++ [binder]
    models := shiftModels 1 s.models
    evidence := shiftEvidence 1 s.evidence
    entryInputs := s.entryInputs.map fun (n,t) => (n,shift 1 t)
    locals := s.locals.map fun l => {l with value := l.value.map (shift 1)}}
private def PointState.assign (s : PointState) (name : String) (value : Option LTerm) : PointState :=
  {s with
    locals := s.locals.map fun l => if l.name == name then {l with value} else l
    readable := (if value.isSome then [name] else []) ++ s.readable.filter (· != name)}

private def consumeOperand (p : Program) (s : PointState) : Operand → Except String PointState
  | .copy (.loc name) => do discard <| s.capture name; return s
  | .move (.loc name) => do
    discard <| s.capture name
    return {s with readable := s.readable.filter (· != name)}
  | .copy (.field x _) => do discard <| s.capture x; return s
  | .move (.field x _) => do
    discard <| s.capture x
    return (s.assign x none)
  | o => do discard <| value s.symbols o p s.models s.types; return s

private def consumeObserved (edit : Option RecordEdit.OpenRecord) (p : Program) (s : PointState)
    (operand : Operand) : Except String PointState :=
  match edit,operand with
  | some _,.copy (.field ..) | some _,.move (.field ..) => pure s
  | _,_ => consumeOperand p s operand

/-- Optional proof-site traversal. The separate symbolic obligation still
decides what must be proved. P1 deliberately does not expose path facts past
source joins: branches, loops and their lexical source scopes await P2. -/
private partial def planBody (finalNames : List String) (control : Bool) (p : Program) (context : Generics.Scope) (s : PointState) (post : LTerm)
    (code : List (StatementPath × Option Stmt)) (edit : Option RecordEdit.OpenRecord := none) : Except String Plan := do
  match code with
  | [] => throw "proof-site plan: the body does not return a value"
  | (path,none) :: rest => do
    return .point {path,phase := .after} s (← planBody finalNames control p context s post rest edit)
  | (path,some (.assign place (.struct name fields))) :: rest =>
    planBody finalNames control p context s post ((path,some (.assign place (.construct (.named name) fields)))::rest) edit
  | (path,some (.assign place (.enum ty name arguments))) :: rest =>
    planBody finalNames control p context s post ((path,some (.assign place (.variant (.named ty) name arguments)))::rest) edit
  | (path,some (.seq a b)) :: rest => do
    let tail := if control then (path,none) :: rest else rest
    let next ← planBody finalNames control p context s post
      ((path ++ [.seqLeft],some a)::(path ++ [.seqRight],some b)::tail) edit
    return if control then .point {path,phase := .before} s next else next
  | (path,some code) :: rest => do
    let code := runtimeEffect s.tokenReturns code
    let edit := RecordEdit.extractionState edit code
    let before := Plan.point {path,phase := .before} s
    let after (state : PointState) (condition : LTerm) (nextEdit : Option RecordEdit.OpenRecord := none) : Except String Plan := do
      return .point {path,phase := .after} state (← planBody finalNames control p context state condition rest nextEdit)
    if let .tokenStep action := code then
      if let .captureSnapshot place ty name := action then
        unless s.types.lookup place == some ty do throw "resource proof snapshot type differs from its place"
        let (range,captured) ← observedSnapshot ty (← s.capture place)
        if let some range := range then
          let binder : PlanBinder := ⟨.resourceSnapshotRange path, range⟩
          let next := s.enter binder
          let snapshots ← recordSnapshot next.resourceSnapshots name captured
          return before (.intro binder (← after {next with resourceSnapshots := snapshots} (shift 1 post)
            (edit.map (RecordEdit.OpenRecord.underBinders 1))))
        else
          let snapshots ← recordSnapshot s.resourceSnapshots name captured
          return before (← after {s with resourceSnapshots := snapshots} post edit)
      if let .exportValue name _ family := action then
        let domain ← resourcePremise context s.models s.evidence s.resourceSnapshots family
        let binder : PlanBinder := ⟨.resourceValue path name, domain⟩
        let next := s.enter binder
        let captures ← recordSnapshot next.resourceSnapshots name (.bound 0)
        return before (.intro binder (← after {next with resourceSnapshots := captures}
          (shift 1 post) (edit.map (RecordEdit.OpenRecord.underBinders 1))))
      if action.requiredProof.isSome || action.exportedProof.isSome then
        let premise proof := resourcePremise context s.models s.evidence s.resourceSnapshots proof
        let continuation ← match action.exportedProof with
          | some (name,proof) => do
            let binder : PlanBinder := ⟨.resourceProof path name, ← premise proof⟩
            pure (.intro binder (← after (s.enter binder) (shift 1 post)
              (edit.map (RecordEdit.OpenRecord.underBinders 1))))
          | none => after s post edit
        if let some (_,proof) := action.requiredProof then
          return before (.split (.goal (← premise proof)) continuation)
        return before continuation
    let read (o : Operand) := match o with
      | .copy (.loc x) | .move (.loc x) => s.capture x
      | _ => value s.symbols o p s.models s.types
    if let some action := RecordEdit.transition p s.models s.types edit code (fun o => operandType s.types o p s.models) read then
      let (next,changes) ← action
      let mut state := s
      for change in changes do
        match change with
        | .declare x ty =>
          discard <| modelType p state.models ty
          state := {state with locals := {name := x,ty,value := none} :: state.locals}
        | .forget x => state := {state with locals := state.locals.filter (·.name != x), readable := state.readable.erase x}
        | .set x v => state := state.assign x v
      return before (← after state post next)
    if let some (alias,call) := heldCall? code then
      let (f,args) ← callee p call
      if f.retMode == .mut then
        let (r,domain,required,early) ← exclusiveCall p context s.models s.evidence s.types s.symbols alias f args
        discard <| s.capture r.parent
        let binder : PlanBinder := ⟨.callResult path alias f.ret,domain⟩
        let consumed ← (← args.mapM entryOperand).foldlM (consumeOperand p) s
        let state := (consumed.enter binder).assign r.parent none
        let state := {state with
          pending := (alias,r)::state.pending
          readable := alias::state.readable
          locals := {name := alias,ty := f.ret,value := some (.bound 0)}::state.locals}
        let next ← match early with
          | some fact => do
            let b : PlanBinder := ⟨.callGuarantee path,fact⟩
            pure (.intro b (← after (state.enter b) (shift 2 post)))
          | none => after state (shift 1 post)
        let cont := Plan.intro binder next
        if let some premise := required then
          unless control do throw "typed call requirements need a control proof plan"
          return before (.split (.goal premise) cont)
        return before cont
    let (code,s) ← match heldCall? code with
      | none => pure (code,s)
      | some (name,call) => do
        let ty ← sharedResultType p s.types name call
        pure (.assign (.loc name) call,
          {s with sharedHolds := name::s.sharedHolds, locals := {name,ty,value := none}::s.locals})
    let next ← match code with
      | .skip | .tokenStep _ => after s post
      | .var x ty => do
        discard <| modelType p s.models ty
        if (s.locals.find? (·.name == x)).isSome then throw "proof-site plan: duplicate local"
        after {s with locals := {name := x,ty,value := none} :: s.locals} post
      | .assign (.loc x) (.use o) => do
        if (s.locals.find? (·.name == x)).isNone then throw "proof-site plan: undeclared destination"
        let captured ← value s.symbols o p s.models s.types
        let consumed ← consumeOperand p s o
        after (consumed.assign x (some captured)) post
      | .assign (.loc x) (.construct ty fields) => do
        if (s.locals.find? (·.name == x)).isNone then throw "proof-site plan: undeclared constructor destination"
        let captured ← runtimeConstruct p s.models s.types s.symbols ty fields
        let consumed ← fields.foldlM (fun state (_,operand) => consumeOperand p state operand) s
        after (consumed.assign x (some captured)) post
      | .assign (.loc x) (.variant ty name arguments) => do
        if (s.locals.find? (·.name == x)).isNone then throw "proof-site plan: undeclared enum destination"
        let captured ← runtimeVariant p s.models s.types s.symbols ty name arguments
        let consumed ← arguments.foldlM (consumeOperand p) s
        after (consumed.assign x (some captured)) post
      | .assign (.loc x) (.prim op a b) => do
        unless s.types.lookup x == some .bool do throw "proof-site plan: comparison destination is not bool"
        let ty ← operandType s.types a p s.models
        unless ty == (← operandType s.types b p s.models) do throw "proof-site plan: comparison operand types differ"
        let (left,edit) ← RecordEdit.observeOperand edit a read
        let (right,edit) ← RecordEdit.observeOperand edit b read
        let consumed ← consumeObserved edit p (← consumeObserved edit p s a) b
        let result : PlanBinder := {origin := .comparisonResult path x,domain := c "Bool"}
        let first := (consumed.enter result).assign x (some (.bound 0))
        let fact : PlanBinder := {
          origin := .comparisonFacts path
          domain := ← comparisonFacts op ty (shift 1 left) (shift 1 right) (.bound 0)}
        let next ← after (first.enter fact) (shift 2 post) (edit.map (RecordEdit.OpenRecord.underBinders 2))
        pure (.intro result (.intro fact next))
      | .assign (.loc x) call => do
        if (s.locals.find? (·.name == x)).isNone then throw "proof-site plan: undeclared destination"
        let (callee,args) ← callee p call
        unless representedSignature callee do
          throw "proof-site plan: this call signature is not represented"
        let outputs ← callOutputs p s.models callee args x
        let operands ← args.mapM entryOperand
        let arguments ← operands.mapM (fun o => value s.symbols o p s.models s.types)
        let consumed ← operands.foldlM (consumeOperand p) s
        let binders := outputs.zipIdx.map fun (out,i) => ({
          origin := if i+1 == outputs.length then .callResult path out.place out.ty else .callFinal path out.place out.ty
          domain := out.domain} : PlanBinder)
        let next := (outputs.zip binders).foldl (fun state (out,binder) =>
          (state.enter binder).assign out.place (some (.bound 0))) consumed
        match callee.typedPostcondition with
        | none => pure (binders.foldr Plan.intro (← after next (shift outputs.length post)))
        | some contract =>
          let fact : PlanBinder := {
            origin := .callGuarantee path
            domain := ← callGuarantee p context s.models s.evidence contract arguments outputs.length}
          let tail ← after (next.enter fact) (shift (outputs.length+1) post)
          let continuation := binders.foldr Plan.intro (.intro fact tail)
          match ← requirementAt p context s.models s.evidence contract arguments with
          | some required =>
            unless control do throw "typed call requirements need a conjunction in the proof plan"
            pure (.split (.goal required) continuation)
          | none => pure continuation
      | .drop (.loc x) | .drop (.field x _) => do
        if (s.locals.find? (·.name == x)).isNone then throw "proof-site plan: undeclared disposed local"
        after (s.assign x none) post
      | .hold alias mode place => do
        let parent ← holdParent mode place
        if (s.types.lookup alias).isSome then throw "proof-site plan: duplicate hold"
        unless s.readable.contains parent do throw "proof-site plan: the hold parent is unavailable"
        let current ← value s.symbols (.copy place) p s.models s.types
        let ty ← operandType s.types (.copy place) p s.models
        let next := if mode == .mut then
          {s.assign parent none with exclusiveParents := (alias,parent)::s.exclusiveParents}
          else {s with sharedHolds := alias::s.sharedHolds}
        after {next with
          locals := {name := alias, ty, value := some current}::next.locals
          readable := alias::next.readable} post
      | .release x => do
        if let some r := s.pending.lookup x then
          let some ty := s.types.lookup r.parent | throw "typed release: missing parent"
          let fresh : PlanBinder := ⟨.callFinal path r.parent ty, ← modelType p s.models ty⟩
          let fact : PlanBinder := ⟨.callGuarantee path, r.fact (← s.capture x)⟩
          let state := ((s.enter fresh).assign r.parent (some (.bound 0))).enter fact
          let state := {state with
            pending := state.pending.filter (·.1 != x)
            readable := state.readable.erase x, locals := state.locals.filter (·.name != x)}
          return before (.intro fresh (.intro fact (← after state (shift 2 post))))
        if let some (parent,ty,tag) := s.exclusivePayloads.lookup x then
          let restored ← RuntimeModel.variantValue p s.models ty tag [← s.capture x]
          let next := s.assign parent (some restored)
          after {next with
            exclusivePayloads := next.exclusivePayloads.filter (·.1 != x)
            locals := next.locals.filter (·.name != x), readable := next.readable.erase x} post
        else if let some parent := s.exclusiveParents.lookup x then
          let next := s.assign parent (some (← s.capture x))
          after {next with
            exclusiveParents := next.exclusiveParents.filter (fun b => b.1 != x)
            locals := next.locals.filter (·.name != x)
            readable := next.readable.erase x} post
        else
          unless s.sharedHolds.contains x do throw "typed release requires an active hold"
          after {s with sharedHolds := s.sharedHolds.erase x, locals := s.locals.filter (·.name != x), readable := s.readable.erase x} post
      | .end_ x => after {s with sharedHolds := s.sharedHolds.erase x, locals := s.locals.filter (·.name != x),readable := s.readable.filter (· != x)} post
      | .eliminateFalse => pure (.goal (.constant "False" []))
      | .returnPlace place [] =>
        pure (.goal (← placeGoal p s.models s.types s.symbols s.exclusivePayloads finalNames (s.entryInputs.map Prod.snd) post place))
      | .ret o [] => do
        discard <| consumeOperand p s o
        pure (.goal (← returnGoal p s.models s.types s.symbols finalNames (s.entryInputs.map Prod.snd) post o))
      | subject@(.caseE ..) | subject@(.casePlace ..) => do
        let some (operand,arms,access) := EnumBranch.observation subject | throw "typed match: missing case"
        unless control do throw "proof-site plan: source branch, join and loop scopes are not represented"
        let ty ← operandType s.types operand p s.models
        if access.isSome || ty != .bool then
          let value ← value s.symbols operand p s.models s.types
          let branches ← EnumBranch.derive p s.models ty value arms access true
          let plans ← branches.mapM fun branch => do
            let consumed ← consumeOperand p s (EnumBranch.branchOperand subject operand branch.names)
            unless branch.names.all (fun name => (s.types.lookup name).isNone) do
              throw "proof-control plan: payload binding shadows an existing place"
            let mut state := if access == some .shareBound then {consumed with sharedHolds := branch.names ++ consumed.sharedHolds} else consumed
            if let some (alias,parent) ← unaryPayloadParent subject branch.names then
              state := {state.assign parent none with exclusivePayloads := (alias,(parent,ty,branch.tag))::state.exclusivePayloads}
            let mut binders := []
            for ((ty,domain),i) in (branch.types.zip branch.domains).zipIdx do
              let name := branch.names[i]?
              let binder : PlanBinder := {origin := .enumPayload path branch.tag name ty,domain}
              state := state.enter binder
              if let some name := name then
                state := {state with
                  locals := {name,ty,value := some (.bound 0)} :: state.locals
                  readable := name :: state.readable}
              binders := binders ++ [binder]
            let guard : PlanBinder := {origin := .enumGuard path branch.tag,domain := branch.equation}
            state := state.enter guard
            let result ← planBody finalNames control p context state (shift (branch.domains.length+1) post)
              ((path ++ [.arm branch.tag],some branch.body) :: rest)
            return (binders ++ [guard]).foldr Plan.intro result
          pure <| plans.foldr (fun plan rest => if let some rest := rest then some (.split plan rest) else some plan) none
            |>.getD (.goal (c "True"))
        else
          let (yes,no) ← match arms with
            | .cons "true" [] a (.cons "false" [] b .nil) => pure (a,b)
            | .cons "false" [] b (.cons "true" [] a .nil) => pure (a,b)
            | _ => throw "proof-control plan: Boolean branches must be complete"
          let (test,edit) ← RecordEdit.observeOperand edit operand (fun op => value s.symbols op p s.models s.types)
          let consumed ← consumeObserved edit p s operand
          let branch (tag : Bool) (code : Stmt) := do
            let binder : PlanBinder := {
              origin := .branchGuard path tag
              domain := eqBool test (c (if tag then "Bool.true" else "Bool.false"))}
            let name := if tag then "true" else "false"
            let branchPlan ← planBody finalNames control p context (consumed.enter binder) (shift 1 post)
              ((path ++ [.arm name],some code) :: rest) (edit.map (RecordEdit.OpenRecord.underBinders 1))
            return Plan.intro binder branchPlan
          pure (.split (← branch true yes) (← branch false no))
      | .loop .. | .brk .. | .cont .. =>
        throw "proof-control plan: loop certificates are not represented"
      | _ => throw "proof-site plan: this runtime statement is not represented"
    return before next

/-- Read-only, opt-in metadata for source proof production. It never adds a
premise or changes the core's acceptance path; erased plans must equal the
ordinary independently derived obligation exactly. Source lexical scopes,
visibility and captured logical bindings are separate frontend metadata. -/
def obligationPlan (functions : List FnDecl) (f : FnDecl) (post : Proverb.TypedPostcondition)
    (parameters : List TypeParameter := []) (genericFns : List GenericFnDecl := [])
    (program : Program := {}) (bounds : List TraitApplication := [])
    (control : Bool := false) : Except String ObligationPlan := do
  let p := {program with fns := functions,genericFns}
  let (scope,domains,_) ← contractScope p f parameters bounds
  let names := parameters.map (fun p => BinderOrigin.model p.name) ++
    scope.evidence.map (fun (a,_) => BinderOrigin.logicalEvidence a) ++
    f.params.map (fun p => BinderOrigin.parameter p.name p.ty)
  let allDomains := scope.domains ++ domains
  unless names.length == allDomains.length do throw "proof-site plan: entry telescope provenance mismatch"
  let telescope := (names.zip allDomains).map fun (origin,domain) => ({origin,domain} : PlanBinder)
  let locals := f.params.zipIdx.map fun (p,i) =>
    ({name := p.name,ty := p.ty,value := some (.bound (f.params.length-1-i))} : LocalModel)
  let s : PointState := {
    tokenReturns := f.tokenContract.isSome
    telescope
    models := shiftModels f.params.length scope.models
    evidence := shiftEvidence f.params.length scope.evidence
    entryInputs := locals.map (fun l => (l.name,l.value.get!))
    locals
    readable := f.params.map (·.name)}
  let condition ← applyEvidence p {parameters,bounds} s.models s.evidence post post.condition
  let some code := f.body | throw "proof-site plan: a checked body is required"
  let (s,condition) := match ← entryRangePremise p s.models f post with
    | none => (s,condition)
    | some domain => (s.enter {origin := .entryRanges,domain},shift 1 condition)
  let required ← requirementAt p {parameters,bounds} s.models s.evidence post (s.entryInputs.map Prod.snd)
  let result ← match required with
    | some premiseType => do
      let premise : PlanBinder := {
        origin := .entryRequirement
        domain := premiseType}
      let inner ← planBody ((finalParameters f).map (·.name)) control p {parameters,bounds} (s.enter premise) (shift 1 condition) [([],some code)]
      pure (.intro premise inner)
    | none => planBody ((finalParameters f).map (·.name)) control p {parameters,bounds} s condition [([],some code)]
  let result := s.telescope.foldr Plan.intro result
  let (conditionType,goal) ← obligation functions f post parameters genericFns program bounds
  unless result.erase == goal do throw "proof-site plan: metadata changed the ordinary obligation"
  return {conditionType,plan := result}

end Proverb.TypedPostcondition
