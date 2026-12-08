import Proverb.LogicalWitness
import Proverb.GenericDeclarations

/-! Typed primitive token steps. For this fragment the bindings stay local to
the typed resource context. Passing a token moves or borrows the existing
contribution under the checked signature. The resource ledger justifies issuing a fresh location
and validating a held contribution. Neither step has a runtime action. -/
namespace Proverb.TokenSteps

private structure Owned where
  ty : TokenType
  depth : Nat
  mode : Mode := .val

private def Owned.borrowed (owned : Owned) : Bool :=
  owned.mode != .val

private structure Field where
  declared : TokenType
  held : Option Owned := none

private structure PermissionInstance where
  head : Ty
  indices : List ProofKernel.Term
  values : List ProofKernel.Term
  depth : Nat

private structure Record where
  fields : List (String × Field)
  depth : Nat
  region : Nat
  packed : Bool := false
  linear : Bool := false
  mode : Mode := .val
  permission : Option PermissionInstance := none

private structure RecordLoan where
  record : String
  field : String
  mode : Mode
  region : Nat

private structure State where
  tokens : List (String × Owned) := []
  records : List (String × Record) := []
  loans : List (String × RecordLoan) := []
  region : Nat := 0
  names : List String := []
  domains : List ProofKernel.Term := []
  inputDepth : Nat := 0
  indexValues : List (String × Nat) := []
  recordResultIndices : List (String × ProofKernel.Term) := []
  captures : List (String × Nat) := []
  certified : Bool := false

private def declare (s : State) (names : List String) : Except String State := do
  let names := names ++ s.names
  unless names.eraseDups.length == names.length do throw "token step result name is already bound"
  return {s with names}

private def typeIn (s : State) (owned : Owned) : TokenType :=
  let lift := LogicalWitness.liftTerm (s.domains.length - owned.depth)
  {owned.ty with location := lift owned.ty.location, contribution := lift owned.ty.contribution}

private def bindToken (s : State) (token : String) (ty : TokenType) (mode : Mode := .val) : State :=
  {s with tokens := (token, {ty, depth := s.domains.length, mode}) :: s.tokens}

private def indexResult (scope : Generics.Scope) (s : State) (name : String) : State :=
  if scope.bounds.any fun bound => bound.indices.contains (.var name) then s
  else {s with indexValues := (name,s.domains.length) :: s.indexValues}

private def prove (env : Lean.Environment) (p : Program) (domains : List ProofKernel.Term)
    (term goal : ProofKernel.Term) : Except String Unit :=
  ProofKernel.check env {
    definitions := p.logicalDefinitions
    term := domains.foldr .lam term
    type := domains.foldr .pi goal }

private def equality (env : Lean.Environment) (p : Program)
    (domains : List ProofKernel.Term) (ty a b : ProofKernel.Term)
    (evidence : Option ProofKernel.Term := none) (level := 1) : Except String Unit :=
  let eq := [ty,a,b].foldl ProofKernel.Term.app (.constant "Eq" [level])
  let refl := [ty,a].foldl ProofKernel.Term.app (.constant "Eq.refl" [level])
  prove env p domains (evidence.getD refl) eq

private def closed (depth : Nat) : ProofKernel.Term → Bool
  | .bound index => index < depth
  | .app fn arg => closed depth fn && closed depth arg
  | .pi domain body | .lam domain body => closed depth domain && closed (depth + 1) body
  | .letE domain value body =>
    closed depth domain && closed depth value && closed (depth + 1) body
  | _ => true

private def appliedFamily (witnessCount : Nat) (s : State)
    (family : TokenFamily) : Except String ProofKernel.Term := do
  unless closed 0 family.predicate do throw "resource export family must be closed"
  let indices := (List.range witnessCount).reverse
  let witnesses := indices.map fun i => ProofKernel.Term.bound (s.domains.length + i)
  let captures ← family.captures.mapM fun name => do
    let some position := s.captures.lookup name | throw "resource proof needs a recorded snapshot"
    pure (ProofKernel.Term.bound (s.domains.length - position - 1))
  return (witnesses ++ captures).foldl ProofKernel.Term.app family.predicate

private def appliedPredicate (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (proof : TokenProof) : Except String ProofKernel.Term := do
  let witnesses ← LogicalWitness.scope p scope.parameters scope.bounds
  let applied ← appliedFamily witnesses.domains.length s proof
  prove env p (witnesses.domains ++ s.domains) applied (.sort 0)
  return applied

private def checkExport (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (domains : List ProofKernel.Term) (required : ProofKernel.Term)
    (exported : Option TokenProof) : Except String Unit := do
  if let some proof := exported then
    let applied ← appliedPredicate env p scope s proof
    (equality env p domains (.sort 0) required applied).mapError fun _ =>
      "exported token proof does not match the current contribution"

private def checkInput (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (domains : List ProofKernel.Term) (required : ProofKernel.Term)
    (input : TokenInput) : Except String Unit := do
  match input with
  | .term proof => prove env p domains proof required
  | .required _ predicate =>
    unless s.certified do throw "resource proof requirement needs a checked runtime certificate"
    let applied ← appliedPredicate env p scope s predicate
    (equality env p domains (.sort 0) required applied).mapError fun _ =>
      "runtime resource proof does not match the ledger requirement"

private def validate (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (token proof : String) (exported : Option TokenProof) : Except String State := do
  let some owned := s.tokens.lookup token | throw "Validate needs a live resource token"
  let s ← declare s [proof]
  let current := typeIn s owned
  let (domains, required) ← LogicalWitness.createRequirement p scope s.domains current.carrier current.contribution
  checkExport env p scope s domains required exported
  return {s with domains := s.domains ++ [required]}

private def checkType (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (ty : TokenType) : Except String Unit := do
  let (domains,model,loc) ← LogicalWitness.tokenDomains p scope s.domains ty.carrier
  prove env p domains ty.location loc
  prove env p domains ty.contribution model

private def sameLocation (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (a b : TokenType) : Except String Unit := do
  unless a.carrier == b.carrier do throw "primitive token carriers differ"
  unless a.location == b.location do
    let (domains,_,loc) ← LogicalWitness.tokenDomains p scope s.domains a.carrier
    equality env p domains loc a.location b.location

private def matchType (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (actual expected : TokenType) (proofs : TokenEquality := {}) : Except String Unit := do
  unless actual.carrier == expected.carrier do throw "primitive token carriers differ"
  if actual.location != expected.location || actual.contribution != expected.contribution ||
      proofs.location.isSome || proofs.contribution.isSome then
    let (domains,model,loc) ← LogicalWitness.tokenDomains p scope s.domains actual.carrier
    if actual.location != expected.location || proofs.location.isSome then
      equality env p domains loc actual.location expected.location proofs.location
    if actual.contribution != expected.contribution || proofs.contribution.isSome then
      equality env p domains model actual.contribution expected.contribution proofs.contribution

private def recordAt (s : State) (name : String) : Except String Record := do
  let some record := s.records.lookup name | throw "unknown token record"
  unless s.region == record.region do throw "token record operations cannot cross a control-flow region"
  pure record

private def updateRecord (s : State) (name : String) (record : Record) : State :=
  {s with records := s.records.map fun (n,r) => (n, if n == name then record else r)}

private def requireUnborrowed (s : State) (name : String) : Except String Unit := do
  if s.loans.any (fun (_, loan) => loan.record == name) then
    throw "cannot change a token record with an active field loan"

private def requireReleased (s : State) (region : Nat) : Except String Unit := do
  if s.loans.any (fun (_, loan) => loan.region >= region) then
    throw "token record loan must end before leaving its control-flow region"

private def Record.ownsLinearValue (record : Record) : Bool :=
  record.linear && (record.packed || record.fields.any (fun (_, field) => field.held.isSome))

private def requireConsumed (s : State) (region : Nat) : Except String Unit := do
  requireReleased s region
  if s.records.any (fun (_, record) => record.region >= region && record.ownsLinearValue) then
    throw "a linear token record must be consumed before leaving its control-flow region"

private def declareRecord (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (name : String) (fields : List (String × TokenType)) (linear : Bool) :
    Except String State := do
  unless !fields.isEmpty && (fields.map Prod.fst).eraseDups.length == fields.length do
    throw "token record needs distinct fields"
  let s ← declare s [name]
  for (_,ty) in fields do checkType env p scope s ty
  let fields := fields.map fun (field,ty) => (field, {declared := ty : Field})
  return {s with records :=
    (name, {fields, depth := s.domains.length, region := s.region, linear}) :: s.records}

private def borrowField (s : State) (name fieldName destination : String) (mode : Mode) :
    Except String State := do
  let some record := s.records.lookup name | throw "unknown token record"
  unless record.packed do throw "borrow needs a packed token record"
  if record.mode == .shr && mode != .shr then throw "a shared permission only lends shared fields"
  let some field := record.fields.lookup fieldName | throw "unknown token field"
  let some held := field.held | throw "borrow needs an occupied token field"
  if s.loans.any (fun (_, loan) => loan.record == name && loan.field == fieldName &&
      (mode == .mut || loan.mode == .mut)) then
    throw "token field already has an overlapping loan"
  let s ← declare s [destination]
  let s := bindToken s destination (typeIn s held) mode
  return {s with loans := (destination, {record := name, field := fieldName, mode, region := s.region}) :: s.loans}

private def recordStep (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) : TokenRecordStep → Except String State
  | .declare name fields => declareRecord env p scope s name fields false
  | .declareLinear name fields => declareRecord env p scope s name fields true
  | .end_ name => do
    if (s.records.lookup name).any Record.ownsLinearValue then
      throw "a linear token record must be consumed before leaving its control-flow region"
    return s
  | .put name fieldName source => do
    let record ← recordAt s name
    if record.packed then throw "put needs an open token record"
    let some field := record.fields.lookup fieldName | throw "unknown token field"
    if field.held.isSome then throw "put needs an empty token field"
    let some held := s.tokens.lookup source | throw "put needs a live resource token"
    if held.borrowed then throw "put cannot consume a borrowed token"
    let fields := record.fields.map fun (n,f) => (n, if n == fieldName then {f with held := some held} else f)
    let s := {s with tokens := s.tokens.filter (·.1 != source)}
    return updateRecord s name {record with fields}
  | .take name fieldName destination => do
    let record ← recordAt s name
    if record.packed then throw "take needs an open token record"
    let some field := record.fields.lookup fieldName | throw "unknown token field"
    let some held := field.held | throw "take needs an occupied token field"
    let s ← declare s [destination]
    let fields := record.fields.map fun (n,f) => (n, if n == fieldName then {f with held := none} else f)
    return updateRecord (bindToken s destination (typeIn s held)) name {record with fields}
  | .pack name proofs => do
    let record ← recordAt s name
    if record.packed then throw "pack needs an open token record"
    unless (proofs.map Prod.fst).eraseDups.length == proofs.length &&
        proofs.all (fun (n,_) => (record.fields.lookup n).isSome) do
      throw "pack proof names must identify distinct token fields"
    let nextFields ← record.fields.mapM fun (fieldName,field) => do
      let some held := field.held | throw "pack needs every token field to be occupied"
      let expected := typeIn s {ty := field.declared, depth := record.depth}
      matchType env p scope s (typeIn s held) expected ((proofs.lookup fieldName).getD {})
      return (fieldName, {field with held := some {ty := expected, depth := s.domains.length}})
    return updateRecord s name {record with fields := nextFields, packed := true}
  | .unpack name => do
    let record ← recordAt s name
    unless record.packed do throw "unpack needs a packed token record"
    if record.mode != .val then throw "cannot unpack a borrowed permission"
    requireUnborrowed s name
    return updateRecord s name {record with packed := false,permission := none}
  | .move source destination => do
    let record ← recordAt s source
    unless record.packed do throw "move needs a packed token record"
    if record.mode != .val then throw "cannot move a borrowed permission"
    requireUnborrowed s source
    let s ← declare s [destination]
    return {s with records := (destination, record) :: s.records.filter (·.1 != source)}
  | .borrow name fieldName destination => borrowField s name fieldName destination .shr
  | .borrowMut name fieldName destination => borrowField s name fieldName destination .mut
  | .packAs .. | .borrowAs .. => throw "a typed record operation needs its checked declaration"
  | .release name => do
    unless (s.loans.lookup name).isSome do throw "release needs a live token record loan"
    unless (s.tokens.lookup name).isSome do throw "release needs a live token record loan"
    return {s with loans := s.loans.filter (·.1 != name), tokens := s.tokens.filter (·.1 != name)}

private def validateTwo (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (first second : String) (distinct : TokenInput) (proof : String)
    (exported : Option TokenProof) : Except String State := do
  let some a := s.tokens.lookup first | throw "Validate-two needs two live resource tokens"
  let some b := s.tokens.lookup second | throw "Validate-two needs two live resource tokens"
  let a := typeIn s a
  let b := typeIn s b
  (sameLocation env p scope s a b).mapError fun _ => "Validate-two needs tokens of the same location"
  let (domains, required, conclusion) ←
    LogicalWitness.borrowedValidation p scope s.domains a.carrier a.contribution b.contribution
  checkInput env p scope s domains required distinct
  let s ← declare s [proof]
  checkExport env p scope s domains conclusion exported
  return {s with domains := s.domains ++ [conclusion]}

private def substitute (args : List ProofKernel.Term) (ty : TokenType) : Except String TokenType := do
  return {ty with
    location := ← RuntimeModel.substitute args ty.location
    contribution := ← RuntimeModel.substitute args ty.contribution}

private def resultImages (args : List ProofKernel.Term) (count : Nat) : List ProofKernel.Term :=
  args.map (LogicalWitness.liftTerm count) ++ (List.range count).reverse.map .bound

private def witnessImages (p : Program) (callerScope calleeScope : Generics.Scope)
    (types : Generics.Types) (indices : Generics.Indices) : Except String (List ProofKernel.Term) := do
  let caller ← LogicalWitness.scope p callerScope.parameters callerScope.bounds
  let callee ← LogicalWitness.scope p calleeScope.parameters calleeScope.bounds
  let models ← calleeScope.parameters.mapM fun parameter => do
    let some ty := types.lookup parameter.name | throw "missing type argument for resource signature"
    LogicalWitness.modelUsing caller.models (← Generics.normalize p callerScope ty) p
  let witnesses ← callee.evidence.mapM fun (bound,_) =>
    LogicalWitness.selected p callerScope caller.models caller.evidence
      (Generics.substApplication types indices bound)
  return models ++ witnesses

private def memberContractShape (p : Program) (scope : Generics.Scope) (types : Generics.Types)
    (indices : Generics.Indices) (witnesses : List ProofKernel.Term)
    (contract : TokenContract) : Except String TokenContract := do
  unless !contract.hasRecordInputs && contract.recordGives.isEmpty && contract.postRecordDomains.isEmpty do
    throw "record ports on trait members are unsupported"
  let term locals := RuntimeModel.substitute (resultImages witnesses locals)
  let token locals (ty : TokenType) : Except String TokenType := do
    return {
      carrier := ← Generics.normalize p scope (Generics.subst types indices ty.carrier)
      location := ← term locals ty.location
      contribution := ← term locals ty.contribution }
  let inputs := contract.domains.length
  let domains ← contract.domains.zipIdx.mapM fun (ty, index) => term index ty
  let needs ← contract.needs.mapM fun param => do
    return {param with ty := ← token inputs param.ty}
  let results ← contract.results.zipIdx.mapM fun (ty, index) => term (inputs + index) ty
  let gives ← contract.gives.mapM (token (inputs + results.length))
  return {domains, needs, results, gives}

private def tokenInputShape (input : TokenParam) : Mode × TokenType :=
  (input.mode, input.ty)

private def indexValue (s : State) : Term → Except String ProofKernel.Term
  | .var name => do
    if let some value := s.recordResultIndices.lookup name then return value
    let some position := s.indexValues.lookup name
      | throw "typed resource trait index needs a live logical value"
    pure (.bound (s.domains.length - position - 1))
  | _ => throw "typed resource trait index needs a live logical binder"

private structure AppliedPermission where
  head : Ty
  declaration : GenericPermissionDecl
  layout : PermissionRecordLayout
  types : Generics.Types
  keys : Generics.Indices
  arguments : List (ProofKernel.Term × ProofKernel.Term)
  images : List ProofKernel.Term
  domains : List ProofKernel.Term

private def permissionApplication (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (permission : Ty) : Except String AppliedPermission := do
  Generics.wellFormed p scope permission
  let .apply name ordinary keys ← Generics.normalize p scope permission
    | throw "a record operation requires a nominal permission application"
  let some declaration := p.genericPermissions.find? (·.name == name)
    | throw "a record operation requires a declared nominal permission"
  let some layout := declaration.layout | throw "the permission has no checked record layout"
  let types := (declaration.parameters.map (·.name)).zip ordinary
  let indices := declaration.indices.zip keys
  let witnesses ← witnessImages p scope
    {parameters := declaration.parameters,bounds := declaration.bounds} types indices
  let mut images := witnesses.map (LogicalWitness.liftTerm s.domains.length)
  let caller ← LogicalWitness.scope p scope.parameters scope.bounds
  let domains := caller.domains ++ s.domains
  let mut arguments := []
  for (domain,key) in layout.indices.zip keys do
    let expected ← RuntimeModel.substitute images domain
    let value ← indexValue s key
    prove env p domains value expected
    images := images ++ [value]
    arguments := arguments ++ [(expected,value)]
  return {
    head := .apply name ordinary []
    declaration, layout, types
    keys := indices
    arguments, images, domains }

private def packPermission (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (name : String) (permission : Ty) (values : List ProofKernel.Term)
    (proofs : List (String × TokenEquality)) :
    Except String State := do
  let application ← permissionApplication env p scope s permission
  let s ← recordStep env p scope s (.pack name proofs)
  let record ← recordAt s name
  unless record.fields.map Prod.fst == application.layout.fields.map Prod.fst do
    throw "packed permission fields do not match its declaration"
  unless values.length == application.layout.values.length do
    throw "packed permission has the wrong number of logical fields"
  let mut images := application.images
  for ((_,domain),value) in application.layout.values.zip values do
    let expected ← RuntimeModel.substitute images domain
    prove env p application.domains value expected
    images := images ++ [value]
  for ((_,field),(_,schema)) in record.fields.zip application.layout.fields do
    let some held := field.held | throw "pack needs every token field to be occupied"
    let expected ← substitute images schema
    let carrier ← Generics.normalize p scope (Generics.subst application.types application.keys expected.carrier)
    matchType env p scope s (typeIn s held) {expected with carrier}
  let identity : PermissionInstance := {
    head := application.head,indices := application.arguments.map Prod.snd,values,depth := s.domains.length}
  return updateRecord s name {record with
    permission := some identity,linear := record.linear || !application.declaration.discard}

private def resultSort (term : ProofKernel.Term) (binders : Nat) : Except String Nat :=
  match binders,term with
  | 0,.sort level => pure level
  | n+1,.pi _ body => resultSort body n
  | _,_ => throw "a permission index must have a checked logical type"

private def matchPermission (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (actual : PermissionInstance) (expected : Ty) : Except String Unit := do
  let application ← permissionApplication env p scope s expected
  unless actual.head == application.head do throw "borrowed permission has a different nominal type"
  let lift := LogicalWitness.liftTerm (s.domains.length - actual.depth)
  for (given,(domain,want)) in actual.indices.zip application.arguments do
    let given := lift given
    unless given == want do
      let level ← resultSort
        (← ProofKernel.infer env p.logicalDefinitions (application.domains.foldr .lam domain))
        application.domains.length
      equality env p application.domains domain given want none level

private def borrowPermission (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (name : String) (expected : Ty) (field destination : String) (mode : Mode) :
    Except String State := do
  unless mode == .shr || mode == .mut do throw "a field loan must borrow the permission"
  let some record := s.records.lookup name | throw "unknown token record"
  let some actual := record.permission | throw "typed borrow needs a packed nominal permission"
  matchPermission env p scope s actual expected
  borrowField s name field destination mode

private def permissionValues (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (name : String) (expected : Ty) (mode : Mode) : Except String (List ProofKernel.Term) := do
  let some record := s.records.lookup name | throw "unknown permission record argument"
  let some actual := record.permission | throw "a record port needs a packed nominal permission"
  matchPermission env p scope s actual expected
  if mode == .val then
    if record.mode != .val then throw "cannot transfer a borrowed permission"
    requireUnborrowed s name
  else if mode == .mut then
    if record.mode == .shr then throw "cannot borrow a shared permission exclusively"
    requireUnborrowed s name
  else if s.loans.any fun (_,loan) => loan.record == name && loan.mode == .mut then
    throw "cannot share a permission with an exclusive field loan"
  return actual.values.map (LogicalWitness.liftTerm (s.domains.length - actual.depth))

private def seedPermission (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (name : String) (permission : Ty) (mode : Mode) : Except String State := do
  let application ← permissionApplication env p scope s permission
  let s ← declare s [name]
  let mut s := s
  let witness ← LogicalWitness.scope p scope.parameters scope.bounds
  for ((_,type),count) in application.layout.values.zipIdx do
    let type ← RuntimeModel.substitute (resultImages application.images count) type
    prove env p (witness.domains ++ s.domains) (.lam type (.constant "True.intro" []))
      (.pi type (.constant "True" []))
    s := {s with domains := s.domains ++ [type]}
  let count := application.layout.values.length
  let images := resultImages application.images count
  let depth := s.domains.length
  let fields ← application.layout.fields.mapM fun (field,schema) => do
    let ty ← substitute images schema
    let carrier ← Generics.normalize p scope (Generics.subst application.types application.keys ty.carrier)
    let ty := {ty with carrier}
    checkType env p scope s ty
    pure (field,{declared := ty,held := some {ty,depth,mode} : Field})
  let permission : PermissionInstance := {
    head := application.head
    indices := application.arguments.map (LogicalWitness.liftTerm count ∘ Prod.snd)
    values := (List.range count).reverse.map .bound,depth}
  return {s with records := (name,{
    fields,depth,region := s.region,packed := true,mode,
    linear := mode == .val && !application.declaration.discard,
    permission := some permission}) :: s.records}

private def callArgument : LArg → String × Mode
  | .own name => (name, .val)
  | .shr name => (name, .shr)
  | .mut name => (name, .mut)

private def resultIndices (contract : TokenContract) (values : List α) :
    Except String (List (String × α)) := do
  let names := contract.recordResultIndices.map Prod.fst ++ contract.indexInputs
  let positions := contract.recordResultIndices.map Prod.snd
  unless names.eraseDups.length == names.length && positions.eraseDups.length == positions.length do
    throw "logical result index declarations must be distinct"
  contract.recordResultIndices.mapM fun (name,position) => do
    let some value := values[position]? | throw "logical result index needs a declared result"
    return (name,value)

private def call (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (contract : TokenContract) (types : Generics.Types) (indices : Generics.Indices)
    (witnessArguments : List ProofKernel.Term)
    (args : List ProofKernel.Term) (tokens : List LArg) (results : List String) : Except String State := do
  unless args.length == contract.domains.length + contract.postRecordDomains.length &&
      tokens.length == contract.needs.length + contract.sharedRecords.length +
        contract.ownedRecords.length + contract.mutableRecords.length &&
      results.length == contract.results.length + contract.gives.length + contract.recordGives.length do
    throw "typed resource call has the wrong arity"
  let instantiate := fun images (ty : TokenType) => do
    let ty ← substitute images ty
    if types.isEmpty && indices.isEmpty then pure ty else
      return {ty with carrier := ← Generics.normalize p scope (Generics.subst types indices ty.carrier)}
  let witnessScope ← LogicalWitness.scope p scope.parameters scope.bounds
  let domains := witnessScope.domains ++ s.domains
  let mut images := witnessArguments
  for (argument,domain) in args.zip contract.domains do
    prove env p domains argument (← RuntimeModel.substitute images domain)
    images := images ++ [argument]
  let records := (contract.sharedRecords.map (·,Mode.shr)) ++
    (contract.ownedRecords.map (·,Mode.val)) ++ (contract.mutableRecords.map (·,Mode.mut))
  let mut supplied : List (String × Mode) := []
  for (((_,ty),expectedMode),argument) in records.zip (tokens.drop contract.needs.length) do
    let (name,mode) := callArgument argument
    unless mode == expectedMode do throw "permission record argument has the wrong mode"
    if supplied.any (fun (previous, held) => previous == name && (mode != .shr || held != .shr)) then
      throw "typed resource call has overlapping permission records"
    let permission := Generics.subst types indices ty
    let values ← permissionValues env p scope s name permission mode
    images := images ++ values
    supplied := (name,mode) :: supplied
  for (argument,domain) in (args.drop contract.domains.length).zip contract.postRecordDomains do
    prove env p domains argument (← RuntimeModel.substitute images domain)
    images := images ++ [argument]
  let mut used : List (String × Mode) := []
  for (argument,param) in tokens.zip contract.needs do
    let (token,mode) := callArgument argument
    unless mode == param.mode do throw "typed resource call uses the wrong permission mode"
    let some binding := s.tokens.lookup token | throw "typed resource call needs a live token"
    if (mode == .val && binding.borrowed) || (mode == .mut && binding.mode == .shr) then
      throw "typed resource call does not have the requested loan mode"
    if used.any (fun (name, previous) => name == token && (mode != .shr || previous != .shr)) then
      throw "typed resource call has overlapping token arguments"
    matchType env p scope s (typeIn s binding) (← instantiate images param.ty)
    used := (token,mode) :: used
  let taken := (used.filter (·.2 == .val)).map Prod.fst
  let takenRecords := (supplied.filter (·.2 == .val)).map Prod.fst
  let tokenEnd := contract.results.length + contract.gives.length
  let mut out ← declare s (results.take tokenEnd)
  out := {out with
    tokens := out.tokens.filter fun (n,_) => !taken.contains n
    records := out.records.filter fun (n,_) => !takenRecords.contains n}
  for ((type,name),count) in (contract.results.zip results).zipIdx do
    let type ← RuntimeModel.substitute (resultImages images count) type
    out := {indexResult scope out name with domains := out.domains ++ [type]}
  let outputs := resultImages images contract.results.length
  for (name,ty) in (results.drop contract.results.length).zip contract.gives do
    out := bindToken out name (← instantiate outputs ty)
  let resultKeys ← resultIndices contract ((results.take contract.results.length).map Term.var)
  for (name,ty) in (results.drop tokenEnd).zip contract.recordGives do
    out ← seedPermission env p scope out name (Generics.subst types (resultKeys ++ indices) ty) .val
  return out

private def callInstance (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (runtime : Bool) (target : CallTarget) (args : List ProofKernel.Term) (tokens : List LArg)
    (results : List String) : Except String State := do
  let (contract, calleeScope, typeArguments, indices, indexArgs) ← match target with
    | .function name types indices => do
      let [callee] := p.genericFns.filter (·.definition.name == name)
        | throw "typed resource call needs a unique free function"
      if callee.definition.resourceStep == runtime then
        throw "a typed call must match the callee's execution kind"
      let some contract := callee.definition.tokenContract
        | throw "typed resource call needs a typed token signature"
      discard <| Generics.instantiate p scope callee types indices
      let indexArgs ← indices.mapM (indexValue s)
      pure (contract, Generics.memberScope {} callee, types,
        callee.definition.lparams.zip indices, indexArgs)
    | .member application name types _ => do
      let resolved ← Generics.resolveCall p scope target
      unless resolved.logical == !runtime && resolved.signature.resourceStep == !runtime do
        throw "a typed call must match the callee's execution kind"
      let some interface := p.traits.find? (·.name == application.name) | throw "unknown trait"
      let some member := interface.members.find? (·.definition.name == name) | throw "unknown member"
      let some contract := member.definition.tokenContract | throw "typed token member needs a contract"
      let calleeScope := Generics.memberScope (Generics.traitScope interface) member
      let indexArgs ← application.indices.mapM (indexValue s)
      pure (contract, calleeScope, application.receiver :: application.types ++ types,
        interface.indices.zip application.indices, indexArgs)
  let types := (calleeScope.parameters.map (·.name)).zip typeArguments
  let witnesses ← witnessImages p scope calleeScope types indices
  let witnessArguments := witnesses.map (LogicalWitness.liftTerm s.domains.length)
  call env p scope s contract types indices witnessArguments (indexArgs ++ args) tokens results

private def step (env : Option Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (operation : TokenStep) : Except String State := do
  let some env := env | throw "token steps require the proof kernel environment"
  match operation with
  | .snapshot _ ty =>
    -- Each read binds the snapshot of the place at that execution point.
    -- The ledger checks the continuation for an arbitrary snapshot of
    -- this type. The ownership checker verifies the read separately.
    return {s with domains := s.domains ++ [← RuntimeModel.scalarSnapshot ty]}
  | .captureSnapshot _ ty name =>
    let model ← RuntimeModel.scalarSnapshot ty
    let s ← declare s [name]
    return {s with
      domains := s.domains ++ [model]
      captures := (name,s.domains.length) :: s.captures}
  | .create carrier value validity location token =>
    let s ← declare s [location,token]
    let (domains, required, locType) ← LogicalWitness.createResult p scope s.domains carrier value
    checkInput env p scope s domains required validity
    return bindToken {indexResult scope s location with domains := s.domains ++ [locType]} token
      {carrier, location := .bound 0, contribution := LogicalWitness.liftTerm 1 value}
  | .split token left right first second =>
    let some owned := s.tokens.lookup token | throw "Split needs a live resource token"
    if owned.borrowed then throw "Split cannot consume a borrowed token"
    let current := typeIn s owned
    let (domains,model,joined) ← LogicalWitness.joinedContribution p scope s.domains current.carrier left right
    equality env p domains model current.contribution joined
    let s ← declare s [first,second]
    let s := {s with tokens := s.tokens.filter (·.1 != token)}
    return bindToken (bindToken s first {current with contribution := left}) second {current with contribution := right}
  | .join first second token =>
    if first == second then throw "Join needs two owned resource tokens"
    let some a := s.tokens.lookup first | throw "Join needs two owned resource tokens"
    let some b := s.tokens.lookup second | throw "Join needs two owned resource tokens"
    if a.borrowed || b.borrowed then throw "Join cannot consume a borrowed token"
    let a := typeIn s a
    let b := typeIn s b
    (sameLocation env p scope s a b).mapError fun _ => "Join needs tokens of the same location"
    let (_,_,joined) ← LogicalWitness.joinedContribution p scope s.domains a.carrier a.contribution b.contribution
    let s ← declare s [token]
    let s := {s with tokens := s.tokens.filter (fun (name,_) => name != first && name != second)}
    return bindToken s token {a with contribution := joined}
  | .transfer source indices destination =>
    let some owned := s.tokens.lookup source | throw "transfer needs a live resource token"
    if owned.borrowed then throw "transfer cannot consume a borrowed token"
    let current := typeIn s owned
    let next ← match indices with
      | none => pure current
      | some (location, contribution) => do
        let (domains, model, loc) ← LogicalWitness.tokenDomains p scope s.domains current.carrier
        equality env p domains loc current.location location.value location.equality
        equality env p domains model current.contribution contribution.value contribution.equality
        pure {current with location := location.value, contribution := contribution.value}
    let s ← declare s [destination]
    return bindToken {s with tokens := s.tokens.filter (·.1 != source)} destination next
  | .record (.packAs name permission values proofs) =>
    packPermission env p scope s name permission values proofs
  | .record (.borrowAs name permission field destination mode) =>
    borrowPermission env p scope s name permission field destination mode
  | .record operation => recordStep env p scope s operation
  | .validate token proof => validate env p scope s token proof none
  | .validateProof token proof predicate => validate env p scope s token proof (some predicate)
  | .exportProof name evidence predicate => do
    let required ← appliedPredicate env p scope s predicate
    let witnesses ← LogicalWitness.scope p scope.parameters scope.bounds
    (prove env p (witnesses.domains ++ s.domains) evidence required).mapError fun _ =>
      "exported resource evidence does not prove the requested proposition"
    declare s [name]
  | .exportValue name index domain => do
    unless index < s.domains.length do throw "exported resource value needs a live logical binder"
    let witnesses ← LogicalWitness.scope p scope.parameters scope.bounds
    let required ← appliedFamily witnesses.domains.length s domain
    (prove env p (witnesses.domains ++ s.domains) (.bound index) required).mapError fun _ =>
      "exported resource value does not have the requested type"
    let declared ← declare s [name]
    return {declared with captures := (name,s.domains.length - index - 1) :: s.captures}
  | .importProof _ name predicate => do
    unless s.certified do throw "a resource proof import needs a checked runtime certificate"
    let goal ← appliedPredicate env p scope s predicate
    let declared ← declare s [name]
    return {declared with domains := s.domains ++ [goal]}
  | .update token value frame result =>
    let some owned := s.tokens.lookup token | throw "Update needs a live resource token"
    if owned.borrowed then throw "Update cannot consume a borrowed token"
    let current := typeIn s owned
    let (domains, required) ← LogicalWitness.updateRequirement p scope s.domains current.carrier current.contribution value
    checkInput env p scope s domains required frame
    let s ← declare s [result]
    let s := {s with tokens := s.tokens.filter (·.1 != token)}
    return bindToken s result {current with contribution := value}
  | .validateTwo first second distinct proof =>
    validateTwo env p scope s first second distinct proof none
  | .validateTwoProof first second distinct proof predicate =>
    validateTwo env p scope s first second distinct proof (some predicate)

  | .call name args tokens results => do
    let [callee] := p.fns.filter (·.name == name) | throw "typed resource call needs a unique free function"
    unless callee.resourceStep do throw "an erased call needs an erased declaration"
    let some contract := callee.tokenContract | throw "typed resource call needs a typed token signature"
    call env p scope s contract [] [] [] args tokens results
  | .runtimeCall _ name _ args tokens results => do
    let [callee] := p.fns.filter (·.name == name) | throw "typed runtime call needs a unique free function"
    if callee.resourceStep then throw "a runtime token call needs an ordinary declaration"
    let some contract := callee.tokenContract | throw "typed runtime call needs a typed token signature"
    call env p scope s contract [] [] [] args tokens results
  | .callInstance target args tokens results => callInstance env p scope s false target args tokens results
  | .runtimeCallInstance _ target _ args tokens results =>
    callInstance env p scope s true target args tokens results
  | .return_ .. | .runtimeReturn .. => throw "typed token returns must end the body"

private def returnTokens (env : Option Lean.Environment) (p : Program) (scope : Generics.Scope)
    (contract : TokenContract) (s : State) (values : List ProofKernel.Term)
    (names : List String) : Except String Unit := do
  let some env := env | throw "typed token returns require the proof kernel"
  unless names.length == contract.gives.length + contract.recordGives.length &&
      names.eraseDups.length == names.length do
    throw "typed resource return needs distinct owned permissions for every result"
  unless values.length == contract.results.length do
    throw "typed resource return has the wrong logical result arity"
  let witness ← LogicalWitness.scope p scope.parameters scope.bounds
  let domains := witness.domains ++ s.domains
  let args := (List.range (witness.domains.length + s.inputDepth)).map fun i =>
    ProofKernel.Term.bound (domains.length - 1 - i)
  let mut images := args
  for (value,type) in values.zip contract.results do
    prove env p domains value (← RuntimeModel.substitute images type)
    images := images ++ [value]
  for (name,expected) in names.zip contract.gives do
    let some binding := s.tokens.lookup name | throw "return needs a live token"
    if binding.borrowed then throw "return cannot transfer a borrowed token"
    matchType env p scope s (typeIn s binding) (← substitute images expected)
  let returned := names.drop contract.gives.length
  let s := {s with recordResultIndices := ← resultIndices contract values}
  for (name,ty) in returned.zip contract.recordGives do
    discard <| permissionValues env p scope s name ty .val
  let remaining := s.records.filter fun (name,_) => !returned.contains name
  requireConsumed {s with records := remaining} 0

/-- Leaving a control-flow region forgets its local proofs, locations and
affine tokens. An inherited token is immutable while live, and declaring a
new token cannot reuse its name even after consuming it. Project onto the
entry state to keep exactly those inherited tokens that survive the edge. -/
private def surviving (entry exit : State) : State :=
  {entry with
    tokens := entry.tokens.filter fun (name, _) => (exit.tokens.lookup name).isSome
    records := entry.records.filter fun (name, _) => (exit.records.lookup name).isSome
    loans := entry.loans.filter fun (name, _) => (exit.loans.lookup name).isSome}

private def sameTokens (left right : State) : Bool :=
  (left.tokens.map Prod.fst) == (right.tokens.map Prod.fst)

private def sameRecords (left right : State) : Bool :=
  (left.records.map Prod.fst) == (right.records.map Prod.fst)

private def join (entry : State) (paths : List State) : Except String (Option State) := do
  let first :: rest := paths | return none
  for path in paths do requireConsumed path (entry.region + 1)
  let result := surviving entry first
  for path in rest do
    let survivor := surviving entry path
    unless sameTokens result survivor do throw "paths disagree on live primitive tokens"
    unless sameRecords result survivor do throw "paths disagree on live permission records"
  return some result

private structure Transfer where
  label : String
  back : Bool
  state : State

private structure Flow where
  next : Option State := none
  transfers : List Transfer := []

mutual
  private def visit (env : Option Lean.Environment) (p : Program) (scope : Generics.Scope)
      (contract : Option TokenContract) (s : State) : Stmt → Except String Flow
    | .tokenStep (.return_ values names) | .tokenStep (.runtimeReturn _ values names) => do
      let some signature := contract | throw "typed token return needs a typed token signature"
      returnTokens env p scope signature s values names
      return {}
    | .tokenStep operation => do
      return {next := some (← step env p scope s operation)}
    | .logicalIf condition yes no => do
      let some env := env | throw "a logical resource condition needs the proof kernel"
      let witnesses ← LogicalWitness.scope p scope.parameters scope.bounds
      let boolTy := ProofKernel.Term.constant "Bool" []
      prove env p (witnesses.domains ++ s.domains) condition boolTy
      let under (tag : String) :=
        let fact := [boolTy,condition,.constant tag []].foldl ProofKernel.Term.app (.constant "Eq" [1])
        {s with domains := s.domains ++ [fact]}
      let yes ← visit (some env) p scope contract (under "Bool.true") yes
      let no ← visit (some env) p scope contract (under "Bool.false") no
      unless yes.next.isNone && no.next.isNone && yes.transfers.isEmpty && no.transfers.isEmpty do
        throw "a terminal logical resource condition must return on both branches"
      return {}
    | .seq a b => do
      let first ← visit env p scope contract s a
      let some next := first.next | return first
      let rest ← visit env p scope contract next b
      return {rest with transfers := first.transfers ++ rest.transfers}
    | .loop label body => do
      let flow ← visit env p scope contract {s with region := s.region + 1} body
      let (edges, outer) := flow.transfers.partition (·.label == label)
      let backedges := flow.next.toList ++ (edges.filter (·.back)).map (·.state)
      for path in backedges do requireConsumed path (s.region + 1)
      for path in backedges do
        let survivor := surviving s path
        unless sameTokens s survivor do throw "loop backedge changes live primitive tokens"
        unless sameRecords s survivor do throw "loop backedge changes live permission records"
      let exits := (edges.filter fun edge => !edge.back).map (·.state)
      return {next := ← join s exits, transfers := outer}
    | .caseE _ arms | .casePlace _ _ arms => do
      let (paths, transfers) ← visitArms env p scope contract {s with region := s.region + 1} arms
      return {next := ← join s paths, transfers}
    | .brk label => pure {transfers := [{label, back := false, state := s}]}
    | .cont label => pure {transfers := [{label, back := true, state := s}]}
    | .ret _ names => do
      if let some signature := contract then returnTokens env p scope signature s [] names
      else requireConsumed s 0
      return {}
    -- Process abort has no continuation and runs no cleanup.
    | .abort => pure {}
    | .returnPlace .. => do
      requireConsumed s 0
      return {}
    | .eliminateFalse => do
      requireReleased s 0
      return {}
    | _ => pure {next := some s}
  private def visitArms (env : Option Lean.Environment) (p : Program) (scope : Generics.Scope)
      (contract : Option TokenContract) (s : State) : Arms → Except String (List State × List Transfer)
    | .nil => pure ([], [])
    | .cons _ _ body rest => do
      let arm ← visit env p scope contract s body
      let (paths, transfers) ← visitArms env p scope contract s rest
      return (arm.next.toList ++ paths, arm.transfers ++ transfers)
end

mutual
  private def containsStep : Stmt → Bool
    | .tokenStep .. | .logicalIf .. => true
    | .seq first rest => containsStep first || containsStep rest
    | .loop _ body => containsStep body
    | .caseE _ arms | .casePlace _ _ arms => armsContainStep arms
    | _ => false
  private def armsContainStep : Arms → Bool
    | .nil => false
    | .cons _ _ body rest => containsStep body || armsContainStep rest
end

private def seed (env : Lean.Environment) (p : Program) (scope : Generics.Scope)
    (signature : TokenContract) (certified : Bool) : Except String State := do
  let mut entry : State := {certified}
  unless signature.indexInputs.length ≤ signature.domains.length do
    throw "typed token signature lacks index input domains"
  unless signature.postRecordDomains.isEmpty || signature.hasRecordInputs do
    throw "post-record inputs need a record port"
  let witness ← LogicalWitness.scope p scope.parameters scope.bounds
  for type in signature.domains do
    prove env p (witness.domains ++ entry.domains) (.lam type (.constant "True.intro" []))
      (.pi type (.constant "True" []))
    entry := {entry with domains := entry.domains ++ [type]}
  entry ← declare entry signature.indexInputs
  entry := {entry with indexValues := signature.indexInputs.zipIdx}
  for (name,permission) in signature.sharedRecords do
    entry ← seedPermission env p scope entry name permission .shr
  for (name,permission) in signature.ownedRecords do
    entry ← seedPermission env p scope entry name permission .val
  for (name,permission) in signature.mutableRecords do
    entry ← seedPermission env p scope entry name permission .mut
  for type in signature.postRecordDomains do
    prove env p (witness.domains ++ entry.domains) (.lam type (.constant "True.intro" []))
      (.pi type (.constant "True" []))
    entry := {entry with domains := entry.domains ++ [type]}
  entry := {entry with inputDepth := entry.domains.length}
  for param in signature.needs do
    checkType env p scope entry param.ty
    entry ← declare entry [param.name]
    entry := bindToken entry param.name param.ty param.mode
  let mut output := entry
  for type in signature.results do
    prove env p (witness.domains ++ output.domains) (.lam type (.constant "True.intro" []))
      (.pi type (.constant "True" []))
    output := {output with domains := output.domains ++ [type]}
  for ty in signature.gives do
    checkType env p scope output ty
  let indexed := (List.range signature.results.length).reverse.map ProofKernel.Term.bound
  output := {output with recordResultIndices := ← resultIndices signature indexed}
  for ty in signature.recordGives do
    discard <| permissionApplication env p scope output ty
  return entry

/-- An implementation sees the declared contract in its own witness telescope.
The logical type binders described by each token must still match. -/
def checkMembers (env : Option Lean.Environment) (p : Program) : Except String Unit := do
  for declaration in p.genericPermissions do
    if let some layout := declaration.layout then
      let some checked := env | throw "permission layouts require the proof kernel environment"
      unless p.traits.any (·.resource) do
        throw "permission record layouts require the checked Resource interface"
      unless layout.indices.length == declaration.indices.length && !layout.fields.isEmpty do
        throw "a permission record layout must describe its declared indices and token fields"
      let fields := layout.values.map Prod.fst ++ layout.fields.map Prod.fst
      unless fields.eraseDups.length == fields.length do throw "duplicate permission record field"
      let scope : Generics.Scope := {parameters := declaration.parameters,bounds := declaration.bounds}
      discard <| seed checked p scope {
        indexInputs := declaration.indices,domains := layout.indices ++ layout.values.map Prod.snd,
        needs := layout.fields.map fun (name,ty) => {name,ty,mode := .val}
        gives := []} false
  for interface in p.traits do
    let parent := Generics.traitScope interface
    for member in interface.members do
      if let some contract := member.definition.tokenContract then
        unless !contract.hasRecordInputs && contract.recordGives.isEmpty && contract.postRecordDomains.isEmpty do
          throw "record ports on trait members are unsupported"
        let some checked := env | throw "typed token members require the proof kernel environment"
        discard <| seed checked p (Generics.memberScope parent member) contract false
  for implementation in p.impls do
    let some interface := p.traits.find? (·.name == implementation.application.name)
      | throw "typed token member needs a declared trait"
    for member in implementation.members do
      let some declared := interface.members.find? (·.definition.name == member.definition.name)
        | throw "typed token member needs a declared signature"
      let expected := declared.definition.tokenContract
      let actual := member.definition.tokenContract
      unless expected.isSome == actual.isSome do
        throw "a typed token member must preserve the declared contract"
      if let some expected := expected then
        let some actual := actual | throw "typed token member cannot omit its contract"
        let declaredScope := Generics.memberScope (Generics.traitScope interface) declared
        let actualScope := Generics.memberScope (Generics.implScope implementation) member
        let application := implementation.application
        unless application.indices == implementation.indices.map Term.var do
          throw "typed token implementation must preserve the index input order"
        let parameters := declared.parameters.map (·.name)
        let types := ("Self", application.receiver) ::
          (interface.parameters.map (·.name)).zip application.types ++
          parameters.zip (member.parameters.map (fun param => Ty.param param.name))
        let indices := interface.indices.zip application.indices
        let witnesses ← witnessImages p actualScope declaredScope types indices
        let expected ← memberContractShape p actualScope types indices witnesses expected
        let identity := actualScope.parameters.map fun parameter => (parameter.name, Ty.param parameter.name)
        let actualWitnesses ← witnessImages p actualScope actualScope identity []
        let actual ← memberContractShape p actualScope identity [] actualWitnesses actual
        unless expected.domains == actual.domains && expected.results == actual.results &&
            expected.gives == actual.gives &&
            expected.needs.map tokenInputShape == actual.needs.map tokenInputShape do
          throw "typed token member must preserve the declared contract after substitution"

def checkDeclaration (env : Option Lean.Environment) (p : Program)
    (scope : Generics.Scope) (signature : TokenContract) : Except String Unit := do
  let some kernel := env | throw "token steps require the checked Resource interface"
  unless p.traits.any (·.resource) do throw "token steps require the checked Resource interface"
  discard (seed kernel p scope signature false)

def check (env : Option Lean.Environment) (p : Program) (scope : Generics.Scope)
    (contract : Option TokenContract) (certified : Bool) (body : Stmt) : Except String Unit := do
  unless contract.isSome || containsStep body do return
  let some checked := env | throw "token steps require the checked Resource interface and body"
  unless p.traits.any (·.resource) do throw "token steps require the checked Resource interface and body"
  let entry ← match contract with
    | some signature => seed checked p scope signature certified
    | none => pure ({certified} : State)
  let result ← visit env p scope contract entry body
  if let some next := result.next then requireConsumed next 0
  if contract.isSome && result.next.isSome then throw "typed resource step reaches the end without a return"

end Proverb.TokenSteps
