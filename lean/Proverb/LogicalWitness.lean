import Proverb.RuntimeModel

/-! Logical trait interfaces are checked dependent types or type families.
Their model telescope retains receiver/trait argument identity. Implementations
supply ordinary checked values, never axioms or runtime calls. -/
namespace Proverb.LogicalWitness
def instantiatedUsing (program : Program) (model : Ty → Except String ProofKernel.Term) (t : TraitDecl) (a : TraitApplication) (interface : ProofKernel.Term) : Except String ProofKernel.Term := do
  unless t.parameters.length == a.types.length do throw "wrong logical interface type argument count"
  let arguments := ("Self",a.receiver) :: (t.parameters.map (·.name)).zip a.types
  let models ← t.logicalModels.mapM fun name => do
    let some ty := arguments.lookup name | throw "unknown logical interface model parameter"
    model ty
  let family := models.foldl ProofKernel.Term.app interface
  if t.logicalSelfSnapshot then
    return .app family (← RuntimeModel.snapshotType program a.receiver)
  return family

def instantiated (t : TraitDecl) (a : TraitApplication) (interface : ProofKernel.Term) (program : Program := {}) : Except String ProofKernel.Term :=
  instantiatedUsing program (RuntimeModel.type program []) t a interface


abbrev Models := List (String × ProofKernel.Term)
abbrev Evidence := List (TraitApplication × ProofKernel.Term)

def modelUsing (models : Models) (ty : Ty) (program : Program := {}) : Except String ProofKernel.Term :=
  RuntimeModel.type program models ty

private def shift (t : ProofKernel.Term) : ProofKernel.Term :=
  let rec go (depth : Nat) : ProofKernel.Term → ProofKernel.Term
    | .bound i => .bound (if i < depth then i else i+1)
    | .app f a => .app (go depth f) (go depth a)
    | .pi d b => .pi (go depth d) (go (depth+1) b)
    | .lam d b => .lam (go depth d) (go (depth+1) b)
    | .letE d v b => .letE (go depth d) (go depth v) (go (depth+1) b)
    | t => t
  go 0 t

structure Scope where
  models : Models
  evidence : Evidence
  domains : List ProofKernel.Term

/-- The witness ABI quantifies models, then the distinct declared logical bounds.
Deduplication precedes instantiation: two declaration bounds may become equal. -/
def scope (p : Program) (parameters : List TypeParameter) (bounds : List TraitApplication) : Except String Scope := do
  unless (parameters.map (·.name)).eraseDups.length == parameters.length do
    throw "duplicate logical witness model parameter"
  let mut models := parameters.zipIdx.map fun (t,i) => (t.name,ProofKernel.Term.bound (parameters.length-1-i))
  let mut evidence : Evidence := []
  let mut domains : List ProofKernel.Term := parameters.map fun _ => .sort 1
  for a in bounds do
    if evidence.any (·.1 == a) then continue
    let some tr := p.traits.find? (·.name == a.name) | continue
    let some interface := tr.logicalInterface | continue
    let domain ← instantiatedUsing p (fun ty => modelUsing models ty p) tr a interface
    domains := domains ++ [domain]
    models := models.map fun (n,t) => (n,shift t)
    evidence := evidence.map (fun (a,t) => (a,shift t)) ++ [(a,.bound 0)]
  return {models,evidence,domains}

/-- Preflight before any recursive evidence query, including calls from the
source proof producer before ordinary core admission. No depth-limit semantics. -/
def validateQueries (p : Program) : Except String Unit := do
  Generics.coherent p.impls
  Generics.checkResolutionTermination p

private inductive WitnessRef where
  | outer (term : ProofKernel.Term)
  | node (index : Nat)
  deriving Inhabited
private structure WitnessNode where
  type : ProofKernel.Term
  value : ProofKernel.Term
private structure WitnessState where
  nodes : List WitnessNode := []
  memo : List (TraitApplication × WitnessRef) := []

private def shifted (n : Nat) (t : ProofKernel.Term) : ProofKernel.Term :=
  (List.range n).foldl (fun t _ => shift t) t
def liftTerm := shifted
private def useWitness (depth : Nat) : WitnessRef → ProofKernel.Term
  | .outer term => shifted depth term
  | .node index => .bound (depth-1-index)

/-- Build a checked let DAG. Repeated applications refer to an earlier binding;
cloning a memoized tree would still expand a diamond exponentially. -/
private partial def selectWitness (p : Program) (context : Generics.Scope)
    (models : Models) (evidence : Evidence) (active : List TraitApplication)
    (application : TraitApplication) (state : WitnessState) : Except String (WitnessRef × WitnessState) := do
  if let some (_,term) := evidence.find? (·.1 == application) then return (.outer term,state)
  if let some (_,term) := state.memo.find? (·.1 == application) then return (term,state)
  if active.contains application then throw "cyclic logical witness selection"
  let .implementation selected ← Generics.evidence p context application
    | throw "this logical bound has no represented evidence path"
  let d := selected.implementation
  let m := selected.substitution
  unless d.indices.isEmpty && d.equalities.isEmpty do
    throw "logical implementation witnesses with indices or associated equalities are not represented yet"
  let some witness := d.logicalWitness | throw "implementation has no logical witness"
  let mut state := state
  let mut arguments : List WitnessRef := []
  let mut seen : List TraitApplication := []
  for bound in d.bounds do
    if seen.contains bound then continue
    seen := bound :: seen
    let some tr := p.traits.find? (·.name == bound.name) | continue
    if tr.logicalInterface.isNone then continue
    let applied := Generics.substApplication m.types m.indices bound
    let (value,next) ← selectWitness p context models evidence (application::active) applied state
    state := next
    arguments := arguments ++ [value]
  let mut term := witness
  for parameter in d.parameters do
    let some ty := m.types.lookup parameter.name | throw "undetermined logical witness model parameter"
    term := .app term (shifted state.nodes.length (← modelUsing models ty p))
  term := (arguments.map (useWitness state.nodes.length)).foldl ProofKernel.Term.app term
  if d.parameters.isEmpty && arguments.isEmpty then return (.outer witness,state)
  let some tr := p.traits.find? (·.name == application.name) | throw "unknown logical witness trait"
  let some interface := tr.logicalInterface | throw "logical witness has no interface"
  let type ← instantiatedUsing p (fun ty => return shifted state.nodes.length (← modelUsing models ty p)) tr application interface
  let result := WitnessRef.node state.nodes.length
  return (result,{nodes := state.nodes ++ [{type,value := term}],memo := (application,result)::state.memo})

def selected (p : Program) (context : Generics.Scope) (models : Models)
    (evidence : Evidence) (application : TraitApplication) : Except String ProofKernel.Term := do
  validateQueries p
  let (result,state) ← selectWitness p context models evidence [] application {}
  return state.nodes.foldr (fun n body => .letE n.type n.value body) (useWitness state.nodes.length result)

/-- The dependent layout a token rule can project from. The carrier comes
first, followed by join, valid, empty, and the five laws of Resource. -/
def resourceInterface : ProofKernel.Term :=
  let b := ProofKernel.Term.bound
  let pi := ProofKernel.Term.pi
  let lam := ProofKernel.Term.lam
  let app := ProofKernel.Term.app
  let field (u v : Nat) (type rest : ProofKernel.Term) :=
    app (app (.constant "PSigma" [u,v]) type) (lam type rest)
  let join depth a z := app (app (b depth) a) z
  let eq carrier lhs rhs := [carrier,lhs,rhs].foldl app (.constant "Eq" [1])
  lam (.sort 1) <|
    field 1 1 (pi (b 0) (pi (b 1) (b 2))) <|
    field 1 1 (pi (b 1) (.sort 0)) <|
    field 1 1 (b 2) <|
    field 0 1 (pi (b 3) (pi (b 4) (eq (b 5) (join 4 (b 1) (b 0)) (join 4 (b 0) (b 1))))) <|
    field 0 1 (pi (b 4) (pi (b 5) (pi (b 6)
      (eq (b 7) (join 6 (join 6 (b 2) (b 1)) (b 0)) (join 6 (b 2) (join 6 (b 1) (b 0))))))) <|
    field 0 1 (pi (b 5) (eq (b 6) (join 5 (b 0) (b 3)) (b 0))) <|
    field 0 1 (pi (b 6) (pi (b 7) (pi (app (b 6) (join 7 (b 1) (b 0))) (app (b 7) (b 2))))) <|
    field 0 0 (app (b 5) (b 4)) (.constant "True" [])

private def resourceFields : ProofKernel.Term → Except String (ProofKernel.Term × ProofKernel.Term)
  | .app (.app (.constant "PSigma" [1,1]) domain) tail => pure (domain,tail)
  | _ => throw "invalid canonical Resource fields"

private def resourceProjection (name : String) (domain tail pair : ProofKernel.Term) : ProofKernel.Term :=
  [domain,tail,pair].foldl ProofKernel.Term.app (.constant name [1,1])

/-- Project the predicate from the canonical witness and apply it to a
contribution. The projection families retain their dependencies on join. -/
private def resourceValidity : Except String ProofKernel.Term := do
  let .lam carrierDomain witnessDomain := resourceInterface
    | throw "invalid canonical Resource family"
  let (joinDomain, joinTail) ← resourceFields (shifted 2 witnessDomain)
  let .lam _ afterJoin := joinTail | throw "invalid canonical Resource join telescope"
  let (validDomain, validTail) ← resourceFields afterJoin
  let join := resourceProjection "PSigma.fst" joinDomain joinTail (.bound 1)
  let rest := resourceProjection "PSigma.snd" joinDomain joinTail (.bound 1)
  let withJoin domain := ProofKernel.Term.app (.lam joinDomain domain) join
  let valid := resourceProjection "PSigma.fst" (withJoin validDomain) (withJoin validTail) rest
  return .lam carrierDomain (.lam witnessDomain (.lam (.bound 1) (.app valid (.bound 0))))

private def resourceScope (p : Program) (context : Generics.Scope)
    (locals : List ProofKernel.Term) (carrier : Ty) :
    Except String (List ProofKernel.Term × ProofKernel.Term × ProofKernel.Term) := do
  let [resource] := p.traits.filter (·.resource) | throw "token steps require one Resource interface"
  let binders ← scope p context.parameters context.bounds
  let models := binders.models.map fun (name, t) => (name, shifted locals.length t)
  let evidence := binders.evidence.map fun (a, t) => (a, shifted locals.length t)
  let carrierModel ← modelUsing models carrier p
  let witness ← selected p context models evidence {name := resource.name, receiver := carrier}
  return (binders.domains ++ locals, carrierModel, witness)

/-- Build Create's exact obligation under the caller's ordinary type and
logical binders. The predicate comes from the selected Resource witness. -/
def createRequirement (p : Program) (context : Generics.Scope)
    (locals : List ProofKernel.Term) (carrier : Ty) (value : ProofKernel.Term) :
    Except String (List ProofKernel.Term × ProofKernel.Term) := do
  let (domains, carrierModel, witness) ← resourceScope p context locals carrier
  let validity ← resourceValidity
  return (domains, [carrierModel,witness,value].foldl ProofKernel.Term.app validity)

private def locationType (p : Program) (model : ProofKernel.Term) : Except String ProofKernel.Term := do
  let some resource := p.traits.find? (·.resource) | throw "missing Resource interface"
  let some location := resource.resourceLocation | throw "a token needs a checked Loc family"
  return .app (.constant location []) model

def tokenDomains (p : Program) (context : Generics.Scope)
    (locals : List ProofKernel.Term) (carrier : Ty) :
    Except String (List ProofKernel.Term × ProofKernel.Term × ProofKernel.Term) := do
  let (domains, model, _) ← resourceScope p context locals carrier
  return (domains, model, ← locationType p model)

def createResult (p : Program) (context : Generics.Scope)
    (locals : List ProofKernel.Term) (carrier : Ty) (value : ProofKernel.Term) :
    Except String (List ProofKernel.Term × ProofKernel.Term × ProofKernel.Term) := do
  let (domains, model, witness) ← resourceScope p context locals carrier
  let required := [model,witness,value].foldl ProofKernel.Term.app (← resourceValidity)
  let loc ← (locationType p model).mapError fun _ => "Create needs a checked Loc family"
  return (domains, required, loc)

private def resourceJoin : Except String ProofKernel.Term := do
  let .lam carrierDomain witnessDomain := resourceInterface
    | throw "invalid canonical Resource family"
  let (joinDomain, joinTail) ← resourceFields (shifted 1 witnessDomain)
  let join := resourceProjection "PSigma.fst" joinDomain joinTail (.bound 0)
  return .lam carrierDomain (.lam witnessDomain join)

def joinedContribution (p : Program) (context : Generics.Scope) (locals : List ProofKernel.Term)
    (carrier : Ty) (left right : ProofKernel.Term) :
    Except String (List ProofKernel.Term × ProofKernel.Term × ProofKernel.Term) := do
  let (domains, model, witness) ← resourceScope p context locals carrier
  let projection ← resourceJoin
  return (domains, model, [model,witness,left,right].foldl ProofKernel.Term.app projection)

def updateRequirement (p : Program) (context : Generics.Scope) (locals : List ProofKernel.Term)
    (carrier : Ty) (old new : ProofKernel.Term) :
    Except String (List ProofKernel.Term × ProofKernel.Term) := do
  let (domains, model, witness) ← resourceScope p context locals carrier
  let join := shifted 1 (.app (.app (← resourceJoin) model) witness)
  let valid := shifted 1 (.app (.app (← resourceValidity) model) witness)
  -- First bind the arbitrary frame. The codomain also sits under the proof
  -- of old validity, so lift it past that binder as well.
  let framed value := ProofKernel.Term.app valid (.app (.app join (shifted 1 value)) (.bound 0))
  return (domains, .pi model (.pi (framed old) (shifted 1 (framed new))))

def borrowedValidation (p : Program) (context : Generics.Scope) (locals : List ProofKernel.Term)
    (carrier : Ty) (left right : ProofKernel.Term) :
    Except String (List ProofKernel.Term × ProofKernel.Term × ProofKernel.Term) := do
  let (domains, model, witness) ← resourceScope p context locals carrier
  let equality := [model,left,right].foldl ProofKernel.Term.app (.constant "Eq" [1])
  let joined := [model,witness,left,right].foldl ProofKernel.Term.app (← resourceJoin)
  let conclusion := [model,witness,joined].foldl ProofKernel.Term.app (← resourceValidity)
  return (domains, .pi equality (.constant "False" []), conclusion)

private def checkResourceInterface (env : Lean.Environment) (p : Program) (t : TraitDecl) : Except String Unit := do
  unless t.logicalModels == ["Self"] && !t.logicalSelfSnapshot &&
      t.parameters.isEmpty && t.indices.isEmpty && t.bounds.isEmpty &&
      t.associated.isEmpty && t.members.isEmpty do
    throw "invalid Resource interface declaration"
  let some actual := t.logicalInterface | throw "Resource declaration has no logical interface"
  let family := ProofKernel.Term.pi (.sort 1) (.sort 1)
  let term := [family,resourceInterface].foldl ProofKernel.Term.app (.constant "Eq.refl" [2])
  let type := [family,resourceInterface,actual].foldl ProofKernel.Term.app (.constant "Eq" [2])
  if let .error _ := ProofKernel.check env {definitions := p.logicalDefinitions,term,type} then
    throw "Resource interface must declare join, valid, empty and their checked laws"
  if let some name := t.resourceLocation then
    let some location := p.logicalDefinitions.find? (·.name == name)
      | throw "missing definition of the Resource location family"
    let natural := ProofKernel.Term.lam (.sort 1) (.constant "Nat" [])
    let integer := ProofKernel.Term.lam (.sort 1) (.constant "Int" [])
    unless location.opaqueBody && location.type == family &&
        (location.value == natural || location.value == integer) do
      throw "invalid opaque Resource location family"

def check (env : Lean.Environment) (p : Program) : Except String Unit := do
  if (p.traits.filter (·.resource)).length > 1 then
    throw "more than one Resource interface declaration"
  for t in p.traits do
    if t.resource then
      checkResourceInterface env p t
      continue
    if t.resourceLocation.isSome then
      throw "only the Resource interface can designate its location family"
    if (!t.logicalModels.isEmpty || t.logicalSelfSnapshot) && t.logicalInterface.isNone then
      throw "logical model binders require a declared interface"
    if let some interface := t.logicalInterface then
      unless t.indices.isEmpty && t.bounds.isEmpty && t.associated.all (·.indices.isEmpty) do
        throw "logical interface families with indices or trait bounds are not represented yet"
      unless t.logicalModels.eraseDups.length == t.logicalModels.length &&
          t.logicalModels.all (fun n => n == "Self" || t.parameters.any (·.name == n)) do
        throw "logical interface model binders must name distinct declared parameters"
      let request (level : Nat) : ProofKernel.Request := {
        definitions := p.logicalDefinitions, term := interface
        type := t.logicalModels.foldr (fun _ body => .pi (.sort 1) body)
          (if t.logicalSelfSnapshot then .pi (.sort 1) (.sort level) else .sort level) }
      -- A witness can store a logical type alongside the operations on it.
      -- The model binders still take ordinary logical types in either case.
      if let .error first := ProofKernel.check env (request 1) then
        if (ProofKernel.check env (request 2)).isOk then pure () else throw first
  for d in p.impls do
    let some t := p.traits.find? (·.name == d.application.name)
      | throw "unknown trait for logical implementation witness"
    match t.logicalInterface,d.logicalWitness with
    | none,none => pure ()
    | some _,none => throw "implementation is missing the trait's logical witness"
    | none,some _ => throw "implementation has no declared logical interface"
    | some interface,some witness =>
      unless d.indices.isEmpty && d.equalities.isEmpty do
        throw "logical implementation witnesses with indices or associated equalities are not represented yet"
      let binders ← scope p d.parameters d.bounds
      let result ← instantiatedUsing p (fun ty => modelUsing binders.models ty p) t d.application interface
      let type := binders.domains.foldr ProofKernel.Term.pi result
      ProofKernel.check env {definitions := p.logicalDefinitions,term := witness,type}

end Proverb.LogicalWitness
