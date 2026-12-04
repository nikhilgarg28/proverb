import Proverb.GenericEnvironment

/-! Mathematical models of represented runtime types. Products retain a nominal
marker and model arguments, including unused arguments. The marker is ordinary
checked function/equality data, with no axioms and no runtime identity storage.
Physical field models are always derived from actual declarations. -/
namespace Proverb.RuntimeModel
abbrev Term := ProofKernel.Term
abbrev Models := List (String × Term)
private def c (name : String) : Term := .constant name []
private def unit : Term := .constant "PUnit" [1]
private def unitValue : Term := .constant "PUnit.unit" [1]
private def apps (f : Term) (xs : List Term) : Term := xs.foldl ProofKernel.Term.app f

def shift (n : Nat) (term : Term) : Term :=
  let rec go (depth : Nat) : Term → Term
    | .bound i => .bound (if i < depth then i else i+n)
    | .app f a => .app (go depth f) (go depth a)
    | .lam d b => .lam (go depth d) (go (depth+1) b)
    | .pi d b => .pi (go depth d) (go (depth+1) b)
    | .letE d v b => .letE (go depth d) (go depth v) (go (depth+1) b)
    | t => t
  go 0 term

/-- An injective encoding of declaration names, not a hash or a claim of fresh
runtime values. The leading one distinguishes prefixes containing zero bytes. -/
private def identity (name : String) : Term :=
  .nat (toString (name.toUTF8.data.foldl (fun n byte => n*256+byte.toNat) 1))

private def markerDomains (origin : ModelOrigin) : List Term :=
  let id := identity origin.name
  let tag := apps (.constant "Eq" [1]) [c "Nat",id,id]
  ((tag :: origin.arguments).zipIdx).map fun (t,i) => shift i t

def marker (origin : ModelOrigin) : Term × Term :=
  let domains := markerDomains origin
  (domains.foldr ProofKernel.Term.pi unit,domains.foldr ProofKernel.Term.lam unitValue)

def productType : List Term → Term → Term
  | [],tail => tail
  | first::rest,tail => apps (.constant "PSigma" [1,1])
      [first,.lam first (shift 1 (productType rest tail))]

def productValue : List Term → Term → List Term → Term → Except String Term
  | [],_,[],tail => pure tail
  | first::rest,tailType,value::values,tail => do
    let family := .lam first (shift 1 (productType rest tailType))
    return apps (.constant "PSigma.mk" [1,1]) [first,family,value,← productValue rest tailType values tail]
  | _,_,_,_ => throw "runtime model: wrong constructor field arity"

def project (types : List Term) (tail : Term) (value : Term) (index : Nat) : Except String Term := do
  let first::rest := types | throw "runtime model: unknown field"
  let family := .lam first (shift 1 (productType rest tail))
  if index == 0 then return apps (.constant "PSigma.fst" [1,1]) [first,family,value]
  project rest tail (apps (.constant "PSigma.snd" [1,1]) [first,family,value]) (index-1)

structure StructShape where
  origin : ModelOrigin
  fields : List (String × Ty)

private def shape (p : Program) : Ty → Except String (StructShape × List Ty)
  | .named name => do
    let some d := p.structs.find? (·.name == name) | throw "runtime model: unknown struct"
    return ({origin := d.modelOrigin.getD {name},fields := d.fields},[])
  | .apply name arguments [] => do
    let some d := p.genericStructs.find? (·.definition.name == name)
      | throw "runtime model: this aggregate is not represented"
    unless d.indices.isEmpty && d.parameters.length == arguments.length && d.definition.modelOrigin.isNone do
      throw "runtime model: indexed or malformed struct application"
    let substitution := (d.parameters.map (·.name)).zip arguments
    return ({origin := {name},fields := d.definition.fields.map fun (n,t) => (n,Generics.subst substitution [] t)},arguments)
  | _ => throw "runtime model: this struct type is not represented"

private partial def model (p : Program) (models : Models) (active : List String) (known : List (Ty × Term)) (ty : Ty) : Except String Term := do
  if let some (_,term) := known.find? (·.1 == ty) then return term
  match ty with
  | .param name => match models.lookup name with
    | some t => return t
    | none => throw "runtime model: missing abstract model"
  | .int _ | .targetInt _ false => return c "Nat"
  | .sint _ | .targetInt _ true => return c "Int"
  | .bool => return c "Bool"
  | .unit => return unit
  | .named name | .apply name .. =>
    if active.contains name then throw "runtime model: recursive aggregate models are not represented"
    let (s,arguments) ← shape p ty
    let args ← arguments.mapM (model p models active known)
    let origin := {s.origin with arguments := s.origin.arguments ++ args}
    let fields ← s.fields.mapM fun (_,t) => model p models (name::active) (arguments.zip args ++ known) t
    return productType fields (marker origin).1
  | _ => throw "runtime model: this runtime type is not represented"

def type (p : Program) (models : Models) (ty : Ty) : Except String Term := model p models [] [] ty

def structModel (p : Program) (models : Models) (ty : Ty) : Except String (StructShape × List Term) := do
  let (s,arguments) ← shape p ty
  let args ← arguments.mapM (type p models)
  let fields ← s.fields.mapM fun (_,t) => type p models t
  return ({s with origin := {s.origin with arguments := s.origin.arguments ++ args}},fields)

/-- Candidate-building helper for source points which deliberately carry no
program copy. Infer an aggregate's model from its checked current value under
its actual telescope. Ordinary core admission still derives the model from the
runtime declaration; this helper cannot authorize a supplied type or fact. -/
def captured (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (domains : List Term) (models : Models) (ty : Ty) (value : Option Term) : Except String Term := do
  if let .ok model := type {} models ty then return model
  unless (match ty with | .named _ | .apply .. => true | _ => false) do
    throw "runtime model: this captured runtime type is not represented"
  let some value := value | throw "runtime model: captured aggregate has no value"
  let mut model ← ProofKernel.infer env definitions (domains.foldr ProofKernel.Term.lam value)
  for _ in domains do
    let .pi _ body := model | throw "runtime model: inferred capture telescope differs"
    model := body
  ProofKernel.check env {
    definitions
    term := domains.foldr ProofKernel.Term.lam model
    type := domains.foldr ProofKernel.Term.pi (.sort 1)}
  pure model

def validate (env : Lean.Environment) (p : Program) : Except String Unit := do
  for d in p.genericStructs do
    unless d.definition.modelOrigin.isNone do throw "runtime model: generic templates cannot rename their model identity"
  for d in p.structs do
    if let some origin := d.modelOrigin then
      for argument in origin.arguments do
        ProofKernel.check env {definitions := p.logicalDefinitions,term := argument,type := .sort 1}
end Proverb.RuntimeModel
