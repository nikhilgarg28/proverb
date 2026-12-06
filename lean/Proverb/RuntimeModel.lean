import Proverb.GenericEnvironment
import Proverb.EnumModel

/-! Mathematical models of represented runtime types. Products retain a nominal
marker and model arguments, including unused arguments. The marker is ordinary
checked function/equality data, with no axioms and no runtime identity storage.
Physical field models are always derived from actual declarations. -/
namespace Proverb.RuntimeModel
abbrev Models := List (String × Term)
private def c (name : String) : Term := .constant name []
private def unit : Term := .constant "PUnit" [1]

structure StructShape where
  origin : ModelOrigin
  fields : List (String × Ty)
  snapshotComplete : Bool

structure EnumShape where
  origin : ModelOrigin
  variants : List (String × List Ty)
  snapshotComplete : Bool

private def enumShape (p : Program) : Ty → Except String (EnumShape × List Ty)
  | .named name => do
    let some d := p.enums.find? (·.name == name) | throw "runtime model: unknown enum"
    return ({origin := d.modelOrigin.getD {name},variants := d.variants,snapshotComplete := d.modelOrigin.isNone},[])
  | .apply name arguments [] => do
    let some d := p.genericEnums.find? (·.definition.name == name)
      | throw "runtime model: this enum is not represented"
    unless d.indices.isEmpty && d.parameters.length == arguments.length && d.definition.modelOrigin.isNone do
      throw "runtime model: indexed or malformed enum application"
    let substitution := (d.parameters.map (·.name)).zip arguments
    return ({origin := {name},snapshotComplete := true,variants := d.definition.variants.map fun (n,ts) =>
      (n,ts.map (Generics.subst substitution []))},arguments)
  | _ => throw "runtime model: this enum type is not represented"

private def shape (p : Program) : Ty → Except String (StructShape × List Ty)
  | .named name => do
    let some d := p.structs.find? (·.name == name) | throw "runtime model: unknown struct"
    let complete := d.modelOrigin.isNone && !d.sharedReference && !d.mutableReference && d.invariants.isEmpty
    return ({origin := d.modelOrigin.getD {name},fields := d.fields,snapshotComplete := complete},[])
  | .apply name arguments [] => do
    let some d := p.genericStructs.find? (·.definition.name == name)
      | throw "runtime model: this aggregate is not represented"
    unless d.indices.isEmpty && d.parameters.length == arguments.length && d.definition.modelOrigin.isNone do
      throw "runtime model: indexed or malformed struct application"
    let substitution := (d.parameters.map (·.name)).zip arguments
    let complete := !d.definition.sharedReference && !d.definition.mutableReference && d.definition.invariants.isEmpty
    return ({origin := {name},snapshotComplete := complete,fields := d.definition.fields.map fun (n,t) =>
      (n,Generics.subst substitution [] t)},arguments)
  | _ => throw "runtime model: this struct type is not represented"

def snapshotFieldType (p : Program) (ty : Ty) (field : Nat) : Except String Ty := do
  let (record,_) ← shape p ty
  let some (_,ty) := record.fields[field]? | throw "unknown entry snapshot field"
  return ty

def snapshotPayloadType (p : Program) (ty : Ty) (variant : Nat) (field : Nat) : Except String Ty := do
  let (shape,_) ← enumShape p ty
  let some (_,fields) := shape.variants[variant]? | throw "unknown entry snapshot variant"
  let some ty := fields[field]? | throw "unknown entry snapshot payload field"
  return ty

def integerSnapshot (width : Nat) (signed : Bool) : Term × Term :=
  let domain := c (if signed then "Int" else "Nat")
  let magnitude := if signed then
    let identity := ProofKernel.Term.lam (c "Nat") (.bound 0)
    [ProofKernel.Term.lam (c "Int") (c "Nat"),identity,identity,.bound 0].foldl ProofKernel.Term.app (.constant "Int.rec" [1])
    else .bound 0
  let max := ProofKernel.Term.nat (toString (2 ^ (if signed then width - 1 else width) - 1))
  (domain,.lam domain (ProofKernel.Term.app (ProofKernel.Term.app (c "Nat.le") magnitude) max))

private def boundedSnapshot (width : Nat) (signed : Bool) : Except String Term := do
  unless [8,16,32,64,128].contains width do throw "invalid integer snapshot width"
  let (domain,range) := integerSnapshot width signed
  return [domain,range].foldl ProofKernel.Term.app (.constant "PSigma" [1,0])

private def scalarSnapshot : Ty → Except String Term
  | .bool => pure (c "Bool")
  | .unit => pure unit
  | .int width => boundedSnapshot width false
  | .sint width => boundedSnapshot width true
  | .targetInt width signed =>
    if width == 32 || width == 64 then boundedSnapshot width signed else throw "invalid target snapshot width"
  | _ => throw "this runtime snapshot type is not represented"

private partial def derive (snapshot : Bool) (p : Program) (models : Models) (active : List String)
    (known : List (Ty × Term)) (ty : Ty) : Except String Term := do
  if let some (_,term) := known.find? (·.1 == ty) then return term
  match ty with
  | .named name | .apply name .. =>
    if active.contains name then throw "runtime model: recursive aggregate models are not represented"
    if (match ty with
        | .named _ => p.enums.any (·.name == name)
        | _ => p.genericEnums.any (·.definition.name == name)) then
      let (s,arguments) ← enumShape p ty
      if snapshot && !s.snapshotComplete then throw "an erased enum layout cannot determine its snapshot"
      let args ← arguments.mapM (derive snapshot p models active known)
      let origin := {s.origin with arguments := s.origin.arguments ++ args}
      let variants ← s.variants.mapM fun (_,ts) => ts.mapM
        (derive snapshot p models (name::active) (arguments.zip args ++ known))
      return productType [EnumModel.payloadType variants] (marker origin).1
    else
      let (s,arguments) ← shape p ty
      if snapshot && !s.snapshotComplete then throw "this record declaration does not describe a complete snapshot"
      let args ← arguments.mapM (derive snapshot p models active known)
      let origin := {s.origin with arguments := s.origin.arguments ++ args}
      let fields ← s.fields.mapM fun (_,t) => derive snapshot p models (name::active) (arguments.zip args ++ known) t
      return productType fields (marker origin).1
  | t =>
    match t with
    | .param name => match models.lookup name with
      | some value => return value
      | none => throw (if snapshot then "runtime model: missing abstract snapshot"
                      else "runtime model: missing abstract model")
    | t => if snapshot then scalarSnapshot t else
      match t with
      | .int _ | .targetInt _ false | .char => return c "Nat"
      | .sint _ | .targetInt _ true => return c "Int"
      | .bool => return c "Bool"
      | .unit | .fnPtr .. | .externFn .. => return unit
      | _ => throw "runtime model: this runtime type is not represented"

def type (p : Program) (models : Models) (ty : Ty) : Except String Term := derive false p models [] [] ty

def snapshotTypeIn (p : Program) (snapshots : Models) (ty : Ty) : Except String Term :=
  derive true p snapshots [] [] ty

def snapshotType (p : Program) (ty : Ty) : Except String Term := snapshotTypeIn p [] ty

def structModel (p : Program) (models : Models) (ty : Ty) : Except String (StructShape × List Term) := do
  let (s,arguments) ← shape p ty
  let args ← arguments.mapM (type p models)
  let fields ← s.fields.mapM fun (_,t) => type p models t
  return ({s with origin := {s.origin with arguments := s.origin.arguments ++ args}},fields)

private def enumRepresentation (snapshot : Bool) (p : Program) (models : Models) (ty : Ty) :
    Except String (EnumShape × List (List Term)) := do
  let (s,arguments) ← enumShape p ty
  if snapshot && !s.snapshotComplete then throw "an erased enum layout cannot determine its snapshot"
  let fieldType := derive snapshot p models [] []
  let args ← arguments.mapM fieldType
  let variants ← s.variants.mapM fun (_,ts) => ts.mapM fieldType
  return ({s with origin := {s.origin with arguments := s.origin.arguments ++ args}},variants)

def enumModel (p : Program) (models : Models) (ty : Ty) :
    Except String (EnumShape × List (List Term)) := enumRepresentation false p models ty

def enumSnapshot (p : Program) (ty : Ty) :
    Except String (EnumShape × List (List Term)) := enumRepresentation true p [] ty

def variantValue (p : Program) (models : Models) (ty : Ty) (name : String) (values : List Term) : Except String Term := do
  let (s,variants) ← enumModel p models ty
  let some index := s.variants.findIdx? (·.1 == name) | throw "runtime model: unknown enum variant"
  let value ← EnumModel.payloadValue variants index values
  let (tail,markerValue) := marker s.origin
  productValue [EnumModel.payloadType variants] tail [value] markerValue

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
  for d in p.genericEnums do
    unless d.definition.modelOrigin.isNone do throw "runtime model: generic templates cannot rename their model identity"
  for d in p.enums do
    if let some origin := d.modelOrigin then
      for argument in origin.arguments do
        ProofKernel.check env {definitions := p.logicalDefinitions,term := argument,type := .sort 1}
end Proverb.RuntimeModel
