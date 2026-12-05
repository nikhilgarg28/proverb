import Reference.Organization.Reuse

/-! Declared build inputs after decoding. An executor supplies observations
about its confinement and the files it produced. -/
namespace Reference.Organization

structure ToolchainRecord where
  target : String
  backend : String
  compiler : String
  image : String
  deriving BEq, Repr

def selectToolchain (records : List (String × ToolchainRecord)) (name target backend compiler : String) :
    Option ToolchainRecord := do
  let record ← records.lookup name
  if record.target == target && record.backend == backend && record.compiler == compiler then
    some record
  else
    none

structure TaskInputs where
  tool : String
  toolchain : ToolchainRecord
  hostContext : String
  targetContext : String
  arguments : List String
  files : List (String × String)
  environment : List (String × Option String)
  outputs : List String
  deriving BEq, Repr

def reusableTask (previous current : TaskInputs) : Bool := previous == current

inductive TaskAccess where
  | file (path : String)
  | environment (key : String)
  | subprocess | network | clock | randomness
  deriving BEq, Repr

def admitsAccess (inputs : TaskInputs) : TaskAccess → Bool
  | .file path => (inputs.files.lookup path).isSome
  | .environment key => (inputs.environment.lookup key).isSome
  | _ => false

def admitsOutputs (inputs : TaskInputs) (enforced : Bool)
    (accesses : List TaskAccess) (outputs : List (String × Bool)) : Bool :=
  enforced && accesses.all (admitsAccess inputs) &&
    outputs.all (fun (path, regular) => regular && inputs.outputs.contains path) &&
    inputs.outputs.all (fun path => (outputs.filter (fun output => output.1 == path)).length == 1)

def oneProviderPerIdentity (providers : List (String × String)) : Bool :=
  providers.all (fun (identity, provider) =>
    providers.all (fun (otherIdentity, otherProvider) =>
      identity != otherIdentity || provider == otherProvider))

end Reference.Organization
