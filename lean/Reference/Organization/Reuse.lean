import Reference.Organization.Source

/-! Artifact validation and item replay. The compiler supplies stable identities
and compares semantic revisions, including ordering where a query observes it. -/
namespace Reference.Organization

inductive QueryKey where
  | signature (item : String)
  | openedBody (item : String)
  | nameBucket (moduleName name space : String)
  | implBucket (trait receiverHead : String)
  | selectedForm (item : String)
  deriving BEq, Repr

inductive Observation where
  | absent
  | revision (revision : String)
  deriving BEq, Repr

structure ItemReplay where
  itemRevision : String
  targetRevision : String
  compilerRevision : String
  queries : List (QueryKey × Observation)
  deriving Repr

/-- A recorded negative lookup must still be negative. Unavailable query
results are distinct from successful observations of absence. -/
def reusableItem (record : ItemReplay) (item target compiler : String)
    (observe : QueryKey → Option Observation) : Bool :=
  record.itemRevision == item && record.targetRevision == target &&
    record.compilerRevision == compiler &&
    record.queries.all (fun (query, previous) => observe query == some previous)

structure ArtifactContext where
  targetRevision : String
  compilerRevision : String
  options : List Atom
  deriving Repr

def sameArtifactContext (a b : ArtifactContext) : Bool :=
  a.targetRevision == b.targetRevision && a.compilerRevision == b.compilerRevision &&
    a.options.all (b.options.contains ·) && b.options.all (a.options.contains ·)

/-- A retained module signature can use raw source anchors when the anchors
along its declaration projection have the same layout. Body receipts instead
use positions relative to the function being checked. -/
structure ModuleSignatureRevision where
  declarations : String
  environment : String
  anchors : String
  deriving BEq, Repr

def reusableModuleSignature (previous current : ModuleSignatureRevision) : Bool :=
  previous == current

structure BodyCheckRevision where
  declaration : String
  environment : String
  bindingResults : List (String × Observation)
  deriving BEq, Repr

def reusableBodyCheck (previous current : BodyCheckRevision) : Bool :=
  previous == current

structure SourceCertificateRevision where
  source : String
  admittedDefinitions : String
  obligationInputs : String
  deriving BEq, Repr

def reusableSourceCertificate (previous current : SourceCertificateRevision) : Bool :=
  previous == current

/-- Prepared runtime checks share the non-function declaration environment.
A receipt separately records the function signatures it queried. Replay
compares those observations against the current function signature table. -/
structure CoreCheckRevision where
  context : ArtifactContext
  declarationRevision : String
  functionRevision : String
  signatures : List (String × Observation)
  deriving Repr

def reusableCoreCheck (a b : CoreCheckRevision) : Bool :=
  sameArtifactContext a.context b.context &&
  a.declarationRevision == b.declarationRevision &&
  a.functionRevision == b.functionRevision &&
  a.signatures.all (fun (name, previous) =>
    ((b.signatures.lookup name).getD .absent) == previous)

end Reference.Organization
