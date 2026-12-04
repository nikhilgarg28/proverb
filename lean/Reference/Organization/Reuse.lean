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

/-- The core checker sees the complete ordered declarations in its
environment, including definitions used by proof evaluation and the
presence or absence of external or internal declarations. Ordinary sibling
runtime bodies do not participate. This is also a conservative replay key
when the set of individual queries is not available. -/
structure CoreCheckRevision where
  context : ArtifactContext
  declarationRevision : String
  functionRevision : String
  deriving Repr

def reusableCoreCheck (a b : CoreCheckRevision) : Bool :=
  sameArtifactContext a.context b.context &&
  a.declarationRevision == b.declarationRevision &&
  a.functionRevision == b.functionRevision

end Reference.Organization
