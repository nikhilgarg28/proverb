import Proverb.ProofJoin
import Proverb.ProofLoop

/-! Explicit historical captures for a named source proof. A runtime write does
not change these values. A join can quantify over them without making them the
current contents of any runtime place. All family, capture and proof arguments
are checked in every actual predecessor. -/
namespace Proverb.ProofCaptured
abbrev Term := ProofKernel.Term

structure Snapshot where
  id : Nat
  owner : ProofControl.ScopeId
  signature : Term
  family : Term
  values : List Term
  deriving Inhabited

private def apply (fn : Term) (arguments : List Term) := arguments.foldl ProofKernel.Term.app fn
private def close (domains : List Term) (term : Term) (lambda : Bool) :=
  domains.foldr (if lambda then ProofKernel.Term.lam else ProofKernel.Term.pi) term
private def checkAt (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (domains : List Term) (value type : Term) : Except String Unit :=
  ProofKernel.check env {definitions,term := close domains value true,type := close domains type false}
private def arguments : Term → Except String (List Term)
  | .pi domain body => return domain :: (← arguments body)
  | .sort (.num 0) => pure []
  | _ => throw "proof captures: a template signature must end in Prop"

def Snapshot.shift (snapshot : Snapshot) (amount : Nat) : Snapshot :=
  {snapshot with
    signature := ProofLoop.shift amount snapshot.signature
    family := ProofLoop.shift amount snapshot.family
    values := snapshot.values.map (ProofLoop.shift amount)}

structure Joined where
  point : ProofJoin.JoinedPoint
  snapshot : Snapshot
  deriving Inhabited

/-- Keep the template's old captured arguments as explicit erased values, then
transport the stored named proof. The current runtime locals are only shifted;
none is assigned the historical values. A missing declaration or witness on an
incoming path cannot be filled by proof search in another path. -/
def extend (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (joined : ProofJoin.JoinedPoint) (points : List ProofControl.SourcePoint)
    (snapshots : List Snapshot) : Except String Joined := do
  let first :: _ := snapshots | throw "proof captures: missing snapshot"
  unless snapshots.length == points.length && points.length == joined.edges.length do
    throw "proof captures: predecessor count differs"
  unless joined.point.source.scopes.contains first.owner do
    throw "proof captures: the declaration has no active lexical owner"
  let mut proofs := []
  for ((point,edge),snapshot) in (points.zip joined.edges).zip snapshots do
    unless snapshot.id == first.id && snapshot.owner == first.owner &&
        point.source.scopes.contains first.owner do
      throw "proof captures: declaration identity or lexical owner differs"
    let domains := point.kernel.telescope.map (·.domain)
    unless domains == edge.domains do throw "proof captures: predecessor telescope differs"
    let [fact] := point.source.facts.filter (fun f => f.origin == .named first.id && f.owner == first.owner)
      | throw "proof captures: named proof is missing or ambiguous"
    unless (← arguments snapshot.signature).length == snapshot.values.length do
      throw "proof captures: template argument count differs"
    checkAt env definitions domains snapshot.family snapshot.signature
    checkAt env definitions domains fact.type (.sort 0)
    checkAt env definitions domains fact.proof fact.type
    checkAt env definitions domains fact.proof (apply snapshot.family snapshot.values)
    proofs := proofs ++ [fact.proof]
  let signature ← ProofJoin.abstractImages joined.edges (snapshots.map (·.signature))
  let family ← ProofJoin.abstractImages joined.edges (snapshots.map (·.family))
  let domains ← arguments signature
  unless snapshots.all (·.values.length == domains.length) do
    throw "proof captures: shared template argument count differs"
  let initial := joined.point.kernel.telescope.map (·.domain)
  checkAt env definitions initial family signature
  let mut current := joined
  for (domain,index) in domains.zipIdx do
    current ← current.extend env definitions
      {origin := .sourceJoinFact current.point.id current.point.kernel.telescope.length,domain}
      (snapshots.map fun snapshot => snapshot.values[index]!)
  let count := domains.length
  let values := (List.range count).map (fun i => ProofKernel.Term.bound (count-1-i))
  let type := apply (ProofLoop.shift count family) values
  current ← current.extend env definitions
    {origin := .sourceJoinFact current.point.id current.point.kernel.telescope.length,domain := type} proofs
  let fact : ProofControl.VisibleFact := {
    origin := .named first.id,owner := first.owner,type := ProofLoop.shift 1 type,proof := .bound 0}
  let retained := current.point.source.facts.filter (·.origin != .named first.id)
  current := {current with point := {current.point with source := {current.point.source with facts := retained ++ [fact]}}}
  return {point := current,snapshot := {
    id := first.id,owner := first.owner,signature := ProofLoop.shift (count+1) signature
    family := ProofLoop.shift (count+1) family,values := values.map (ProofLoop.shift 1)}}

end Proverb.ProofCaptured
