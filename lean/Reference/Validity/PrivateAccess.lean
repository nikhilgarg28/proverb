import Reference.Validity.PrivacyCases

/-! Access and identity components of directional and helper examples.
Paths, including aliases, have been resolved to the original declarations.
An opaque proposition in a proof hole supplies no equation on its own. -/
namespace Reference.Validity.PrivateAccess
open OpeningAccess OpeningScope OpeningRecord EquationPattern
open NameCases (root child)
open DependencyCases (owner callerAt)
open PrivacyCases (publicGate identityCall)
open EquationCases (x goal binary call)

-- spec: logic.unfold.privacy
def sibling : Home := ⟨0,[2]⟩

-- spec: logic.unfold.privacy
def localScope (c : Caller) : Scope := ⟨c,fun _ => publicGate,[]⟩

-- spec: logic.unfold.privacy
def allowed (atHome ofHome : Home) :=
  obtainFact (localScope ⟨atHome,none⟩) (.definition true (identityCall ofHome))

-- spec: logic.unfold.privacy
def equation : Fact := .equation ⟨3,1,⟨.app (.leaf (.name 3)) x,x⟩⟩

-- spec: logic.unfold.privacy
theorem free :
    allowed root root = .ok equation ∧ allowed child root = .ok equation :=
  ⟨rfl,rfl⟩

-- spec: logic.unfold.privacy
theorem direction :
    allowed root child = .error () ∧ allowed sibling child = .error () ∧
    allowed ⟨1,[]⟩ root = .error () := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.privacy
def localMember : Request := {identityCall root with origin := ⟨root,.member owner⟩}

-- spec: logic.unfold.privacy
theorem own :
    obtainFact (localScope (callerAt root)) (.definition true localMember) = .ok equation ∧
    obtainFact (localScope (callerAt child)) (.definition true localMember) = .ok equation ∧
    obtainFact (localScope ⟨root,none⟩) (.definition true localMember) = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.privacy
theorem le :
    let g : NameGrant.Body := ⟨4,2,.direct,binary 4 (.slot 0) (.slot 1)⟩
    NameGrant.issue (callerAt root) ⟨0,3,true,.definition ⟨root,.member owner⟩ (some g)⟩ =
      some (.definition 3 g) ∧
    NameEffect.use NameExamples.env (.definition 3 g) (call 3 x x) =
      some ⟨3,some (3,4),⟨call 3 x x,call 4 x x⟩⟩ := ⟨rfl,rfl⟩

-- spec: logic.unfold.privacy
theorem sealed_body :
    let c := localScope ⟨root,none⟩
    let value : Request := ⟨9,⟨root,.member owner⟩,⟨2,0,.direct,.leaf (.number 7)⟩,
      goal 0,fun i => nomatch i⟩
    canWrite c ⟨.method,9,true⟩ = true ∧ c.facts = [] ∧
    obtainFact c (.definition true value) = .error () := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.privacy
def wrapper : Request :=
  let hidden : Pattern 1 := .app (.leaf (.name 6)) (.slot 0)
  ⟨5,⟨root,.member owner⟩,⟨1,1,.direct,binary 1 hidden hidden⟩,goal 1,fun _ => x⟩

-- spec: logic.unfold.privacy
def retained : Receipt :=
  let hidden := Expr.app (.leaf (.name 6)) x
  ⟨5,1,⟨.app (.leaf (.name 5)) x,call 1 hidden hidden⟩⟩

-- spec: logic.unfold.privacy
def helper : Request :=
  {localMember with id := 6,origin := ⟨root,.member (.declared 0 3)⟩}

-- spec: logic.unfold.privacy
theorem helper_equation :
    let s := localScope (callerAt root)
    let after := extend s (.equation retained)
    acquire s (.definition true wrapper) = .ok after ∧
    canWrite after ⟨.method,6,true⟩ = true ∧
    obtainFact after (.definition true helper) = .error () := ⟨rfl,rfl,rfl⟩

end Reference.Validity.PrivateAccess
