import Reference.Validity.BodyCases
import Reference.Validity.WrittenExamples

namespace Reference.Validity.HelperCases
open BodySite OpeningAccess OpeningRecord
open BodyCases (decl path body)
open NameCases (root child caller request)
open DependencyCases (before owner)

-- spec: logic.unfold.helpers
def helper (h : Home) : Request := {body h with origin := ⟨h,.free⟩}

-- spec: logic.unfold.helpers
theorem published :
    let p := path (helper root)
    let aliasPath := Path.mk (.imported child 1 .original) (path (helper child)).resolved
    atPath (.member (decl root 23 none)) p = .ok before ∧
    atPath (.free root) p = .ok before ∧
    atPath (.free child) p = .ok before ∧
    atPath (.free root) aliasPath = .error () ∧
    atPath (.free ⟨0,[2]⟩) aliasPath = .error () ∧
    atPath (.free ⟨1,[]⟩) p = .error () ∧
    atPath (.free root) ⟨.original,⟨false,true,[some (helper root)]⟩⟩ = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.lookup logic.unfold.signature
theorem outside :
    atPath (.free ⟨1,[]⟩) (path (body root)) = .error () ∧
    SignatureFields.scan [.everywhere] SignatureCases.foreignClient [SignatureCases.equation] =
      .error (.opening 15) := ⟨rfl,SignatureCases.no_access⟩

open WrittenExamples (first second wantEq same)
open WrittenStrategy (run)
open StrategyEncoding (presentation)
open NameExamples (env)
open StrategyCases (x)

-- spec: logic.unfold.helpers logic.unfold.open
theorem ordered :
    run caller presentation env (wantEq 2 x) (request [second,first]) = .ok (same x) ∧
    run caller presentation env (wantEq 2 x) (request [second]) = .ok (wantEq 1 x) ∧
    run caller presentation env (wantEq 2 x) (request [first,second]) = .ok (wantEq 1 x) :=
  WrittenExamples.ordered

-- spec: logic.unfold.helpers logic.unfold.lookup
def localPath (id : Nat) (r : Receiver) (rhs : EquationPattern.Pattern 1) : NameGrant.Path :=
  ⟨id,id,true,.definition ⟨root,.member r⟩ (some ⟨1,1,.direct,rhs⟩)⟩

-- spec: logic.unfold.helpers logic.unfold.lookup
theorem nested :
    let c := DependencyCases.callerAt root
    let p := localPath 2 owner (.app (.leaf (.name 1)) (.slot 0))
    let q := localPath 1 owner (.slot 0)
    let hidden := localPath 1 (.declared 0 5) (.slot 0)
    run c presentation env (wantEq 2 x) (request [p]) = .ok (wantEq 1 x) ∧
    run c presentation env (wantEq 2 x) (request [p,q]) = .ok (same x) ∧
    run c presentation env (wantEq 2 x) (request [p,hidden]) = .error (.unavailable 1) :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.HelperCases
