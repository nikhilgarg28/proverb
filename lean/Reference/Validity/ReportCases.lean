import Reference.Validity.OpaqueProof
import Reference.Validity.CheckedCases

/-! Resolved diagnostic cases. The two message fragments are the
observable words of the negative package fixtures. Other renderings
and numeric codes are outside the rule. -/
namespace Reference.Validity.ReportCases
open OpeningFault OpeningAccess OpeningReport OpeningAdvice
open CheckedCases (rules gate)
open NameCases (root child)
open DependencyCases (property callerAt owner)
open EquationCases (x)

-- spec: logic.unfold.diagnostic
def standard : Policy :=
  ⟨reasons,.refl _,fun _ => ⟨none,false,none⟩⟩

-- spec: logic.unfold.diagnostic
def member (h : Home) : Site :=
  ⟨.strategy,17,callerAt root,⟨h,.member owner⟩,true,⟨3,.logical (property false)⟩⟩

-- spec: logic.unfold.diagnostic
def fragment (d : Diagnostic) : Option String :=
  match d.reason,d.asset.owner with
  | .ancestry,.member _ =>
    some "an implementation's member may be opened only in the implementation's module and the modules inside it"
  | .receiver,.member _ => some "different implementation context"
  | _,_ => none

-- spec: logic.unfold.diagnostic
theorem inherent :
    check rules standard (member root) = .ok (member root) ∧
    NameGrant.issue (callerAt root) ⟨17,3,true,.definition (member root).origin
      (some (property false))⟩ = some (.definition 3 (property false)) :=
  ⟨rfl,rfl⟩

-- spec: logic.unfold.diagnostic
theorem parent :
    let d := message rules standard (member child) .ancestry
    check rules standard (member child) = .error d ∧
    fragment d = some "an implementation's member may be opened only in the implementation's module and the modules inside it" :=
  ⟨rfl,rfl⟩

-- spec: logic.unfold.diagnostic
theorem other :
    let s := {member root with caller := ⟨root,some (.declared 0 7)⟩}
    let d := message rules standard s .receiver
    check rules standard s = .error d ∧ fragment d = some "different implementation context" :=
  ⟨rfl,rfl⟩

-- spec: logic.unfold.diagnostic
theorem sources :
    let deny := fun s r => check rules standard s = .error (message rules standard s r)
    let s := {member root with position := .signature}
    deny {s with visible := false, origin := ⟨child,.inherited⟩} .visibility ∧
    deny {s with origin := ⟨root,.abstractOnly⟩} .contractOnly ∧
    deny {s with origin := ⟨root,.inherited⟩} .inherited ∧
    deny {s with decl := ⟨3,.runtime⟩} .impure ∧
    deny {s with decl := ⟨3,.permission⟩} .impure ∧
    deny {s with decl := ⟨3,.incomplete⟩} .unavailable ∧
    deny {s with decl := ⟨3,.trustedSignature⟩} .unavailable :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.diagnostic
theorem recommendations :
    let s := member child
    hints rules s ⟨some 8,false,some (callerAt child)⟩ = [.lemma 8,.move (callerAt child)] ∧
    hints rules s ⟨none,false,some (callerAt root)⟩ = [] ∧
    hints rules {s with origin := ⟨root,.inherited⟩} ⟨none,true,none⟩ = [.implement] :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.diagnostic
theorem opaque_call :
    let q : OpaqueProof.Obligation := ⟨member root,1,fun _ => x,.slot 0,.here,[]⟩
    let proof := gate (A := ScopeSearch.Query) fun g => decide (g.goal ∈ g.facts)
    let e := EquationPattern.Expr.app (.leaf (.name 3)) x
    OpaqueProof.attempt rules proof q = .error ⟨17,3,e,some e⟩ ∧
    OpaqueProof.attempt rules proof {q with site := member child} = .error ⟨17,3,e,none⟩ ∧
    OpaqueProof.attempt rules proof {q with facts := [e]} = .ok () :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.ReportCases
