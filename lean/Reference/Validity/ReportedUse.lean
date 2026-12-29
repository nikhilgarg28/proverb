import Reference.Validity.OpeningReport

/-! Link the access report to ordinary lookup, strategy grants, and
signature openings. These are access decisions at a named candidate.
Any separate application obligations are premises of the equivalences. -/
namespace Reference.Validity.ReportedUse
open OpeningAccess OpeningFault OpeningReport EquationPattern
open CheckedBody (Rules Declaration release)
open OpeningScope (canWrite)
open SignatureCall (Frame Supply scope)

-- spec: logic.unfold.diagnostic
theorem supplied (p : Rules) (policy : Policy) (s : Site) (b : NameGrant.Body)
    (available : release p s.decl = .ok b) :
    check p policy s = .ok s ↔ s.visible = true ∧ Allowed s.caller s.origin := by
  simp only [accepted,Authorized,and_true]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,b,(CheckedBody.accepted ..).mp available⟩⟩

-- spec: logic.unfold.diagnostic logic.unfold.lookup
theorem body (p : Rules) (policy : Policy) (s : Site) (r : OpeningRecord.Request)
    (available : release p s.decl = .ok r.supply) (origin : s.origin = r.origin)
    (id : s.decl.key = r.id) (app : r.context.application r.args = true) :
    check p policy s = .ok s ↔
      ∃ o, BodyLookup.lookup s.caller ⟨s.visible,true,[some r]⟩ = .ok o ∧ o.id = s.decl.key := by
  rw [supplied _ _ _ _ available,origin,id]
  simp only [BodyLookup.lookup,BodyLookup.select,OpeningRecord.issue,← allowed,app]
  cases s.visible <;> cases h : permits s.caller r.origin <;> simp [app,h]

-- spec: logic.unfold.diagnostic logic.strategy.names
theorem strategy (p : Rules) (policy : Policy) (s : Site) (b : NameGrant.Body)
    (available : release p s.decl = .ok b) :
    check p policy s = .ok s ↔
      NameGrant.issue s.caller ⟨s.location,s.decl.key,s.visible,.definition s.origin (some b)⟩ =
        some (.definition s.decl.key b) := by
  rw [supplied _ _ _ _ available,← allowed]
  cases s.visible <;> cases h : permits s.caller s.origin <;>
    simp [NameGrant.issue,h]

-- spec: logic.unfold.diagnostic logic.unfold.signature
def atSignature (f : Frame) (site : SignatureCall.Site) (b : Supply) : Site :=
  ⟨.signature,site.location,(scope f).caller,b.origin,
    canWrite (scope f) ⟨.helper,site.id,site.reachable⟩,⟨site.id,.logical b.body⟩⟩

-- spec: logic.unfold.diagnostic logic.unfold.signature
theorem signature (p : Rules) (policy : Policy) (f : Frame)
    (site : SignatureCall.Site) (b : Supply) (src : site.supply = some b)
    (available : release p (atSignature f site b).decl = .ok b.body)
    (a : Args b.body.arity) (app : b.application f.earlier a = true) :
    check p policy (atSignature f site b) = .ok (atSignature f site b) ↔
      ∃ o, SignatureCall.openAt f site (fill a (head b.body.arity site.id)) = some o := by
  rw [supplied _ _ _ _ available]
  simp only [atSignature,OpeningScope.written,SignatureCall.opened,SignatureCall.Valid,src,
    Option.some.injEq,exists_eq_left']
  constructor
  · rintro ⟨⟨path,vis⟩,access⟩
    exact ⟨_,path,vis,a,rfl,app,access,rfl⟩
  · rintro ⟨_,path,vis,_,_,_,access,_⟩
    exact ⟨⟨path,vis⟩,access⟩

end Reference.Validity.ReportedUse
