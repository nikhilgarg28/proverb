import Reference.Validity.MemberKnowledge

namespace Reference.Validity.MemberAccess
open MemberKnowledge
open GenericAccess (Build)
open SignatureView (view)

-- spec: gen.trait.default.contract
theorem ordinary (p : BodySite.Place) (b : Build) (c : Call)
    (body : Option GenericBody.Instance) :
    inspect p b {c with code := body} .ordinary =
      .ok ⟨surface c.declaration c.route,none⟩ ∧
    inspect p b {c with code := body} .ordinary = inspect p b c .ordinary := ⟨rfl,rfl⟩

-- spec: gen.trait.default.contract logic.unfold.generic
theorem stable (p : BodySite.Place) (b : Build) (c : Call) (u : Use) :
    inspect p b c u = inspect p .development c u := by
  cases b <;> cases u <;> rfl

-- spec: gen.trait.default.contract logic.unfold.defaults
theorem inherited (p : BodySite.Place) (b : Build) (c : Call) (i : Nat) :
    inspect p b {c with route := .inherited i} .ordinary = .ok ⟨view c.declaration,none⟩ ∧
    inspect p b {c with route := .inherited i} .explicit = .error () := by
  refine ⟨rfl,?_⟩
  have closed := GenericAccess.opaque_slot p b (opening {c with route := .inherited i})
    ⟨c.id,.inherited i,c.code⟩ (GenericBody.hidden c.env c.id i c.code).2 (.head _)
  rw [inspect,closed]
  cases c <;> split <;> rfl

-- spec: gen.trait.default.contract logic.unfold.generic
theorem evidence (p : BodySite.Place) (b : Build) (c : Call) :
    inspect p b {c with route := .bound} .ordinary = .ok ⟨view c.declaration,none⟩ ∧
    inspect p b {c with route := .bound} .explicit = .error () := by
  refine ⟨rfl,?_⟩
  have closed := GenericAccess.opaque_slot p b (opening {c with route := .bound})
    ⟨c.id,.evidence,c.code⟩ (GenericBody.hidden c.env c.id 0 c.code).1 (.head _)
  rw [inspect,closed]
  cases c <;> split <;> rfl

-- spec: gen.trait.default.contract logic.unfold.defaults logic.unfold.generic
theorem authorized (p : BodySite.Place) (b : Build) (c : Call) (u : Use)
    (s : List SignatureCall.Binding) (r : OpeningRecord.Receipt)
    (ok : inspect p b c u = .ok ⟨s,some r⟩) :
    u = .explicit ∧ c.kind = .logical ∧ GenericAccess.Valid p (opening c) r ∧
      ∃ m impl, c.route = .supplied m impl ∧ s = view impl := by
  cases u with
  | ordinary => simp [inspect] at ok
  | explicit =>
    obtain ⟨sig,h⟩ := (accepted ..).mp ok
    change c.kind = .logical ∧ GenericAccess.Valid p (opening c) r at h
    refine ⟨rfl,h.1,h.2,?_⟩
    cases eq : c.route with
    | bound =>
      have no := (evidence p b c).2
      rw [← eq] at no
      simp [no] at ok
    | inherited i =>
      have no := (inherited p b c i).2
      rw [← eq] at no
      simp [no] at ok
    | supplied m impl =>
      rw [eq] at sig
      exact ⟨m,impl,rfl,sig⟩

-- spec: gen.trait.default.contract gen.trait.default.override gen.trait.contract.restate
theorem replacement {B O E : Type} (p : BodySite.Place) (b : Build) (c : Call)
    (body : Stage (OverrideMember.Job B) O E) (d : OverrideContract.Contract)
    (prior : Option LawTarget.Key) (s : OverrideMember.Submission B) (k : LawTarget.Key) (o : O)
    (ok : OverrideMember.check body d prior (some s) = .ok (.defined k o))
    (m : BodyContext.Member) :
    inspect p b {c with route := .supplied m s.signature.fields} .ordinary =
      .ok ⟨(OverrideMember.goal d s).contract,none⟩ ∧
    inspect p b {c with route := .bound} .ordinary = .ok ⟨view c.declaration,none⟩ := by
  have eq := (OverrideMember.consistent body d prior s k o c.declaration ok).2.1
  rw [← eq]
  exact ⟨rfl,rfl⟩

end Reference.Validity.MemberAccess
