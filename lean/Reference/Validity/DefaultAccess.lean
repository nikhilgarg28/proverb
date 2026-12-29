import Reference.Validity.DefaultBody

/-! Dispatch retains the instantiated interface even when there is
no available body. A supplied member carries the location of its
implementation, independently of the location of the trait. -/
namespace Reference.Validity.DefaultAccess
open OpeningAccess BodyContext DefaultBody

-- spec: logic.unfold.defaults logic.unfold.generic
inductive Source where
  | free (h : Home)
  | supplied (m : BodyContext.Member)
  | inherited (key : Nat)
  | evidence

-- spec: logic.unfold.defaults logic.unfold.generic
def owner : Source → Option Target
  | .free h => some ⟨h,.free⟩
  | .supplied m => if m.placed then some (BodyDirection.target m) else none
  | .inherited _ | .evidence => none

-- spec: logic.unfold.defaults logic.unfold.generic
inductive Supplies : Source → Target → Prop where
  | free : Supplies (.free h) ⟨h,.free⟩
  | member : Forms m c → c.memberOf = some r →
      Supplies (.supplied m) ⟨c.home,.member r⟩

-- spec: logic.unfold.defaults logic.unfold.generic
theorem supplied (s : Source) (t : Target) : owner s = some t ↔ Supplies s t := by
  constructor
  · intro h
    cases s with
    | free => cases h; exact .free
    | supplied m =>
      rw [owner] at h
      split at h
      · next placed =>
        cases h
        exact .member (c := caller m) ((formed ..).mp (by rw [form,ite_eq_left placed])) rfl
      · contradiction
    | _ => contradiction
  · intro h
    cases h with
    | free => rfl
    | @member m c r forms same =>
      obtain ⟨placed,id,key,rfl⟩ := forms
      cases same
      rw [owner,ite_eq_left placed,BodyDirection.target,(canonical ..).mpr key]

-- spec: logic.unfold.defaults logic.unfold.generic
def stage : Stage Source (Option Target) Empty :=
  ⟨fun s out => match out with
    | some t => Supplies s t
    | none => ¬ ∃ t, Supplies s t,
    fun _ _ => False,fun s => .ok (owner s),by
      intro s out
      simp only [Except.ok.injEq,← supplied]
      cases out <;> cases owner s <;> simp,fun _ e => nomatch e⟩

-- spec: logic.unfold.defaults
def view (selfType : EquationPattern.Expr) (m : DefaultBody.Member) (s : Source) :=
  (expose selfType m,owner s)

-- spec: logic.unfold.defaults
theorem inherited (x : EquationPattern.Expr) (m : DefaultBody.Member) (i : Nat)
    (body : Option EquationPattern.Expr) :
    view x {m with implementation := body} (.inherited i) = (expose x m,none) ∧
    view x m .evidence = view x m (.inherited i) := ⟨rfl,rfl⟩

-- spec: logic.unfold.defaults logic.unfold.lookup
theorem override_at (c : Caller) (m : BodyContext.Member) :
    (∃ t, owner (.supplied m) = some t ∧ permits c t = true) ↔
    m.placed = true ∧ Descendant m.location.home c.home ∧
      c.memberOf = some (outer m.receiver) := by
  rw [owner]
  cases m.placed <;> simp [BodyDirection.target,allowed,Allowed]

-- spec: logic.unfold.defaults logic.unfold.signature
theorem trait_site (f : SignatureCall.Frame) (s : SignatureCall.Site) (e : EquationPattern.Expr)
    (here : f.owner = .traitMember) (b : SignatureCall.Supply) (selected : s.supply = some b)
    (r : Receiver) (member : b.origin.owner = .member r) :
    SignatureCall.openAt f s e = none :=
  SignatureCall.abstract_member f s e b here selected r member

end Reference.Validity.DefaultAccess
