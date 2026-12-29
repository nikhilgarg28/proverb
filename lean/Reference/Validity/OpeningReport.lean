import Reference.Validity.OpeningAdvice

/-! The model chooses a diagnostic order as a presentation parameter.
Inaccessible paths take priority. Other simultaneous failures may be
reported in any order, preserving the identical successful result. -/
namespace Reference.Validity.OpeningReport
open OpeningFault OpeningAccess OpeningAdvice CheckedBody

-- spec: logic.unfold.diagnostic
structure Policy where
  order : List Reason
  complete : order.Perm reasons
  options : Site → Options

-- spec: logic.unfold.diagnostic
structure Diagnostic where
  position : Position
  location : Nat
  callee : Nat
  caller : Caller
  asset : Target
  reason : Reason
  suggestions : List Hint

-- spec: logic.unfold.diagnostic
def message (p : Rules) (a : Policy) (s : Site) (r : Reason) : Diagnostic :=
  ⟨s.position,s.location,s.decl.key,s.caller,s.origin,r,hints p s (a.options s)⟩

-- spec: logic.unfold.diagnostic
def check (p : Rules) (a : Policy) (s : Site) : Except Diagnostic Site :=
  match first p s a.order with
  | none => .ok s
  | some r => .error (message p a s r)

-- spec: logic.unfold.diagnostic
def Rejected (p : Rules) (a : Policy) (s : Site) (d : Diagnostic) :=
  ∃ r, d = message p a s r ∧ Fails p s r ∧
    ∃ before after, Reason.visibility :: a.order = before ++ r :: after ∧
      ∀ u ∈ before, ¬ Fails p s u

-- spec: logic.unfold.diagnostic
theorem accepted (p : Rules) (a : Policy) (s t : Site) :
    check p a s = .ok t ↔ Authorized p s ∧ s = t := by
  rw [check,← silent _ _ _ a.complete]
  cases first p s a.order <;> simp

-- spec: logic.unfold.diagnostic
theorem reported (p : Rules) (a : Policy) (s : Site) (d : Diagnostic) :
    check p a s = .error d ↔ Rejected p a s d := by
  simp only [check,Rejected,← selected]
  cases first p s a.order <;> simp [eq_comm]

-- spec: logic.unfold.diagnostic
def stage (p : Rules) (a : Policy) : Stage Site Site Diagnostic :=
  ⟨fun s t => Authorized p s ∧ s = t,Rejected p a,check p a,accepted p a,reported p a⟩

-- spec: logic.unfold.diagnostic
theorem independent (p : Rules) (a b : Policy) (s t : Site) :
    check p a s = .ok t ↔ check p b s = .ok t := by rw [accepted,accepted]

-- spec: logic.unfold.diagnostic
theorem exact_site (p : Rules) (a : Policy) (s : Site) (d : Diagnostic)
    (bad : check p a s = .error d) :
    d.position = s.position ∧ d.location = s.location ∧ d.callee = s.decl.key ∧
    d.caller = s.caller ∧ d.asset = s.origin ∧ Fails p s d.reason ∧
    ∀ h, h ∈ d.suggestions ↔ Appropriate p s (a.options s) h := by
  obtain ⟨_,rfl,no,_⟩ := (reported ..).mp bad
  exact ⟨rfl,rfl,rfl,rfl,rfl,no,suggested _ _ _⟩

-- spec: logic.unfold.diagnostic
theorem hidden (p : Rules) (a : Policy) (s : Site) (no : s.visible = false) :
    check p a s = .error (message p a s .visibility) := by
  exact (reported ..).mpr ⟨_,rfl,no,[],a.order,rfl,by simp⟩

-- spec: logic.unfold.diagnostic
theorem refusal (p : Rules) (a : Policy) (s : Site) :
    (∃ d, check p a s = .error d) ↔ ¬ Authorized p s := by
  rw [← (show check p a s = .ok s ↔ Authorized p s by simp [accepted])]
  cases eq : check p a s with
  | error => simp
  | ok t => cases ((accepted ..).mp eq).2; simp

end Reference.Validity.OpeningReport
