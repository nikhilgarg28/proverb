import Reference.Validity.CheckedUse

/-! At a resolved candidate, identify failed access conditions separately
from ordinary call typing. The written position points to the opening,
including an explicit strategy name or a signature occurrence. -/
namespace Reference.Validity.OpeningFault
open CheckedBody OpeningAccess

-- spec: logic.unfold.diagnostic
inductive Position where
  | unfold | signature | strategy

-- spec: logic.unfold.diagnostic
structure Site where
  position : Position
  location : Nat
  caller : Caller
  origin : Target
  visible : Bool
  decl : Declaration

-- spec: logic.unfold.diagnostic
inductive Reason where
  | visibility | receiver | ancestry | contractOnly | inherited | impure | unavailable
  deriving DecidableEq

-- spec: logic.unfold.diagnostic
def Fails (p : Rules) (s : Site) : Reason → Prop
  | .visibility => s.visible = false
  | .receiver => ∃ r, s.origin.owner = .member r ∧ s.caller.memberOf ≠ some r
  | .ancestry => ¬ Descendant s.origin.home s.caller.home
  | .contractOnly => s.origin.owner = .abstractOnly
  | .inherited => s.origin.owner = .inherited
  | .impure => s.decl.form = .runtime ∨ s.decl.form = .permission
  | .unavailable => s.origin.owner = .indirect ∨ ¬ ∃ b, Valid p s.decl b

-- spec: logic.unfold.diagnostic
def fails (p : Rules) (s : Site) : Reason → Bool
  | .visibility => !s.visible
  | .receiver => match s.origin.owner with
    | .member r => decide (s.caller.memberOf ≠ some r)
    | _ => false
  | .ancestry => !within s.origin.home s.caller.home
  | .contractOnly => match s.origin.owner with | .abstractOnly => true | _ => false
  | .inherited => match s.origin.owner with | .inherited => true | _ => false
  | .impure => match s.decl.form with | .runtime | .permission => true | _ => false
  | .unavailable => match s.origin.owner with
    | .indirect => true
    | _ => !(release p s.decl).toOption.isSome

-- spec: logic.unfold.diagnostic
theorem failed (p : Rules) (s : Site) (r : Reason) :
    fails p s r = true ↔ Fails p s r := by
  cases r with
  | unavailable =>
    simp only [fails,Fails,← accepted]
    cases s.origin.owner <;> cases release p s.decl <;> simp [Except.toOption]
  | impure => simp only [fails,Fails]; cases s.decl.form <;> simp
  | ancestry => simp [fails,Fails,← ancestry]
  | _ => simp only [fails,Fails]; cases s.origin.owner <;> simp

-- spec: logic.unfold.diagnostic
def Authorized (p : Rules) (s : Site) :=
  s.visible = true ∧ Allowed s.caller s.origin ∧ ∃ b, Valid p s.decl b

-- spec: logic.unfold.diagnostic
theorem clear (p : Rules) (s : Site) : Authorized p s ↔ ∀ r, ¬ Fails p s r := by
  constructor
  · rintro ⟨vis,⟨home,own⟩,b,body⟩ r
    cases r with
    | visibility => simp [Fails,vis]
    | ancestry => exact fun h => h home
    | impure => simp [Fails,body.1]
    | receiver =>
      rintro ⟨a,h,no⟩
      rcases own with free|⟨c,eq,yes⟩
      · rw [free] at h; contradiction
      · cases Owner.member.inj (eq.symm.trans h); exact no yes
    | unavailable =>
      rintro (bad|no)
      · rcases own with h|⟨_,h,_⟩ <;> rw [h] at bad <;> contradiction
      · exact no ⟨b,body⟩
    | _ => rcases own with h|⟨_,h,_⟩ <;> simp [Fails,h]
  · intro none
    have body : ∃ b, Valid p s.decl b := by
      cases h : release p s.decl with
      | error => exact False.elim (none .unavailable (.inr ((denied ..).mp h)))
      | ok b => exact ⟨b,(accepted ..).mp h⟩
    have yes (v : Bool) (h : v ≠ false) : v = true := by cases v; exact (h rfl).elim; rfl
    have vis : s.visible = true := yes _ (none .visibility)
    have home : Descendant s.origin.home s.caller.home := by
      rw [← ancestry]
      exact yes _ fun no =>
        none .ancestry (fun yes => Bool.noConfusion (no.symm.trans ((ancestry ..).mpr yes)))
    refine ⟨vis,⟨home,?_⟩,body⟩
    cases h : s.origin.owner with
    | free => exact .inl rfl
    | inherited => exact (none .inherited h).elim
    | abstractOnly => exact (none .contractOnly h).elim
    | indirect => exact (none .unavailable (.inl h)).elim
    | member r =>
      refine .inr ⟨r,rfl,?_⟩
      by_cases ok : s.caller.memberOf = some r
      · exact ok
      · exact (none .receiver ⟨r,h,ok⟩).elim

end Reference.Validity.OpeningFault
