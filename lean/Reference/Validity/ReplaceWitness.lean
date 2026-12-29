import Reference.Validity.ReplaceCases

/-! Inhabit the premise interface for the assignment of a Boolean
literal to a whole Boolean local. The readers below are projections
for that site only. Only the same-type conversion is required. -/
namespace Reference.Validity.ReplaceWitness
open Proverb.CoreSpec ReplaceFlow ReplaceAgreement

variable {Tm LT : Type} [DecidableEq Tm] (K : Logic Tm LT) (D : Decls Tm LT)

-- spec: core.check.replace
def localState (x : Tm) : State Tm LT :=
  {locals := [("flag",⟨.bool,.owned,.whole x⟩)]}

-- spec: core.check.replace
def input (x : Tm) (v : Bool) : Input Tm LT :=
  ⟨localState x,.loc "flag",.const (.bool v)⟩

-- spec: core.check.replace
def atSite (x : Tm) (v : Bool) : Readers Tm LT where
  operand s := Stage.ofDecision
    (fun _ => Except.ok (ε := Unit) (ReplaceGate.Source.mk .bool (K.const (.bool v)) s))
    (fun _ a => ⟨.bool,K.const (.bool v),s⟩ = a) (by intros; simp)
  place _ := Stage.ofDecision
    (fun _ => Except.ok (ε := Unit)
      (ReplaceGate.Target.mk ⟨.loc "flag",[]⟩ .bool (.whole x)))
    (fun _ b => ⟨⟨.loc "flag",[]⟩,.bool,.whole x⟩ = b) (by intros; simp)
  convert _ _ _ := true

-- spec: core.check.replace
theorem premises (x : Tm) (v : Bool) (same : K.convTy [] [] .bool .bool) :
    Premises K D (atSite K x v) (input x v) := by
  constructor
  · rintro ⟨ty,t,s⟩
    constructor
    · intro e; cases e; exact .const .bool
    · intro h
      cases h with
      | const literal => cases literal; rfl
  · intro a h
    change ReplaceGate.Source.mk .bool (K.const (.bool v)) (localState x) = a at h
    subst a
    rintro ⟨p,ty,c⟩
    constructor
    · intro e; cases e; exact .loc (a := .owned) rfl
    · intro h'
      cases h' with
      | loc e =>
        simp [localState,State.lookup] at e
        rcases e with ⟨rfl,rfl,rfl⟩
        rfl
  · intro a h b e
    cases h
    cases e
    exact ⟨fun _ => same,fun _ => rfl⟩

-- spec: core.check.replace core.check.call.part
theorem literal (O : Oracle Tm LT) (x : Tm) (v : Bool) :
    run (ReplaceCore.effects K D O) (atSite K x v) (input x v) =
      .ok ⟨.bool,x,localState (K.const (.bool v))⟩ := rfl

-- spec: core.check.replace
theorem accepted (O : Oracle Tm LT) (ctx : Write.Context D O)
    (x : Tm) (v : Bool) (same : K.convTy [] [] .bool .bool) :
    RValOk K D (localState x) (.replace (.loc "flag") (.const (.bool v)))
      .bool x (localState (K.const (.bool v))) :=
  (checked K D (atSite K x v) (input x v) O ctx (premises K D x v same)
    ⟨.bool,x,localState (K.const (.bool v))⟩).mp (literal K D O x v)

end Reference.Validity.ReplaceWitness
