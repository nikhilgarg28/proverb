import Reference.Validity.DefaultSchedule
import Reference.Validity.OverrideContract

/-! A resolved method slot either has no body or names a definition
at the trait site. Its own surface contains the declared contract and
laws. Other members are in scope by their interfaces. A reference to
a logical law separately needs founded evidence. -/
namespace Reference.Validity.MethodDefault
open DefaultBody OverrideContract EquationPattern

variable {A E : Type}

-- spec: gen.trait.default
structure Definition where
  kind : Kind
  declared : Interface (Pattern 1)
  scope : Declaration

-- spec: gen.trait.default
structure Obligation where
  kind : Kind
  target : Interface Expr
  context : Job

-- spec: gen.trait.default logic.unfold.defaults
def abstractJob (m : Definition) : Obligation :=
  let env := prepare m.scope
  ⟨m.kind,expose env.selfType ⟨m.declared,none⟩,env⟩

-- spec: gen.trait.default logic.unfold.defaults
def Forms (m : Definition) (j : Obligation) :=
  j.kind = m.kind ∧ Visible j.context.selfType ⟨m.declared,none⟩ j.target ∧
    Valid m.scope j.context

-- spec: gen.trait.default logic.unfold.defaults
theorem formed (m : Definition) (j : Obligation) :
    abstractJob m = j ↔ Forms m j := by
  rcases j with ⟨k,⟨name,fields,laws⟩,env⟩
  simp only [Forms,Visible,← prepared]
  constructor
  · intro h
    cases h
    exact ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  · rintro ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩; rfl

-- spec: gen.trait.default logic.unfold.defaults
theorem isolated (m : Definition) (f : Nat → Option Expr) :
    abstractJob {m with scope.members := m.scope.members.map fun b =>
        {b with implementation := f b.surface.key}} = abstractJob m := by
  simp only [abstractJob,opaque_calls]

-- spec: gen.trait.default
def check (p : Stage Obligation A E) : Option Definition → Except E (Option A)
  | none => .ok none
  | some m => (p.check (abstractJob m)).map some

-- spec: gen.trait.default
def Checked (p : Stage Obligation A E) : Option Definition → Option A → Prop
  | none, none => True
  | some m, some a => ∃ j, Forms m j ∧ p.valid j a
  | _, _ => False

-- spec: gen.trait.default
def Failed (p : Stage Obligation A E) : Option Definition → E → Prop
  | none, _ => False
  | some m, e => ∃ j, Forms m j ∧ p.rejects j e

-- spec: gen.trait.default
theorem accepted (p : Stage Obligation A E) (m : Option Definition) (a : Option A) :
    check p m = .ok a ↔ Checked p m a := by
  cases m with
  | none => cases a <;> simp [check,Checked]
  | some m =>
    cases a <;> simp only [check,Checked,← formed,← p.accepts]
    all_goals cases h : p.check (abstractJob m) <;> simp [Except.map,h]

-- spec: gen.trait.default
theorem rejected (p : Stage Obligation A E) (m : Option Definition) (e : E) :
    check p m = .error e ↔ Failed p m e := by
  cases m with
  | none => simp [check,Failed]
  | some m =>
    simp only [check,Failed,← formed,← p.errors]
    cases h : p.check (abstractJob m) <;> simp [Except.map,h]

-- spec: gen.trait.default
def stage (p : Stage Obligation A E) : Stage (Option Definition) (Option A) E :=
  ⟨Checked p,Failed p,check p,accepted p,rejected p⟩

end Reference.Validity.MethodDefault
