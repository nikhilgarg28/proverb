import Reference.Validity.WitnessBinding

/-! Dispatch after ordinary evidence selection. Keys distinguish uses
of one helper under different symbolic evidence. The declaration ID
selects a single body and the arguments determine its dependencies.
A required operation on abstract Self can be used as a hypothesis.
A concrete implementation must supply a definition or inherit one. -/
namespace Reference.Validity.LawTarget
open WitnessRoute

-- spec: core.check.generic-logic
structure Key where
  decl : Nat
  inputs : List Nat
  deriving DecidableEq

-- spec: core.check.generic-logic gen.trait.default gen.trait.default.override
inductive Slot where
  | parameter
  | template (body : Option Key)
  | implementation (supplied inherited : Option Key)

-- spec: core.check.generic-logic gen.trait.default gen.trait.default.override
inductive Selects : Slot → Option Key → Prop where
  | parameter : Selects .parameter none
  | template : Selects (.template b) b
  | supplied : Selects (.implementation (some k) d) (some k)
  | inherited : Selects (.implementation none (some k)) (some k)

-- spec: core.check.generic-logic gen.trait.default gen.trait.default.override
def select : Slot → Except Unit (Option Key)
  | .parameter => .ok none
  | .template b => .ok b
  | .implementation (some k) _ | .implementation none (some k) => .ok (some k)
  | .implementation none none => .error ()

-- spec: core.check.generic-logic gen.trait.default gen.trait.default.override
theorem selected (s : Slot) (k : Option Key) :
    select s = .ok k ↔ Selects s k := by
  constructor
  · intro h
    match s with
    | .parameter | .template _ | .implementation (some _) _ |
      .implementation none (some _) => cases Except.ok.inj h; constructor
    | .implementation none none => contradiction
  · intro h; cases h <;> rfl

-- spec: core.check.generic-logic gen.trait.default gen.trait.default.override
def stage : Stage Slot (Option Key) Unit := Stage.ofDecision select Selects selected

-- spec: core.check.generic-logic gen.trait.default gen.trait.default.override
theorem supplied (k : Key) (prior : Option Key) :
    select (.implementation (some k) prior) = .ok (some k) ∧
    select (.implementation none (some k)) = .ok (some k) ∧
    select (.template (some k)) = .ok (some k) := ⟨rfl,rfl,rfl⟩

-- spec: core.check.generic-logic gen.trait.default
theorem required :
    select (.template none) = .ok none ∧ select (.implementation none none) = .error () :=
  ⟨rfl,rfl⟩

-- spec: core.check.generic-logic
structure Context where
  table : Table
  member : Nat → Nat → Slot

-- spec: core.check.generic-logic
def dispatch (c : Context) (env : List Nat) (r : Route) (m : Nat) : Except Unit (Option Key) :=
  match resolve c.table env r with
  | none => .error ()
  | some b => select (c.member b m)

-- spec: core.check.generic-logic
theorem dispatched (c : Context) (env : List Nat) (r : Route) (m : Nat) (k : Option Key) :
    dispatch c env r m = .ok k ↔
      ∃ b, Resolves c.table env r b ∧ Selects (c.member b m) k := by
  simp only [dispatch,← resolved,← selected]
  cases resolve c.table env r <;> simp

-- spec: core.check.generic-logic core.check.evidence
theorem through_helper (c : Context) (env : List Nat) (rs : List Route)
    (bs : List Nat) (ok : WitnessBinding.Instantiates c.table env rs bs)
    (r : Route) (m : Nat) (direct : Route) (eq : WitnessBinding.substitute rs r = some direct) :
    dispatch c bs r m = dispatch c env direct m := by
  have same := WitnessBinding.substitution c.table env rs bs ok r
  rw [eq] at same
  unfold dispatch
  rw [← same]; rfl

end Reference.Validity.LawTarget
