import Reference.Validity.Constant
import Reference.Validity.Traversal

/-! The actual Core operand traversal. The premise concerns one operand
at a time, for all incoming states. This version permits changes to the
symbolic store and requires the generator to be preserved. It applies to
every resolved constant, including those that fail. -/
namespace Reference.Validity.Operands
open Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm] [DecidableEq LT]
    (K : Logic Tm LT) (D : Decls Tm LT) (O : Oracle Tm LT)
    (F : State Tm LT → Operand Tm LT → String → Prop)

/-- A rejection has a valid prefix followed by one failing operand.
The choice among multiple errors is observed here as an implementation
detail. The rule ID of that first error is preserved. -/
-- spec: core.syntax.statements
inductive First : State Tm LT → List (Operand Tm LT) → String → Prop where
  | here : F S o code → First S (o :: tail) code
  | later : OperandOk K D S o T t S' → First S' tail code → First S (o :: tail) code

-- spec: core.syntax.places
def one (S : State Tm LT) (g : Gen Tm LT) (o : Operand Tm LT) :=
  ((operand K D O S o).run g).mapError (·.rule)

-- spec: core.syntax.statements
def many (S : State Tm LT) (g : Gen Tm LT) (os : List (Operand Tm LT)) :=
  ((operands K D O S os).run g).mapError (·.rule)

-- spec: core.syntax.places
def Local (o : Operand Tm LT) : Prop :=
  ∀ S g, (∀ T t S' g', one K D O S g o = .ok ((T, t, S'), g') ↔
      OperandOk K D S o T t S' ∧ g' = g) ∧
    (∀ code, one K D O S g o = .error code ↔ F S o code)

variable (S : State Tm LT) (g : Gen Tm LT) {o : Operand Tm LT} {os : List (Operand Tm LT)}

-- spec: core.syntax.statements
theorem cons :
    many K D O S g (o :: os) = (do
      let ((T, t, S1), g1) ← one K D O S g o
      let ((Ts, ts, S2), g2) ← many K D O S1 g1 os
      pure ((T :: Ts, t :: ts, S2), g2)) := by
  unfold many one
  rw [operands, StateT.run_bind]
  cases (operand K D O S o).run g with
  | error => rfl
  | ok x =>
    rcases x with ⟨⟨T, t, S1⟩, g1⟩
    simp only [Except.mapError, Bind.bind, Except.bind, StateT.bind, StateT.run]
    cases (operands K D O S1 os) g1 <;> rfl

-- spec: core.syntax.statements
theorem accepts (all : ∀ o ∈ os, Local K D O F o) (Ts ts S' g') :
    many K D O S g os = .ok ((Ts, ts, S'), g') ↔
      OperandsOk K D S os Ts ts S' ∧ g' = g := by
  induction os generalizing S Ts ts with
  | nil =>
    change Except.ok (([], [], S), g) = _ ↔ _
    rw [Except.ok.injEq]
    constructor
    · intro eq; cases eq; exact ⟨.nil, rfl⟩
    · rintro ⟨ok, rfl⟩; cases ok; rfl
  | cons o tail ih =>
    rw [cons, bind_ok]
    have head := (all o List.mem_cons_self S g).1
    have rest := fun v hv => all v (List.mem_cons_of_mem o hv)
    constructor
    · rintro ⟨⟨⟨U, u, M⟩, h⟩, first, more⟩
      obtain ⟨step, rfl⟩ := (head ..).mp first
      rw [bind_ok] at more
      obtain ⟨⟨⟨Us, us, N⟩, k⟩, run, eq⟩ := more
      cases Except.ok.inj eq
      obtain ⟨steps, same⟩ := (ih M rest Us us).mp run
      exact ⟨.cons step steps, same⟩
    · rintro ⟨valid, rfl⟩
      cases valid with
      | cons step steps =>
        refine ⟨_, (head _ _ _ _).mpr ⟨step, rfl⟩, ?_⟩
        rw [bind_ok]
        exact ⟨_, (ih _ rest _ _).mpr ⟨steps, rfl⟩, rfl⟩

omit [DecidableEq Tm] [DecidableEq LT] in
-- spec: core.syntax.statements
private theorem bind_error {α β : Type} (x : Except String α) (f : α → Except String β) (e : String) :
    x >>= f = Except.error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x <;> simp [Bind.bind, Except.bind]

-- spec: core.syntax.statements
theorem errors (all : ∀ o ∈ os, Local K D O F o) (code) :
    many K D O S g os = .error code ↔ First K D F S os code := by
  induction os generalizing S with
  | nil =>
    constructor
    · change Except.ok (([], [], S), g) = _ → _
      intro h; contradiction
    · intro h; cases h
  | cons o tail ih =>
    rw [cons, bind_error]
    obtain ⟨ok, err⟩ := all o List.mem_cons_self S g
    have rest := fun v hv => all v (List.mem_cons_of_mem o hv)
    constructor
    · rintro (bad | ⟨⟨⟨U, u, M⟩, h⟩, first, more⟩)
      · exact .here ((err code).mp bad)
      · obtain ⟨step, rfl⟩ := (ok ..).mp first
        rw [bind_error] at more
        rcases more with bad | ⟨⟨⟨_, _, _⟩, _⟩, _, impossible⟩
        · exact .later step ((ih M rest).mp bad)
        · contradiction
    · intro fail
      cases fail with
      | here bad => exact .inl ((err code).mpr bad)
      | later step bad =>
        refine .inr ⟨_, (ok ..).mpr ⟨step, rfl⟩, ?_⟩
        rw [bind_error]
        exact .inl ((ih _ rest).mpr bad)

-- spec: core.syntax.places core.check.literal core.ctx.unsized
def LiteralError (_ : State Tm LT) : Operand Tm LT → String → Prop
  | .const c, code => (∀ T : CTy Tm LT, ¬ ConstOk c T) ∧ code = Constant.Reason c
  | _, _ => False

-- spec: core.syntax.places core.check.literal core.ctx.unsized
theorem constants (xs : List {c // Constant.Resolved D.usize c}) :
    ∀ o ∈ xs.map (fun c => Operand.const c.val), Local K D O LiteralError o := by
  intro o member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  exact fun S g => ⟨Constant.agrees K D O S g i, Constant.errors K D O S g i⟩

-- spec: core.syntax.statements core.check.literal core.ctx.unsized
def stage : Stage (List {c // Constant.Resolved D.usize c})
    ((List (CTy Tm LT) × List Tm × State Tm LT) × Gen Tm LT) String where
  check xs := many K D O S g (xs.map fun c => .const c.val)
  valid xs out := OperandsOk K D S (xs.map fun c => .const c.val)
      out.1.1 out.1.2.1 out.1.2.2 ∧ out.2 = g
  rejects xs code := First K D LiteralError S (xs.map fun c => .const c.val) code
  accepts xs _ := accepts K D O LiteralError S g (constants K D O xs) _ _ _ _
  errors xs code := errors K D O LiteralError S g (constants K D O xs) code

end Reference.Validity.Operands
