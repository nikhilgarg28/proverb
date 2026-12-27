import Reference.Validity.Traversal
import Proverb.CoreSpec.Exec

/-! Resolution of symbolic places in the actual operand checker.
A certificate here includes failure on missing names and preservation
of the elaborator's generator. -/
namespace Reference.Validity.Places
open Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm] [DecidableEq LT]
    (K : Logic Tm LT) (D : Decls Tm LT) (O : Oracle Tm LT)

-- spec: core.syntax.places core.ctx core.check.static
def Resolves (p : Place Tm LT) (missing : State Tm LT → String → Prop) : Prop :=
  ∀ S g, (∀ rp T c g', (place K D O S p).run g = .ok ((rp, T, c), g') ↔
      PlaceOk K D S p rp T c ∧ g' = g) ∧
    (∀ code, Stops CoreError.rule ((place K D O S p).run g) code ↔ missing S code)

-- spec: core.syntax.places core.ctx core.check.static
inductive Root : Place Tm LT → Prop where
  | loc : Root (.loc x)
  | stat : Root (.stat x)

-- spec: core.ctx core.check.static
def Missing (D : Decls Tm LT) (p : Place Tm LT) (S : State Tm LT) (code : String) : Prop :=
  match p with
  | .loc x => S.lookup x = none ∧ code = "core.ctx"
  | .stat x => D.statics x = none ∧ code = "core.check.static"
  | _ => False

-- spec: core.ctx core.syntax.places
theorem localName (x : String) : Resolves K D O (.loc x) (Missing D (.loc x)) := by
  intro S g
  constructor
  · intro rp T c g'
    constructor
    · rw [place]
      cases h : S.lookup x with
      | none => intro eq; contradiction
      | some l =>
        intro eq
        cases eq
        exact ⟨.loc h, rfl⟩
    · rintro ⟨ok, rfl⟩
      cases ok with
      | loc h => rw [place, h]; rfl
  · intro code
    rw [place, Missing]
    cases S.lookup x <;> simp [Stops, StateT.run, pure, StateT.pure, throw,
      throwThe, MonadExceptOf.throw, StateT.lift, Bind.bind, Except.bind, Except.pure, err, eq_comm]

-- spec: core.check.static core.syntax.places
theorem staticName (x : String) : Resolves K D O (.stat x) (Missing D (.stat x)) := by
  intro S g
  constructor
  · intro rp T c g'
    constructor
    · rw [place]
      cases h : D.statics x with
      | none => intro eq; contradiction
      | some v =>
        obtain ⟨U,t⟩ := v
        intro eq
        cases eq
        exact ⟨.stat h, rfl⟩
    · rintro ⟨ok, rfl⟩
      cases ok with
      | stat h => rw [place, h]; rfl
  · intro code
    rw [place, Missing]
    cases D.statics x <;> simp [Stops, StateT.run, pure, StateT.pure, throw,
      throwThe, MonadExceptOf.throw, StateT.lift, Bind.bind, Except.bind, Except.pure, err, eq_comm]

-- spec: core.syntax.places
theorem root {p : Place Tm LT} (h : Root p) : Resolves K D O p (Missing D p) := by
  cases h with
  | loc => exact localName K D O _
  | stat => exact staticName K D O _

end Reference.Validity.Places
