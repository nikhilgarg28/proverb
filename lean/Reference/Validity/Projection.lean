import Reference.Validity.Place

/-! Field and open-trait payload resolution for arbitrarily nested places.
Success is measured against PlaceOk. A failed containing place propagates
its own error before the projection can examine its contents. -/
namespace Reference.Validity.Projection
open Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm] [DecidableEq LT]
    (K : Logic Tm LT) (D : Decls Tm LT) (O : Oracle Tm LT)

-- spec: core.syntax.places core.any.open core.check.unpack
def FieldFault (f : String) (T : CTy Tm LT) (c : Content Tm LT) (code : String) : Prop :=
  match c with
  | .moved => code = "core.check.unpack"
  | .anyOpen .. => code = "core.any.open"
  | .opened fs _ => fs.lookup f = none ∧ code = "core.syntax.places"
  | .whole _ =>
    (∀ fs, D.fieldsOf T = some fs → fs.lookup f = none) ∧ code = "core.syntax.places"

-- spec: core.syntax.places core.any.open
inductive Path : Place Tm LT → Prop where
  | root : Places.Root p → Path p
  | field : Path p → Path (.field p f)
  | payload : Path p → Path (.anyPayload p)

-- spec: core.syntax.places core.any.open core.check.unpack
def Failure : Place Tm LT → State Tm LT → String → Prop
  | .field p f, S, code => Failure p S code ∨
      ∃ rp T c, PlaceOk K D S p rp T c ∧ FieldFault D f T c code
  | .anyPayload p, S, code => Failure p S code ∨
      ∃ rp T c, PlaceOk K D S p rp T c ∧
        (∀ m t U a, c ≠ .anyOpen m t U a) ∧ code = "core.any.open"
  | p, S, code => Places.Missing D p S code

variable {p : Place Tm LT} (ih : Places.Resolves K D O p (Failure K D p))

include ih in
-- spec: core.syntax.places core.any.open core.check.unpack
theorem field (f : String) : Places.Resolves K D O (.field p f) (Failure K D (.field p f)) := by
  intro S g
  obtain ⟨parent, denied⟩ := ih S g
  constructor
  · intro rp T c g'
    rw [place, StateT.run_bind, bind_ok]
    constructor
    · rintro ⟨⟨⟨base, U, content⟩, gen⟩, prior, result⟩
      obtain ⟨found, rfl⟩ := (parent ..).mp prior
      dsimp only at result
      cases content with
      | whole t =>
        cases fs : D.fieldsOf U <;> simp only [fs] at result <;> try contradiction
        split at result <;> try contradiction
        cases result
        exact ⟨.wholeField found fs (by assumption), rfl⟩
      | opened fs ob =>
        dsimp only at result
        split at result <;> try contradiction
        cases result
        exact ⟨.openField found (by assumption), rfl⟩
      | moved | anyOpen => contradiction
    · rintro ⟨valid, rfl⟩
      cases valid with
      | openField found h =>
        refine ⟨_, (parent ..).mpr ⟨found, rfl⟩, ?_⟩
        simp only [h]; rfl
      | wholeField found h lookup =>
        refine ⟨_, (parent ..).mpr ⟨found, rfl⟩, ?_⟩
        simp only [h, lookup]; rfl
  · intro code
    rw [place, StateT.run_bind, Stops.bind, denied, Failure]
    apply or_congr_right
    constructor
    · rintro ⟨⟨⟨base,U,c⟩, gen⟩, ok, fail⟩
      obtain ⟨found, rfl⟩ := (parent ..).mp ok
      refine ⟨_, _, _, found, ?_⟩
      dsimp only at fail
      obtain ⟨e, eq, hc⟩ := fail
      cases c with
      | whole t =>
        cases fs : D.fieldsOf U with
        | none =>
          simp only [fs] at eq
          cases eq
          exact ⟨by simp [fs], hc.symm⟩
        | some table =>
          cases h : table.lookup f <;> simp only [fs, h] at eq
          · cases eq
            exact ⟨by simpa only [fs, Option.some.injEq, forall_eq'] using h, hc.symm⟩
          · contradiction
      | opened table _ =>
        cases h : table.lookup f with
        | none =>
          simp only [h] at eq
          cases eq
          exact ⟨h, hc.symm⟩
        | some pair => cases pair; simp only [h] at eq; contradiction
      | moved | anyOpen => cases eq; exact hc.symm
    · rintro ⟨base,U,c,found,fail⟩
      refine ⟨_, (parent ..).mpr ⟨found, rfl⟩, ?_⟩
      dsimp only
      cases c with
      | whole t =>
        obtain ⟨absent, rfl⟩ := fail
        cases fs : D.fieldsOf U with
        | none => exact ⟨_, rfl, rfl⟩
        | some table => exact ⟨_, by simp only [absent _ fs]; rfl, rfl⟩
      | opened table _ =>
        obtain ⟨h, rfl⟩ := fail
        exact ⟨_, by simp only [h]; rfl, rfl⟩
      | moved | anyOpen => exact ⟨_, rfl, fail.symm⟩

include ih in
-- spec: core.any.open core.syntax.places
theorem payload : Places.Resolves K D O (.anyPayload p) (Failure K D (.anyPayload p)) := by
  intro S g
  obtain ⟨parent, denied⟩ := ih S g
  constructor
  · intro rp T c g'
    rw [place, StateT.run_bind, bind_ok]
    constructor
    · rintro ⟨⟨⟨base,U,content⟩, gen⟩, ok, result⟩
      obtain ⟨found, rfl⟩ := (parent ..).mp ok
      cases content <;> try contradiction
      cases result
      exact ⟨.anyPayload found, rfl⟩
    · rintro ⟨ok, rfl⟩
      cases ok with
      | anyPayload found => exact ⟨_, (parent ..).mpr ⟨found, rfl⟩, rfl⟩
  · intro code
    rw [place, StateT.run_bind, Stops.bind, denied, Failure]
    apply or_congr_right
    constructor
    · rintro ⟨⟨⟨base,U,c⟩,gen⟩, ok, e, eq, hc⟩
      obtain ⟨found, rfl⟩ := (parent ..).mp ok
      cases c <;> try contradiction
      all_goals
        cases eq
        refine ⟨_, _, _, found, ?_, hc.symm⟩
        simp
    · rintro ⟨base,U,c,found,closed,rfl⟩
      refine ⟨_, (parent ..).mpr ⟨found, rfl⟩, ?_⟩
      cases c <;> first | exact ⟨_, rfl, rfl⟩ | exact False.elim (closed _ _ _ _ rfl)

-- spec: core.syntax.places core.any.open
theorem resolves (path : Path p) : Places.Resolves K D O p (Failure K D p) := by
  induction path with
  | root h =>
    cases h with
    | loc => exact Places.localName K D O _
    | stat => exact Places.staticName K D O _
  | field _ parent => exact field K D O parent _
  | payload _ parent => exact payload K D O parent

end Reference.Validity.Projection
