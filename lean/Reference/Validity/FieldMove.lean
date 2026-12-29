import Reference.Validity.Retention

/-! Contents after moving a field out of an open local. Lookups of sibling
fields observe exactly the same types and contents as before the move. -/
namespace Reference.Validity.FieldMove
open Proverb.CoreSpec

variable {Tm LT : Type} {K : Logic Tm LT} {D : Decls Tm LT}
abbrev Fields (Tm LT : Type) := List (String × CTy Tm LT × Content Tm LT)

-- spec: values.open.move values.open.use
theorem updated_fields (fs : Fields Tm LT) (f y : String) (U : CTy Tm LT) (new : Content Tm LT) :
    (fs.map fun e => if e.1 = f then (f, U, new) else e).lookup y =
      (fs.lookup y).map (fun old => if y = f then (U, new) else old) := by
  induction fs with
  | nil => rfl
  | cons entry fs ih =>
    obtain ⟨k,v⟩ := entry
    by_cases eq : k = f <;> by_cases same : k = y <;> simp_all [List.lookup, eq_comm] <;> grind

-- spec: core.check.move values.open.move values.open.use
theorem replaced {fs : Fields Tm LT} {T U : CTy Tm LT} {c out : Content Tm LT}
    (old : fs.lookup f = some (U, c))
    (step : Replace K D T (.opened fs ob) [.field f] .moved out) :
    ∃ fs', out = .opened fs' ob ∧ fs'.lookup f = some (U, .moved) ∧
      ∀ y, y ≠ f → fs'.lookup y = fs.lookup y := by
  cases step with
  | opened hit sub =>
    rw [old] at hit
    cases hit
    cases sub
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [updated_fields, old]; simp
    · intro y ne
      simp [updated_fields, ne]

variable [DecidableEq Tm] {S S' : State Tm LT} {x f : String}

-- spec: core.check.case core.check.move
theorem outside_payload : S.payloadUnder ⟨.loc x, [.field f]⟩ = none := by
  rw [Retention.absent]
  rintro ⟨base, v, t⟩ _ ⟨_, rest, eq⟩
  cases h : base.path with
  | nil => simp [h] at eq
  | cons j js => simp [h] at eq

-- spec: core.check.move values.open.move values.open.use
theorem store {fs : Fields Tm LT} {T U : CTy Tm LT} {a ob c}
    (atRoot : S.lookup x = some ⟨T, a, .opened fs ob⟩)
    (atField : fs.lookup f = some (U, c))
    (step : Writes K D S ⟨.loc x, [.field f]⟩ .moved S') :
    ∃ fs', S'.lookup x = some ⟨T, a, .opened fs' ob⟩ ∧ fs'.lookup f = some (U, .moved) ∧
      ∀ y, y ≠ f → fs'.lookup y = fs.lookup y := by
  rw [Writes, outside_payload] at step
  obtain ⟨z, old, new, eq, entry, rep, rfl⟩ := step
  change Root.loc x = .loc z at eq
  cases eq
  rw [atRoot] at entry
  cases entry
  obtain ⟨fs', rfl, empty, others⟩ := replaced atField rep
  refine ⟨_, ?_, empty, others⟩
  change (S.setContent x _).lookup x = _
  rw [Symbolic.update, atRoot]
  simp

variable [DecidableEq LT] {O : Oracle Tm LT}

-- spec: core.check.move values.open.move values.open.use
theorem move (ctx : Read.Context D O) {fs : Fields Tm LT} {T U : CTy Tm LT} {a ob t g g'}
    (atRoot : S.lookup x = some ⟨T, a, .opened fs ob⟩)
    (ok : Operands.one K D O S g (.move (.field (.loc x) f)) = .ok ((U, t, S'), g')) :
    fs.lookup f = some (U, .whole t) ∧ g' = g ∧
      ∃ fs', S'.lookup x = some ⟨T, a, .opened fs' ob⟩ ∧ fs'.lookup f = some (U, .moved) ∧
        ∀ y, y ≠ f → fs'.lookup y = fs.lookup y := by
  have resolved := Projection.resolves K D O ctx.toContext (.field (.root (.loc (x := x))) (f := f))
  obtain ⟨step, same⟩ := (Read.move_accepts K S g ctx resolved ..).mp ok
  cases step with
  | move found _ _ _ _ written =>
    cases found with
    | openField root hit =>
      cases root with
      | loc before =>
        rw [atRoot] at before
        cases before
        exact ⟨hit, same, store atRoot hit written⟩
    | wholeField root _ _ =>
      cases root with
      | loc before => cases atRoot.symm.trans before

end Reference.Validity.FieldMove
