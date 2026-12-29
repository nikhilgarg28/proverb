import Reference.Validity.ViewOrigin

/-! Compare two requirements without adding a type admission rule.
The question concerns the actual argument, before the library
accessor supplies a held place. All unrelated constraints hold. -/
namespace Reference.Validity.ViewReference
open ViewOrigin

-- spec: types.static types.param.type life.types
inductive Owner where
  | ordinary | ref | refMut | staticHandle | staticAt | merged
  deriving DecidableEq

-- spec: types.static types.param.type
inductive Argument where
  | sized | unsized (k : Kind)
  deriving DecidableEq

-- spec: types.static types.param.type
def Listed (d : Owner) (t : Argument) : Prop :=
  t = .sized ∨ d = .staticHandle ∨ d = .staticAt ∨ d = .merged

-- spec: types.static types.param.type
def filterSlot : Owner → Argument → Bool
  | _,.sized | .staticHandle,_ | .staticAt,_ | .merged,_ => true
  | _,_ => false

-- spec: types.static types.param.type
theorem filtered (d : Owner) (t : Argument) : filterSlot d t = true ↔ Listed d t := by
  cases d <;> cases t <;> simp [Listed,filterSlot]

-- spec: life.types types.static types.param.type
theorem incompatible (admitted : Owner → Argument → Prop)
    (closed : ∀ d t, admitted d t → Listed d t) :
    ¬ admitted .ref (.unsized .slice) := by
  intro h
  have rule := (filtered ..).mpr (closed _ _ h)
  contradiction

-- spec: life.types types.static types.param.type
theorem no_joint_admission :
    ¬ ∃ admitted : Owner → Argument → Prop,
        (∀ d t, admitted d t → Listed d t) ∧ admitted .ref (.unsized .slice) := by
  rintro ⟨admitted,closed,chapterTen⟩
  exact incompatible admitted closed chapterTen

-- spec: types.static types.param.type life.types
theorem contrast (k : Kind) :
    filterSlot .staticHandle (.unsized k) = true ∧
    filterSlot .ref (.unsized k) = false ∧ filterSlot .refMut (.unsized k) = false ∧
    filterSlot .ordinary (.unsized k) = false ∧ filterSlot .ordinary .sized = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.ViewReference
