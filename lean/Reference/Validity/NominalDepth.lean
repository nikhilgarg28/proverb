import Reference.Validity.FieldArguments

/-! The Copy rule for a generic one-field wrapper applies at every
finite nesting depth. The implementation still counts nominal expansion. -/
namespace Reference.Validity.NominalDepth
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- spec: types.class.copy.param core.ctx.own.cell
structure Wrapper (P : Program) (name : String) where
  decl : StructDecl
  param : Kernel.TyParam
  field : String
  found : P.structs.find? (·.name == name) = some decl
  params : decl.typeParams = [param]
  fields : decl.fields = [(field, .param param.name)]
  mark : decl.copy = true

-- spec: types.class.copy.param core.ctx.own.cell
def nested (name : String) : Nat → Ty
  | 0 => .bool
  | n+1 => .named name [nested name n] [] []

-- spec: types.class.copy.param core.ctx.own.cell
inductive Copies (name : String) : Ty → Prop where
  | boolean : Copies name .bool
  | wrap : Copies name t → Copies name (.named name [t] [] [])

-- spec: types.class.copy.param core.ctx.own.cell
theorem derivable (name : String) (n : Nat) : Copies name (nested name n) := by
  induction n with
  | zero => exact .boolean
  | succ _ ih => exact .wrap ih

-- spec: types.class.copy.param core.ctx.own.cell
theorem normalized (P : Program) (name : String) (n : Nat) : normTy P (nested name n) = nested name n := by
  induction n with
  | zero => simp [nested, normTy, normalizeTypeShape]
  | succ n ih =>
    simp only [normTy, nested, normalizeTypeShape, List.map_cons, List.map_nil] at ih ⊢
    rw [ih]

-- spec: types.class.copy.param core.ctx.own.cell
theorem wrap (P : Program) (name : String) (shape : Wrapper P name) (t : Ty) (k : Nat) :
    isCopyF P (k+1) (.named name [t] [] []) = true ↔ isCopyF P k (normTy P t) = true := by
  have bind : FieldArguments.Argument shape.param.name [shape.param] [normTy P t] (normTy P t) :=
    .first rfl
  have field : NominalCopy.Members P name [t] [] true [normTy P t] := by
    have selected := NominalCopy.Members.record (args := [t]) (es := []) shape.decl shape.found
    simpa [shape.params, shape.fields, shape.mark, FieldArguments.parameter P _ _ [] _ bind] using selected
  rw [NominalCopy.declaration]
  constructor
  · rintro ⟨_, _, selected, _, all⟩
    obtain ⟨rfl, rfl⟩ := NominalCopy.unique field selected
    exact all _ (by simp)
  · intro yes
    exact ⟨true, [normTy P t], field, rfl, by simpa using yes⟩

-- spec: types.class.copy.param core.ctx.own.cell
theorem sufficient (P : Program) (name : String) (shape : Wrapper P name) (n k : Nat) (fits : n < k) :
    Copies name (nested name n) ∧ isCopyF P k (nested name n) = true := by
  refine ⟨derivable name n, ?_⟩
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => contradiction
    | succ k => rw [isCopyF]; simp [nested, structuralClass, normTy, normalizeTypeShape]
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      apply (wrap P name shape (nested name n) k).mpr
      rw [normalized]
      exact ih k (Nat.lt_of_succ_lt_succ fits)

end Reference.Validity.NominalDepth
