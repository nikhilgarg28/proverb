import Reference.Validity.SepFootprint

/-! Each index occurrence becomes an immutable operand. The ordinary expression judgment supplies its content term at binding, including whether it is literally a constant. A second environment cannot change that term. -/
namespace Reference.Validity.BundleIndex
open SepPath

-- spec: elab.accessor-extent core.check.alias
inductive Term where
  | literal (n : Nat)
  | parameter (id : Nat)
  | other (id : Nat)
  deriving DecidableEq

-- spec: elab.accessor-extent core.check.alias
structure Temp where
  source : Nat
  value : Term
  deriving DecidableEq

-- spec: elab.accessor-extent core.check.alias
inductive Fixed where
  | field (i : Nat)
  | elem (index : Temp)
  | range (lo hi : Temp)
  deriving DecidableEq

-- spec: elab.accessor-extent core.check.alias
abbrev Env := Nat → Term

-- spec: elab.accessor-extent core.check.alias
def save (e : Env) (i : Nat) : Temp := ⟨i,e i⟩

-- spec: elab.accessor-extent core.check.alias
def capture (e : Env) : Step → Fixed
  | .field i => .field i
  | .elem i => .elem (save e i)
  | .range i j => .range (save e i) (save e j)

-- spec: elab.accessor-extent core.check.alias
def operands : Step → List Nat
  | .field _ => []
  | .elem i => [i]
  | .range i j => [i,j]

-- spec: elab.accessor-extent core.check.alias
def temps : Fixed → List Temp
  | .field _ => []
  | .elem i => [i]
  | .range i j => [i,j]

-- spec: elab.accessor-extent core.check.alias
def freeze (e : Env) (p : Path) := p.map (capture e)

-- spec: elab.accessor-extent core.check.alias
theorem once (e : Env) (p : Path) :
    (freeze e p).flatMap temps = (p.flatMap operands).map (save e) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    unfold freeze at *
    cases x <;> simp [temps,operands,capture,ih]

-- spec: elab.accessor-extent core.check.alias
inductive Saved (e : Env) : Step → Fixed → Prop where
  | field : Saved e (.field i) (.field i)
  | elem : Saved e (.elem i) (.elem ⟨i,e i⟩)
  | range : Saved e (.range i j) (.range ⟨i,e i⟩ ⟨j,e j⟩)

-- spec: elab.accessor-extent core.check.alias
theorem frozen (e : Env) (p : Path) (t : List Fixed) :
    freeze e p = t ↔ Each (Saved e) p t := by
  constructor
  · rintro rfl
    induction p with
    | nil => exact .nil
    | cons a as ih =>
      apply Each.cons _ ih
      cases a <;> constructor
  · intro h
    induction h with
    | nil => rfl
    | cons a _ ih => cases a <;> exact congrArg (_ :: ·) ih

-- spec: elab.accessor-extent core.check.alias
def stage (e : Env) : Stage Path (List Fixed) Unit where
  check p := .ok (freeze e p)
  valid := Each (Saved e)
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,frozen]
  errors _ _ := by simp

variable (value : Term → Nat)

-- spec: elab.accessor-extent core.check.alias
def useAt : Fixed → Step
  | .field i => .field i
  | .elem i => .elem (value i.value)
  | .range i j => .range (value i.value) (value j.value)

-- spec: elab.accessor-extent core.check.alias
theorem same_cells (e : Env) (p : Path) (cs : List SepFootprint.Cell) :
    SepFootprint.Touch id ((freeze e p).map (useAt value)) cs ↔
    SepFootprint.Touch (value ∘ e) p cs := by
  induction p generalizing cs with
  | nil => exact ⟨fun _ => .whole,fun _ => .whole⟩
  | cons x xs ih =>
    unfold freeze at *
    rw [List.map_cons,List.map_cons]
    cases x with
    | field i =>
      simp only [capture,useAt]
      constructor <;> intro h <;> cases h with
        | field f => first | exact .field ((ih _).mp f) | exact .field ((ih _).mpr f)
    | elem i =>
      simp only [capture,useAt,save]
      constructor <;> intro h <;> cases h with
        | elem f => first | exact .elem ((ih _).mp f) | exact .elem ((ih _).mpr f)
    | range i j =>
      simp only [capture,useAt,save,SepFootprint.within,ih,Function.comp_apply,id_eq]

end Reference.Validity.BundleIndex
