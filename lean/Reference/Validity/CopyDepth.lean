import Proverb.CoreSpec.Kernel

/-! A family for which the structural Copy rule has no open premises.
Each step is an array of length one with a Copy element. -/
namespace Reference.Validity.CopyDepth
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- spec: core.ctx.own.cell
def arrays : Nat → Ty
  | 0 => .bool
  | n + 1 => .array (arrays n) (.lit 1)

-- spec: core.ctx.own.cell
theorem normalized (P : Program) (n : Nat) : normTy P (arrays n) = arrays n := by
  induction n with
  | zero => simp [arrays, normTy, normalizeTypeShape]
  | succ n ih =>
    simp only [arrays, normTy, normalizeTypeShape] at ih ⊢
    rw [ih]

/-- Copy derivations for the Boolean and array constructors of the
ownership rule. The length is arbitrary and consumes no evidence. -/
-- spec: core.ctx.own.cell
inductive Admits : Ty → Prop where
  | boolean : Admits .bool
  | array : Admits t → Admits (.array t n)

-- spec: core.ctx.own.cell
theorem every_depth (n : Nat) : Admits (arrays n) := by
  induction n with
  | zero => exact .boolean
  | succ _ inner => exact .array inner

/-- Flatten only the syntactic constructors that have no independent
ownership decision. Keep every other type as one obligation. -/
-- spec: core.ctx.own.cell
def leaves : Ty → List Ty
  | .array t _ => leaves t
  | .tuple ts _ => ts.flatMap leaves
  | t => [t]

-- spec: core.ctx.own.cell
theorem components (f : Ty → Bool) (t : Ty) :
    structuralClass f t = true ↔ ∀ u ∈ leaves t, structuralClass f u = true := by
  induction t using structuralClass.induct with
  | case1 t len ih => simpa only [structuralClass, leaves] using ih
  | case2 ts proofs ih =>
    simp only [structuralClass, leaves, List.all_eq_true, List.mem_flatMap]
    constructor
    · rintro all u ⟨part, member, inside⟩
      exact (ih part member).mp (all part member) u inside
    · intro all part member
      exact (ih part member).mpr (fun u inside => all u ⟨part, member, inside⟩)
  | case3 t na nt =>
    cases t <;> first | contradiction | simp_all [leaves, structuralClass]

-- spec: core.ctx.own.cell
theorem copy (P : Program) (t : Ty) :
    isCopy P t = true ↔ ∀ u ∈ leaves t, isCopy P u = true := by
  exact components _ t

-- spec: core.ctx.own.cell
theorem plain (P : Program) (t : Ty) :
    isPlain P t = true ↔ ∀ u ∈ leaves t, isPlain P u = true := by
  exact components _ t

-- spec: core.ctx.own.cell
theorem discard (P : Program) (t : Ty) (k : Nat) :
    isDiscardF P (k+1) t = true ↔ ∀ u ∈ leaves t, isDiscardF P (k+1) u = true := by
  exact components _ t

-- spec: core.ctx.own.cell types.array
theorem array_copy (P : Program) (t : Ty) (n : Len) :
    isCopy P (.array t n) = isCopy P t := by
  apply Bool.eq_iff_iff.mpr
  rw [copy, copy]
  simp only [leaves]

-- spec: core.ctx.own.cell
theorem tuple_copy (P : Program) (ts : List Ty) (ps : List Nat) :
    isCopy P (.tuple ts ps) = true ↔ ∀ t ∈ ts, isCopy P t = true := by
  rw [copy]
  simp only [leaves, List.mem_flatMap]
  constructor
  · intro all t member
    exact (copy P t).mpr (fun u inside => all u ⟨t, member, inside⟩)
  · rintro all u ⟨t, member, inside⟩
    exact (copy P t).mp (all t member) u inside

/-- If Copy entails Discard for each nonstructural component, the
implication holds for their entire tuple or array at the same budget. -/
-- spec: core.ctx.own.cell types.class.copy
theorem copy_discard (P : Program) (t : Ty)
    (leaf : ∀ u ∈ leaves t, isCopy P u = true → isDiscardF P 64 u = true) :
    isCopy P t = true → isDiscardF P 64 t = true := by
  intro allowed
  exact (discard P t 63).mpr (fun u member => leaf u member ((copy P t).mp allowed u member))

/-- The unconditional leaves of the Core ownership rule. Neither a pointed-to
type nor the contents of a logical form impose a Copy requirement. -/
-- spec: core.ctx.own.cell
inductive Atomic : Ty → Prop where
  | logical (A : KTy) (form : Form KTm KTy) : Atomic (.logical A form)
  | boolean : Atomic .bool
  | integer : Atomic (.int w signed word)
  | character : Atomic .char
  | floating : Atomic (.float w)
  | pointer : Atomic (.ptr t)
  | function (modes : List Mode) (ts : List Ty) (ret : Ty) : Atomic (.fnPtr modes ts ret)
  | foreign (ts : List Ty) (ret : Ty) : Atomic (.externFn ts ret)

-- spec: core.ctx.own.cell types.class.copy
theorem atomic (P : Program) {t : Ty} (a : Atomic t) :
    isCopy P t = true ∧ isPlain P t = true ∧ isDiscardF P 64 t = true := by
  unfold isCopy isPlain
  rw [isCopyF, isPlainF, isDiscardF]
  cases a <;> simp [structuralClass, normTy, normalizeTypeShape]

-- spec: core.ctx.own.cell types.class.copy
theorem atomic_aggregate (P : Program) (t : Ty) (all : ∀ u ∈ leaves t, Atomic u) :
    isCopy P t = true ∧ isPlain P t = true ∧ isDiscardF P 64 t = true :=
  ⟨(copy P t).mpr (fun u m => (atomic P (all u m)).1),
   (plain P t).mpr (fun u m => (atomic P (all u m)).2.1),
   (discard P t 63).mpr (fun u m => (atomic P (all u m)).2.2)⟩

-- spec: core.ctx.own.cell
theorem all_depths (P : Program) (n : Nat) :
    Admits (arrays n) ∧ isCopy P (arrays n) = true := by
  have one : leaves (arrays n) = [.bool] := by
    induction n with
    | zero => simp [arrays, leaves]
    | succ n ih => simpa only [arrays, leaves] using ih
  refine ⟨every_depth n, (copy P _).mpr ?_⟩
  intro u member
  rw [one, List.mem_singleton] at member
  subst u
  unfold isCopy
  rw [isCopyF, structuralClass, show normTy P .bool = .bool by simp [normTy, normalizeTypeShape]] <;> simp

end Reference.Validity.CopyDepth
