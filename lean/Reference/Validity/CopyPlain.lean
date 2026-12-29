import Reference.Validity.CopyDeclaration

/-! The cleanup-free class follows from Copy on every Core type once
accepted data declarations supply the compatibility of their flags. -/
namespace Reference.Validity.CopyPlain
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- spec: types.class.copy core.ctx.own.cell
def Marked (P : Program) : Prop :=
  (∀ d ∈ P.structs, d.copy = true → d.plain = true) ∧
  (∀ d ∈ P.enums, d.copy = true → d.plain = true)

-- spec: types.class.copy core.ctx.own.cell
theorem structural (f g : Ty → Bool) (implies : ∀ t, f t = true → g t = true) (t : Ty) :
    structuralClass f t = true → structuralClass g t = true := by
  induction t using structuralClass.induct with
  | case1 t n ih => simpa only [structuralClass] using ih
  | case2 ts proofs ih =>
    simp only [structuralClass, List.all_eq_true]
    intro all u m
    exact ih u m (all u m)
  | case3 t na nt =>
    cases t <;> first
      | exact (na _ _ rfl).elim
      | exact (nt _ _ rfl).elim
      | simpa only [structuralClass] using implies _

-- spec: types.class.copy core.ctx.own.cell
theorem at_depth (P : Program) (marks : Marked P) (k : Nat) (t : Ty) :
    isCopyF P k t = true → isPlainF P k t = true := by
  induction k generalizing t P with
  | zero => simp [isCopyF]
  | succ k ih =>
    rw [isCopyF, isPlainF]
    apply structural
    intro u
    generalize normTy P u = v
    cases v <;> first | exact id | exact fun _ => rfl | (intro h; contradiction) | skip
    case array e n => exact ih P marks e
    case tuple ts proofs =>
      simp only [List.all_eq_true]
      exact fun all u m => ih P marks u (all u m)
    case any bs ls t => exact ih (P.inAny bs) marks t
    case named n ts indices es =>
      dsimp only
      cases st : P.structs.find? (·.name == n) with
      | some d =>
        simp only [Bool.and_eq_true, List.all_eq_true]
        rintro ⟨mark, fields⟩
        exact ⟨marks.1 d (List.mem_of_find?_eq_some st) mark,
          fun f m => ih P marks _ (fields f m)⟩
      | none =>
        cases en : P.enums.find? (·.name == n) with
        | none => exact id
        | some d =>
          simp only [Bool.and_eq_true, List.all_eq_true]
          rintro ⟨mark, fields⟩
          exact ⟨marks.2 d (List.mem_of_find?_eq_some en) mark,
            fun v m f j => ih P marks _ (fields v m f j)⟩

-- spec: types.class.copy core.ctx.own.cell
theorem accepted (P : Program) (ok : P.check = .ok ()) (scope : List Kernel.TyParam) (t : Ty) :
    let Q := {P with scope}
    isCopy Q t = true → isPlain Q t = true := by
  obtain ⟨st, en⟩ := CopyDeclaration.program P ok
  exact at_depth {P with scope} ⟨fun d m h => (st d m h).1, fun d m h => (en d m h).1⟩ 64 t

/-- The negative answer is significant: neither a missing parameter nor
a declaration lacking the bound can be treated as plain. -/
-- spec: types.class.copy core.ctx.own.cell types.param.copy
theorem parameter (P : Program) (x : String) :
    isPlain P (.param x) = true ↔ CopyBound.Bound x P.scope := by
  rw [← CopyBound.parameter P x]
  unfold isPlain isCopy
  rw [isPlainF, isCopyF]
  simp [structuralClass, normTy, normalizeTypeShape]

/-- The whole-local discard test used by return, end and clear needs no
other witness or cleanup when its value can be copied. -/
-- spec: types.class.copy core.ctx.own.cell
theorem whole (P : Program) (ok : P.check = .ok ()) (scope : List Kernel.TyParam)
    (t : Ty) (value : KTm) :
    let Q := {P with scope}
    isCopy Q t = true → discardable (oracle Q) t (.whole value) = true := by
  intro Q copy
  rw [discardable]
  exact accepted P ok scope t copy

end Reference.Validity.CopyPlain
