import Proverb.CoreSpec.Erase
import Reference.Validity.FieldArguments

/-! A logical field stays logical when instantiated. Its type and logical
form can mention arbitrary arguments; they contribute no ownership
obligation and no runtime component. -/
namespace Reference.Validity.LogicalField
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- spec: types.class.copy.param core.ctx.own.cell erase.phantom
theorem logical (P : Program) (A : KTy) (f : Form KTm KTy) :
    isCopy P (.logical A f) = true ∧ isPlain P (.logical A f) = true ∧
    isDiscardF P 64 (.logical A f) = true ∧
    Erase.rty P (.logical A f) = .ok .erased := by
  obtain ⟨cp, pl, ds⟩ := CopyDepth.atomic P (.logical A f)
  exact ⟨cp, pl, ds, by rw [Erase.rty]; rfl⟩

-- spec: types.class.copy.param core.ctx.own.cell
theorem instantiated (P : Program) (ps : List Kernel.TyParam) (args : List Ty)
    (es : List Kernel.Ev) (A : KTy) (f : Form KTm KTy) :
    ∃ B g, P.partTyAt ps args es (.logical A f) = .logical B g := by
  change ∃ B g, CTy.subst _ _ _ _ (normalizeTypeShape id _ (.logical A f)) = .logical B g
  simp only [normalizeTypeShape, CTy.subst]
  exact ⟨_, _, rfl⟩

-- spec: types.class.copy.param core.ctx.own.cell erase.phantom
theorem field (P : Program) (ps : List Kernel.TyParam) (args : List Ty)
    (es : List Kernel.Ev) (A : KTy) (f : Form KTm KTy) :
    let t := P.partTyAt ps args es (.logical A f)
    isCopy P t = true ∧ isPlain P t = true ∧ isDiscardF P 64 t = true ∧
      Erase.rty P t = .ok .erased := by
  obtain ⟨B, g, eq⟩ := instantiated P ps args es A f
  simpa only [eq] using logical P B g

/-- The two cases share the argument. A runtime field of that argument
requires Copy; its model or snapshot field has no such requirement. -/
-- spec: types.class.copy.param core.ctx.own.cell erase.phantom
theorem same_argument (P : Program) (q : Kernel.TyParam) (a : Ty)
    (es : List Kernel.Ev) (A : KTy) (f : Form KTm KTy) :
    P.partTyAt [q] [a] es (.param q.name) = a ∧
    isCopy P (P.partTyAt [q] [a] es (.logical A f)) = true ∧
    Erase.rty P (P.partTyAt [q] [a] es (.logical A f)) = .ok .erased := by
  have both := field P [q] [a] es A f
  exact ⟨FieldArguments.parameter P [q] [a] es _ (.first rfl), both.1, both.2.2.2⟩

/-- An abstract argument without Copy prevents an ordinary field from
being copied. Its snapshot or model still erases and remains copyable. -/
-- spec: types.class.copy.param core.ctx.own.cell erase.phantom
theorem unbounded (P : Program) (q : Kernel.TyParam) (x : String)
    (unbound : ¬ CopyBound.Bound x P.scope) (es : List Kernel.Ev) (A : KTy) :
    let a : Ty := .param x
    isCopy P (P.partTyAt [q] [a] es (.param q.name)) = false ∧
      ∀ f ∈ [Form.snap (.param q.name), Form.model (.param q.name)],
        isCopy P (P.partTyAt [q] [a] es (.logical A f)) = true ∧
        Erase.rty P (P.partTyAt [q] [a] es (.logical A f)) = .ok .erased := by
  dsimp only
  refine ⟨?_, fun f _ => (same_argument P q (.param x) es A f).2⟩
  rw [(same_argument P q (.param x) es A .plain).1]
  exact Bool.eq_false_iff.mpr (fun h => unbound ((CopyBound.parameter P x).mp h))

/-- Inserting this field anywhere in a tuple leaves the position of the
next runtime component unchanged, including after other erased fields. -/
-- spec: types.class.copy.param erase.phantom
theorem position (P : Program) (ps : List Kernel.TyParam) (args : List Ty)
    (es : List Kernel.Ev) (A : KTy) (f : Form KTm KTy) (before after : List Erase.RTy) :
    let t := P.partTyAt ps args es (.logical A f)
    ∃ rt, Erase.rty P t = .ok rt ∧
      Erase.runtimePosition (before ++ rt :: after) (before.length + 1) =
        Erase.runtimePosition (before ++ after) before.length := by
  refine ⟨.erased, (field P ps args es A f).2.2.2, ?_⟩
  simp [Erase.runtimePosition, List.take_append, List.countP_append, Erase.RTy.isRuntime,
    List.take_of_length_le (Nat.le_succ before.length)]

/-- Each by-value copy of a logical Core local can read the same erased
value. A successful read preserves the actual store, including its holds. -/
-- spec: types.class.copy.param core.check.copy core.ctx.own.cell erase.phantom
theorem repeated (P : Program) (S : State KTm KTy) (g : Gen KTm KTy) (name : String)
    (A : KTy) (f : Form KTm KTy) {access t} (found : S.lookup name = some ⟨.logical A f, access, .whole t⟩)
    (read : S.canRead (logic P) ⟨.loc name, []⟩) (n : Nat) :
    Operands.many (logic P) (decls P) (oracle P) S g (List.replicate n (.copy (.loc name))) =
      .ok ((List.replicate n (.logical A f), List.replicate n t, S), g) ∧
    Erase.rty P (.logical A f) = .ok .erased := by
  have h := logical P A f
  exact ⟨CopyBound.repeat_reads P S g name found rfl read h.1 n, h.2.2.2⟩

end Reference.Validity.LogicalField
