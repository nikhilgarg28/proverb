import Reference.Validity.CopyParameters

/-! Classification of named types using their declared fields at the
instance arguments. Substitution is shared with the kernel and is a
separate premise for the account of what those fields mean. -/
namespace Reference.Validity.NominalCopy
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- spec: types.class.copy.param core.ctx.own.cell
theorem field_copy (P : Program) (t : Ty) (supported : CopyParameters.Supported t) (k : Nat) :
    isCopyF P (k+1) t = true ↔ CopyParameters.Copies P.scope t := by
  have parts : isCopyF P (k+1) t = true ↔ ∀ u ∈ CopyDepth.leaves t, isCopyF P (k+1) u = true :=
    CopyDepth.components _ t
  rw [parts, ← CopyParameters.aggregate P t supported, CopyDepth.copy]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro member
  unfold isCopy
  conv => lhs; rw [isCopyF]
  conv => rhs; rw [isCopyF]
  rcases supported u member with scalar | ⟨x, rfl⟩
  · cases scalar <;> simp [structuralClass, normTy, normalizeTypeShape]
  · simp [structuralClass, normTy, normalizeTypeShape]

/-- The declared field types of a record or all payload types of all
variants, independently of which variant may hold a particular value. -/
-- spec: types.class.copy.param core.ctx.own.cell
inductive Members (P : Program) (name : String) (args : List Ty) (es : List Kernel.Ev) :
    Bool → List Ty → Prop where
  | record (d : StructDecl) (found : P.structs.find? (·.name == name) = some d) :
    Members P name args es d.copy
      (d.fields.map fun f => P.partTyAt d.typeParams (args.map (normTy P)) es f.2)
  | variants (d : EnumDecl) (noStruct : P.structs.find? (·.name == name) = none)
      (found : P.enums.find? (·.name == name) = some d) :
    Members P name args es d.copy
      (d.variants.flatMap fun v => v.2.map (P.partTyAt d.typeParams (args.map (normTy P)) es))

-- spec: types.class.copy.param core.ctx.own.cell
def Domain (P : Program) (name : String) (args : List Ty) (es : List Kernel.Ev) : Prop :=
  ∀ mark fields, Members P name args es mark fields → ∀ t ∈ fields, CopyParameters.Supported t

-- spec: types.class.copy.param core.ctx.own.cell
def Valid (P : Program) (name : String) (args : List Ty) (es : List Kernel.Ev) : Prop :=
  ∃ mark fields, Members P name args es mark fields ∧ mark = true ∧ ∀ t ∈ fields, CopyParameters.Copies P.scope t

/-- Only the marked declaration with all its instantiated fields Copy can
supply a derivation. A missing declaration cannot supply one. -/
-- spec: types.class.copy.param core.ctx.own.cell
theorem declaration (P : Program) (name : String) (args : List Ty) (is : List KTm)
    (es : List Kernel.Ev) (k : Nat) :
    isCopyF P (k+1) (.named name args is es) = true ↔
      ∃ mark fields, Members P name args es mark fields ∧ mark = true ∧ ∀ t ∈ fields, isCopyF P k t = true := by
  rw [isCopyF, structuralClass] <;> try (intros; contradiction)
  rw [show normTy P (.named name args is es) = .named name (args.map (normTy P)) is es by
    simp only [normTy, normalizeTypeShape]]
  dsimp only
  constructor
  · cases st : P.structs.find? (·.name == name) with
    | some d =>
      intro yes
      obtain ⟨mark, fields⟩ := Bool.and_eq_true_iff.mp yes
      exact ⟨_, _, .record d st, mark, by simpa only [List.all_eq_true, List.forall_mem_map] using fields⟩
    | none =>
      cases en : P.enums.find? (·.name == name) with
      | none => simp
      | some d =>
        intro yes
        obtain ⟨mark, fields⟩ := Bool.and_eq_true_iff.mp yes
        exact ⟨_, _, .variants d st en, mark, by
          simpa only [List.all_eq_true, List.forall_mem_map, List.forall_mem_flatMap] using fields⟩
  · rintro ⟨_, _, members, mark, fields⟩
    cases members with
    | record d st =>
      simpa only [st, mark, Bool.true_and, List.all_eq_true, List.forall_mem_map] using fields
    | variants d st en =>
      simpa only [st, en, mark, Bool.true_and, List.all_eq_true, List.forall_mem_map,
        List.forall_mem_flatMap] using fields

-- spec: types.class.copy.param core.ctx.own.cell
theorem kernel (P : Program) (name : String) (args : List Ty) (is : List KTm)
    (es : List Kernel.Ev) (domain : Domain P name args es) :
    isCopy P (.named name args is es) = true ↔ Valid P name args es := by
  rw [isCopy, declaration]
  constructor
  · rintro ⟨mark, fields, members, yes, all⟩
    exact ⟨mark, fields, members, yes, fun t m => (field_copy P t (domain _ _ members t m) 62).mp (all t m)⟩
  · rintro ⟨mark, fields, members, yes, all⟩
    exact ⟨mark, fields, members, yes, fun t m => (field_copy P t (domain _ _ members t m) 62).mpr (all t m)⟩

-- spec: types.class.copy.param core.ctx.own.cell
theorem unique {P name args es mark fields mark' fields'}
    (a : Members P name args es mark fields) (b : Members P name args es mark' fields') :
    mark = mark' ∧ fields = fields' := by
  cases a <;> cases b <;> grind

/-- An unmarked declaration or a marked declaration with no members does
not require any recursive classifier or substitution assumption. -/
-- spec: types.class.copy.param core.ctx.own.cell
theorem unmarked (P : Program) (name : String) (args : List Ty) (is : List KTm) (es : List Kernel.Ev)
    {fields} (found : Members P name args es false fields) :
    isCopy P (.named name args is es) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨mark, _, m, h, _⟩ := (declaration P name args is es 63).mp yes
  have no := (unique found m).1.trans h
  contradiction

-- spec: types.class.copy.param core.ctx.own.cell
theorem empty (P : Program) (name : String) (args : List Ty) (is : List KTm) (es : List Kernel.Ev)
    {mark} (found : Members P name args es mark []) :
    isCopy P (.named name args is es) = mark := by
  apply Bool.eq_iff_iff.mpr
  rw [isCopy, declaration]
  constructor
  · rintro ⟨_, _, m, h, _⟩
    exact (unique found m).1.trans h
  · intro yes
    exact ⟨mark, [], found, yes, by simp⟩

/-- Both markings occur on a union with two nullary variants. -/
-- spec: types.class.copy.param core.ctx.own.cell
theorem union_witness (P : Program) (mark : Bool) :
    let d : EnumDecl := {name := "U", union := true, copy := mark, variants := [("A", []), ("B", [])]}
    let Q := {P with structs := [], enums := [d]}
    isCopy Q (.named "U" [] [] []) = mark := by
  intro d Q
  apply empty
  exact Members.variants (P := Q) d rfl rfl

structure Application where
  name : String
  args : List Ty
  indices : List KTm
  evidence : List Kernel.Ev

-- spec: types.class.copy.param core.ctx.own.cell
def stage (P : Program) : Stage {i : Application // Domain P i.name i.args i.evidence} Bool Empty where
  valid i b := b = true ↔ Valid P i.val.name i.val.args i.val.evidence
  rejects _ e := nomatch e
  check i := .ok (isCopy P (.named i.val.name i.val.args i.val.indices i.val.evidence))
  accepts i b := by
    simp only [Except.ok.injEq, ← kernel P i.val.name i.val.args i.val.indices i.val.evidence i.property]
    exact Bool.eq_iff_iff.trans ⟨Iff.symm, Iff.symm⟩
  errors _ e := nomatch e

end Reference.Validity.NominalCopy
