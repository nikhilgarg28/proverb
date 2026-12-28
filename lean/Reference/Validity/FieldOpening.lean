import Reference.Validity.TupleBuild

/-! One level of a place path. At an ancestor the selected field
is the first segment below that level, even for a deeper write. A
path lists exactly the enclosing records traversed by the access. -/
namespace Reference.Validity.FieldOpening
open TupleReads TupleValues SignatureRefs
open VersionRead (refs)

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
structure Level where
  fields : List Field
  index : Nat

-- spec: values.open.dependent types.tuple.dependent
inductive Action where
  | move | assign | exclusive | read | shared

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
def Mentions (level : Level) :=
  ∃ x ∈ level.fields, ∃ u ∈ refs x.type, u.root = .slot level.index

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
def used (level : Level) := level.fields.any fun x =>
  (refs x.type).any fun u => u.root == .slot level.index

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
theorem mentioned (l : Level) : used l = true ↔ Mentions l := by
  simp only [used,Mentions,List.any_eq_true,beq_iff_eq]

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
theorem sibling {l : Level} (ok : TupleScope.Valid e [] l.fields) (m : Mentions l) :
    ∃ pre x post, l.fields = pre ++ x :: post ∧ l.index < pre.length ∧
      ∃ u ∈ refs x.type, u.root = .slot l.index := by
  obtain ⟨x,h,u,g,p⟩ := m
  obtain ⟨pre,post,q⟩ := List.append_of_mem h
  refine ⟨pre,x,post,q,?_,u,g,p⟩
  simpa only [List.nil_append] using TupleScope.earlier_only e ok q g p

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
def Opens (a : Action) (l : Level) :=
  a = .move ∨ ((a = .assign ∨ a = .exclusive) ∧ Mentions l)

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
def required : Action → Level → Bool
  | .move,_ => true
  | .assign,l | .exclusive,l => used l
  | .read,_ | .shared,_ => false

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
theorem opens (a : Action) (l : Level) : required a l = true ↔ Opens a l := by
  cases a <;> simp [required,Opens,mentioned]

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
def path (a : Action) (levels : List Level) := levels.map (required a)

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
def Valid (a : Action) (levels : List Level) (out : List Bool) :=
  Each (fun l b => b = true ↔ Opens a l) levels out

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
theorem checked (a : Action) (levels : List Level) (out : List Bool) :
    path a levels = out ↔ Valid a levels out := by
  constructor
  · rintro rfl
    induction levels with
    | nil => exact .nil
    | cons x xs ih => exact .cons (opens ..) ih
  · intro h
    induction h with
    | nil => rfl
    | @cons x b _ _ h _ ih =>
      have eq : required a x = b := by
        have iff := (opens a x).trans h.symm
        cases e : required a x <;> cases b <;> simp_all
      change required a x :: _ = b :: _
      rw [eq]; exact congrArg (b :: ·) ih

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
def stage (a : Action) : Stage (List Level) (List Bool) Unit where
  valid := Valid a
  rejects _ _ := False
  check levels := .ok (path a levels)
  accepts levels out := by rw [Except.ok.injEq,checked]
  errors _ _ := by simp

-- spec: values.open.dependent types.tuple.dependent core.check.call.part
theorem nested (pre post : List Level) (l : Level) :
    (path .exclusive (pre ++ l :: post))[pre.length]? = some true ↔ Mentions l := by
  simp only [path,List.getElem?_map,List.getElem?_append_right (Nat.le_refl pre.length),
    Nat.sub_self,List.getElem?_cons_zero,Option.map_some,Option.some.injEq,required,mentioned]

-- spec: values.open.dependent types.tuple.dependent
theorem writes (levels : List Level) : path .assign levels = path .exclusive levels := by
  induction levels with
  | nil => rfl
  | cons x xs ih => exact congrArg (used x :: ·) ih

end Reference.Validity.FieldOpening
