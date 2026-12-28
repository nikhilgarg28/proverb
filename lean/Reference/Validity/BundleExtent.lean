import Reference.Validity.Traversal

/-! Block and statement identities denote resolved lexical scopes. A jump carries the scopes it crosses, from the inside out. The elaborator receives a path starting at acquisition. It must cover the entire prefix up to the first crossing, including paths with no use at all. -/
namespace Reference.Validity.BundleExtent
-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
inductive Scope where
  | statement (id : Nat)
  | block (id : Nat)
  deriving DecidableEq

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
inductive Jump where
  | breakLoop | continueLoop | propagate | asm
  deriving DecidableEq

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
inductive Event where
  | usePart (slot : Nat)
  | other
  | endOf (scope : Scope)
  | jump (why : Jump) (crossed : List Scope)
  | returning (dependencies : List Nat)
  deriving DecidableEq

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def Crosses (s : Scope) : Event → Prop
  | .endOf x => s = x
  | .jump _ xs => s ∈ xs
  | .returning _ => True
  | _ => False

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def leaves (s : Scope) : Event → Bool
  | .endOf x => decide (s = x)
  | .jump _ xs => xs.contains s
  | .returning _ => true
  | _ => false

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
theorem crossing (s : Scope) (e : Event) : leaves s e = true ↔ Crosses s e := by
  cases e <;> simp [leaves,Crosses]

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
structure Span where
  live : List Event
  boundary : Option Event
  rest : List Event

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def restAt (e : Event) (tail : List Event) : Span := ⟨[],some e,tail⟩

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def keep (e : Event) (q : Span) := {q with live := e :: q.live}

variable (s : Scope)

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def splitAt : List Event → Span
  | [] => ⟨[],none,[]⟩
  | e :: es => if leaves s e then restAt e es else keep e (splitAt es)

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def Stays (es : List Event) := ∀ e ∈ es, ¬Crosses s e

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def Valid (es : List Event) (q : Span) :=
  Stays s q.live ∧ match q.boundary with
    | some e => Crosses s e ∧ es = q.live ++ e :: q.rest
    | none => es = q.live ∧ q.rest = []

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
theorem exact_prefix (es : List Event) : Valid s es (splitAt s es) := by
  induction es with
  | nil => exact ⟨by simp [Stays,splitAt],rfl,rfl⟩
  | cons e es ih =>
    rw [splitAt]
    split
    · exact ⟨by simp [Stays,restAt],(crossing ..).mp (by assumption),rfl⟩
    · rename_i no
      refine ⟨?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨fun h => no ((crossing ..).mpr h),ih.1⟩
      · have h := ih.2
        cases eq : (splitAt s es).boundary <;> simp only [keep,eq,List.cons_append,List.cons.injEq,true_and] at h ⊢ <;> exact h

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
theorem extend (pre tail : List Event) (a : Stays s pre) :
    splitAt s (pre ++ tail) =
      {splitAt s tail with live := pre ++ (splitAt s tail).live} := by
  induction pre with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨no,h⟩ := List.forall_mem_cons.mp a
    rw [List.cons_append,splitAt,ite_eq_right (fun x => no ((crossing ..).mp x)),ih h]
    rfl

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
theorem located (es : List Event) (q : Span) : splitAt s es = q ↔ Valid s es q := by
  constructor
  · rintro rfl; exact exact_prefix ..
  · rcases q with ⟨pre,_|e,tail⟩ <;> simp only [Valid]
    · rintro ⟨h,eq,rfl⟩
      subst es
      have a := extend s pre [] h
      simpa only [List.append_nil,splitAt] using a
    · rintro ⟨h,x,rfl⟩
      rw [extend s pre _ h,splitAt,ite_eq_left ((crossing ..).mpr x)]
      simp [restAt]

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def stage : Stage (List Event) Span Unit where
  check es := .ok (splitAt s es)
  valid := Valid s
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,located]
  errors _ _ := by simp

end Reference.Validity.BundleExtent
