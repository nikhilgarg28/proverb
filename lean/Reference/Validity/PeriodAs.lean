import Reference.Validity.Stage

/-! The delimiter parser supplies a balanced token tree up to the opening brace of the body. Contents of nested groups are kept verbatim. Only the first outer as can start the optional pattern. -/
namespace Reference.Validity.PeriodAs
-- spec: ops.using.as
inductive Delimiter where
  | paren | bracket | brace

-- spec: ops.using.as
inductive Token where
  | word (id : Nat)
  | group (d : Delimiter) (inside : List Token)
  | asMark

-- spec: ops.using.as
structure Parts where
  head : List Token
  pattern : Option (List Token)

-- spec: ops.using.as
def split : List Token → Parts
  | [] => ⟨[],none⟩
  | .asMark :: xs => ⟨[],some xs⟩
  | t :: xs => let p := split xs; ⟨t :: p.head,p.pattern⟩

-- spec: ops.using.as
def Exact (xs : List Token) (o : Parts) :=
  Token.asMark ∉ o.head ∧ xs = o.head ++ (match o.pattern with
    | none => []
    | some rest => .asMark :: rest)

-- spec: ops.using.as
theorem correct (xs : List Token) : Exact xs (split xs) := by
  induction xs with
  | nil => exact ⟨by simp [split],rfl⟩
  | cons t xs ih =>
    cases t with
    | asMark => exact ⟨by simp [split],rfl⟩
    | word | group => simp [split,Exact,ih.1,ih.2.symm]

-- spec: ops.using.as
theorem first (pre : List Token) (p : Option (List Token)) (free : Token.asMark ∉ pre) :
    split (pre ++ (match p with | none => [] | some rest => .asMark :: rest)) =
      ⟨pre,p⟩ := by
  induction pre with
  | nil => cases p <;> rfl
  | cons t xs ih =>
    simp only [List.mem_cons,not_or] at free
    cases t with
    | asMark => exact (free.1 rfl).elim
    | word | group => simp only [List.cons_append,split,ih free.2]

-- spec: ops.using.as
theorem exact_split (xs : List Token) (o : Parts) :
    split xs = o ↔ Exact xs o := by
  constructor
  · rintro rfl; exact correct xs
  · rintro ⟨free,rfl⟩; exact first _ _ free

-- spec: ops.using.as
def stage : Stage (List Token) Parts Unit where
  check xs := .ok (split xs)
  valid := Exact
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,exact_split]
  errors _ _ := by simp

-- spec: ops.using.as
theorem nested (d : Delimiter) (inside after : List Token) :
    stage.check [.group d inside] = .ok ⟨[.group d inside],none⟩ ∧
    stage.check (.word 0 :: .group d inside :: .asMark :: after) =
      .ok ⟨[.word 0,.group d inside],some after⟩ := ⟨rfl,rfl⟩

-- spec: ops.using.as
theorem cast :
    stage.check [.word 0,.group .bracket [.word 1,.asMark,.word 2],.asMark,.word 3] =
      .ok ⟨[.word 0,.group .bracket [.word 1,.asMark,.word 2]],some [.word 3]⟩ := rfl

-- spec: ops.using.as
theorem name :
    stage.check [.word 0,.asMark,.word 1] = .ok ⟨[.word 0],some [.word 1]⟩ := rfl

-- spec: ops.using.as
theorem no_fallback (head tail : List Token) (noMark : Token.asMark ∉ head)
    (pattern : Stage (List Token) T E) (bad : pattern.rejects tail e) :
    ∀ o, stage.valid (head ++ .asMark :: tail) o →
      o.head = head ∧ o.pattern = some tail ∧ ¬ ∃ t, pattern.valid tail t := by
  intro o ok
  have h := (exact_split _ _).mpr ok
  have eq := h.symm.trans (first head (some tail) noMark)
  rw [eq]
  exact ⟨rfl,rfl,fun ⟨_,t⟩ => pattern.exclusive t bad⟩

end Reference.Validity.PeriodAs
