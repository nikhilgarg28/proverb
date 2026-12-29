import Reference.Validity.OrderRelation

/-! Option and Result have specified variant precedences. The
implementation never consults a declaration index. -/
namespace Reference.Validity.VariantOrder
open Reference.Validity.Structural EquivalenceLibrary ModelOrder OrderRelation Equality

variable {A B : Type} {p r : A → A → Prop} {q s : B → B → Prop}

-- spec: gen.std.ordering gen.std.logical
def sumLe (p : A → A → Prop) (q : B → B → Prop) : Sum A B → Sum A B → Prop
  | .inl a,.inl b => p a b
  | .inl _,.inr _ => True
  | .inr _,.inl _ => False
  | .inr x,.inr y => q x y

-- spec: gen.std.ordering gen.std.logical
theorem sum_weak (l : Weak r p) (k : Weak s q) :
    Weak (result ⟨A,r⟩ ⟨B,s⟩).rel (sumLe p q) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro a b
    cases a <;> cases b <;> simp [result]
    · exact l.symm _ _
    · exact k.symm _ _
  · intro a b c
    cases a <;> cases b <;> cases c <;> simp [result]
    · exact l.trans _ _ _
    · exact k.trans _ _ _
  · intro a b c
    cases a <;> cases b <;> cases c <;> simp [sumLe]
    · exact l.transitive _ _ _
    · exact k.transitive _ _ _
  · intro a b
    cases a <;> cases b <;> simp [result,sumLe,l.tie,k.tie]

-- spec: gen.std.ordering gen.std.logical
theorem sum_total (l : Total r p) (k : Total s q) :
    Total (result ⟨A,r⟩ ⟨B,s⟩).rel (sumLe p q) := by
  refine extend (sum_weak (OrderRelation.inherited l) (OrderRelation.inherited k)) ?_ ?_
  · intro a b
    cases a <;> cases b <;> simp [sumLe]
    · exact l.total _ _
    · exact k.total _ _
  · intro a b
    cases a <;> cases b <;> simp [sumLe]
    · exact l.le_decidable _ _
    · exact k.le_decidable _ _

-- spec: gen.std.ordering
def tag : Option A → Sum Unit A
  | none => .inl ()
  | some a => .inr a

-- spec: gen.std.ordering gen.std.logical
def optionLe (p : A → A → Prop) (a b : Option A) : Prop :=
  sumLe (fun _ _ => True) p (tag a) (tag b)

-- spec: gen.std.ordering gen.std.logical
theorem unitOrder : Total (fun _ _ : Unit => True) (fun _ _ => True) :=
  ⟨⟨⟨⟨fun _ _ h => h,fun _ _ _ h _ => h⟩,fun _ => True.intro⟩,fun _ => True.intro,
    fun _ _ _ h _ => h,fun _ _ => .inl True.intro,fun _ _ => by simp⟩,
    fun _ _ => .inl True.intro⟩

-- spec: gen.std.ordering gen.std.logical gen.std.equality
theorem option_rel (a b : Option A) :
    (option ⟨A,r⟩).rel a b ↔
      (result ⟨Unit,fun _ _ => True⟩ ⟨A,r⟩).rel (tag a) (tag b) := by
  cases a <;> cases b <;> exact Iff.rfl

-- spec: gen.std.ordering gen.std.logical
theorem option_laws {g : OrderRelation.Grade} (law : Laws r p g) :
    Laws (option ⟨A,r⟩).rel (optionLe p) g := by
  cases g with
  | partialOrd => exact pull_weak tag (sum_weak (OrderRelation.inherited unitOrder) law) option_rel
  | ord => exact TupleOrder.pull tag (sum_total unitOrder law) option_rel

-- spec: gen.std.ordering
def resultCmp (cmp : A → A → Option Ordering) (err : B → B → Option Ordering) :
    Sum A B → Sum A B → Option Ordering
  | .inl a,.inl b => cmp a b
  | .inr a,.inr b => err a b
  | .inl _,.inr _ => some .lt
  | .inr _,.inl _ => some .gt

-- spec: gen.std.ordering
def optionCmp (cmp : A → A → Option Ordering) (a b : Option A) :=
  resultCmp (fun _ _ => some .eq) cmp (tag a) (tag b)

-- spec: gen.std.ordering
theorem precedence (cmp : A → A → Option Ordering) (err : B → B → Option Ordering)
    (x : A) (y : B) :
    optionCmp cmp none (some x) = some .lt ∧ optionCmp cmp (some x) none = some .gt ∧
    resultCmp cmp err (.inl x) (.inr y) = some .lt ∧
    resultCmp cmp err (.inr y) (.inl x) = some .gt :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: gen.std.ordering
theorem payload (cmp : A → A → Option Ordering) (err : B → B → Option Ordering)
    (x y : A) (a b : B) :
    optionCmp cmp none none = some .eq ∧ optionCmp cmp (some x) (some y) = cmp x y ∧
    resultCmp cmp err (.inl x) (.inl y) = cmp x y ∧
    resultCmp cmp err (.inr a) (.inr b) = err a b :=
  ⟨rfl,rfl,rfl,rfl⟩

variable {R S M X Y Z : Type} {v : View R S M} {w : View X Y Z} {g : OrderRelation.Grade}
    (a : Method v g) (b : Method w g)

-- spec: gen.std.ordering gen.std
theorem option_agrees (x y : Option R) :
    DescribesResult (optionLe a.le) ((optional v).model ((optional v).snap x))
      ((optional v).model ((optional v).snap y)) (optionCmp a.cmp x y) := by
  cases x <;> cases y
  · exact ⟨True.intro,True.intro⟩
  · exact ⟨True.intro,id⟩
  · exact ⟨True.intro,id⟩
  · exact reindex (a.agrees _ _) Iff.rfl Iff.rfl

-- spec: gen.std.ordering gen.std
theorem result_agrees (x y : Sum R X) :
    DescribesResult (sumLe a.le b.le) ((outcome v w).model ((outcome v w).snap x))
      ((outcome v w).model ((outcome v w).snap y)) (resultCmp a.cmp b.cmp x y) := by
  cases x <;> cases y
  · exact reindex (a.agrees _ _) Iff.rfl Iff.rfl
  · exact ⟨True.intro,id⟩
  · exact ⟨True.intro,id⟩
  · exact reindex (b.agrees _ _) Iff.rfl Iff.rfl

-- spec: gen.std.ordering gen.std
def optionMethod : Method (optional v) g where
  le := optionLe a.le
  cmp := optionCmp a.cmp
  parent := optional_needs v g.parent a.parent
  laws := option_laws a.laws
  agrees := option_agrees a

-- spec: gen.std.ordering gen.std
def resultMethod : Method (outcome v w) g where
  le := sumLe a.le b.le
  cmp := resultCmp a.cmp b.cmp
  parent := outcome_needs v w g.parent a.parent b.parent
  laws := by
    cases g with
    | partialOrd => exact sum_weak a.laws b.laws
    | ord => exact sum_total a.laws b.laws
  agrees := result_agrees a b

end Reference.Validity.VariantOrder
