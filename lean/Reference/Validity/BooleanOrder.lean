import Reference.Validity.ModelOrder

/-! The two-element order as a joint instance of the runtime and
logical contracts. The boolean result contract is checked only after
the comparison has produced its answer. -/
namespace Reference.Validity.BooleanOrder
open Reference.Validity.Structural StructuralLibrary Equality ModelOrder

-- spec: gen.std.bool
def view := scalar (id : Bool → Bool)

-- spec: gen.std.bool gen.std.logical logic.eq.equiv
def before (a b : Bool) : Prop := a = true → b = true

-- spec: gen.std.bool gen.std.logical
theorem cases_le : Cases before := by
  intro a b
  cases a <;> cases b <;> simp [before]

-- spec: gen.std.bool gen.std.logical
theorem total : Total view.rel before where
  le_decidable := cases_le
  toEquivLaws := (primitive 1).2.2.2.1.relation
  reflexive _ := id
  transitive _ _ _ ab bc := fun h => bc (ab h)
  total a b := by cases a <;> cases b <;> simp [before]
  tie a b := by cases a <;> cases b <;> simp [before,view,scalar]

-- spec: gen.std.bool
def cmp (a b : Bool) : Ordering :=
  if view.eq a b then .eq else if b then .lt else .gt

-- spec: gen.std.bool gen.std logic.eq.equiv
theorem ordered : Ordered view before cmp where
  parent := (primitive 1).2.2.2.1.toParent
  model := total
  agrees a b := by cases a <;> cases b <;> simp [view,scalar,cmp,before,Describes]

-- spec: gen.std.bool gen.std logic.eq.equiv
theorem agreement (a b : Bool) :
    (cmp a b = .eq ↔ view.eq a b = true) ∧
    (view.eq a b = true ↔ a = b) ∧
    (cmp a b = .lt ↔ a = false ∧ b = true) ∧
    (cmp a b = .gt ↔ a = true ∧ b = false) := by
  refine ⟨(ModelOrder.comparison _ _ _ ordered a b).1,
    Structural.comparison view (primitive 1).2.2.2.1 a b,?_⟩
  cases a <;> cases b <;> simp [cmp,view,scalar]

-- spec: gen.std.bool gen.std
def partialCmp (a b : Bool) : Option Ordering := some (cmp a b)

-- spec: gen.std.bool gen.std
theorem implementations :
    Needs view .partialEq ∧ Needs view .eq ∧
    (∀ a b, ∃ d, partialCmp a b = some d ∧ Describes before a b d) ∧
    Ordered view before cmp :=
  ⟨inherited view ordered.parent,ordered.parent,
    fun a b => ⟨cmp a b,rfl,ordered.agrees a b⟩,ordered⟩

-- spec: gen.std.bool logic.eq.equiv
def less (args : Bool × Bool) : Except Unit Bool :=
  .ok (decide (partialCmp args.1 args.2 = some .lt))

-- spec: gen.std.bool logic.eq.equiv
theorem less_iff (args : Bool × Bool) (b : Bool) :
    less args = .ok b ↔ (b = true ↔ before args.1 args.2 ∧ ¬ before args.2 args.1) := by
  rcases args with ⟨x,y⟩
  cases x <;> cases y <;> cases b <;> simp [less,partialCmp,cmp,view,scalar,before]

-- spec: gen.std.bool
def compareStage : Stage (Bool × Bool) Bool Unit :=
  Stage.ofDecision less (fun args b => b = true ↔ before args.1 args.2 ∧ ¬ before args.2 args.1)
    less_iff

-- spec: gen.std.bool
def contractStage : Stage Bool Bool Unit where
  check x := if x then .ok x else .error ()
  valid x b := x = true ∧ b = x
  rejects x _ := x = false
  accepts x b := by cases x <;> cases b <;> simp
  errors x e := by cases x <;> cases e <;> simp

-- spec: gen.std.bool
def pipeline : Stage (Bool × Bool) Bool (Sum Unit Unit) :=
  compareStage.thenDo contractStage

-- spec: gen.std.bool
theorem ensures (x y out : Bool) :
    pipeline.check (x,y) = .ok out ↔ x = false ∧ y = true ∧ out = true := by
  rw [Stage.accepts]
  change (∃ b, (b = true ↔ before x y ∧ ¬ before y x) ∧ b = true ∧ out = b) ↔ _
  cases x <;> cases y <;> simp [before]

-- spec: gen.std.bool
theorem refuted (x y : Bool) (e : Sum Unit Unit) :
    pipeline.check (x,y) = .error e ↔ (x = true ∨ y = false) ∧ e = .inr () := by
  rw [Stage.errors]
  cases e with
  | inl u =>
    change (¬ ∃ b, b = true ↔ before x y ∧ ¬ before y x) ↔ _
    cases x <;> cases y <;> simp [before]
  | inr u =>
    change (∃ b, (b = true ↔ before x y ∧ ¬ before y x) ∧ b = false) ↔ _
    cases x <;> cases y <;> simp [before]

-- spec: gen.std.bool
theorem order : pipeline.check (false,true) = .ok true := rfl

-- spec: gen.std.bool
theorem wrong : pipeline.check (true,false) = .error (.inr ()) := rfl

end Reference.Validity.BooleanOrder
