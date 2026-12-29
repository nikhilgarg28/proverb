import Reference.Validity.StrategyTerm

/-! Start with the ordered context available to a hole at this site.
Each captured fact keeps its identity, even if two say the same thing.
Observation describes the already evaluated proposition. A strategy
receives whole facts before any reasoning from their parts. -/
namespace Reference.Validity.StrategyGoal
open StrategyTerm

-- spec: logic.strategy.goal
structure Fact where
  id : Nat
  proposition : Source

-- spec: logic.strategy.goal
structure Hole where
  due : Source
  oldestFirst : List Fact

-- spec: logic.strategy.goal logic.strategy.term
structure Goal where
  proposition : Source
  facts : List Fact

-- spec: logic.strategy.goal logic.strategy.term
def want (g : Goal) := describe [] g.proposition
-- spec: logic.strategy.goal logic.strategy.term
def says (f : Fact) := describe [] f.proposition

-- spec: logic.strategy.goal
def present (h : Hole) : Goal := ⟨h.due,h.oldestFirst.reverse⟩

-- spec: logic.strategy.goal
inductive Put : List Fact → List Fact → Prop where
  | empty : Put [] []
  | add : Put older shown → Put (older ++ [f]) (f :: shown)

-- spec: logic.strategy.goal
theorem order (older shown : List Fact) :
    older.reverse = shown ↔ Put older shown := by
  constructor
  · intro eq
    have h : Put shown.reverse shown := by
      clear eq
      induction shown with
      | nil => exact .empty
      | cons _ _ ih => rw [List.reverse_cons]; exact .add ih
    rw [← eq,List.reverse_reverse] at h
    exact eq ▸ h
  · intro h
    induction h with
    | empty => rfl
    | add _ ih => simp [ih]

-- spec: logic.strategy.goal
def Valid (h : Hole) (g : Goal) :=
  g.proposition = h.due ∧ Put h.oldestFirst g.facts

-- spec: logic.strategy.goal
theorem presented (h : Hole) (g : Goal) : present h = g ↔ Valid h g := by
  cases g; simp [present,Valid,← order,eq_comm]

-- spec: logic.strategy.goal
def stage : Stage Hole Goal Empty :=
  ⟨Valid,fun _ _ => False,fun h => .ok (present h),
    fun h g => by simp only [Except.ok.injEq,presented],fun _ e => nomatch e⟩

-- spec: logic.strategy.goal logic.strategy.term
theorem wanted (h : Hole) (t : Term) : want (present h) = t ↔ Describes [] h.due t :=
  described ..

-- spec: logic.strategy.goal logic.strategy.term
theorem stated (f : Fact) (t : Term) : says f = t ↔ Describes [] f.proposition t :=
  described ..

-- spec: logic.strategy.goal
theorem membership (h : Hole) (f : Fact) :
    f ∈ (present h).facts ↔ f ∈ h.oldestFirst := by simp [present]

-- spec: logic.strategy.goal logic.strategy.term
theorem whole (h : Hole) (i : Nat) (p q : Source) :
    let f : Fact := ⟨i,.pair .both p q⟩
    let g := present {h with oldestFirst := h.oldestFirst ++ [f]}
    g.facts = f :: (present h).facts ∧
      g.facts.map says = .pair .both (describe [] p) (describe [] q) :: (present h).facts.map says ∧
      want g = want (present h) := by simp [present,want,says,describe]

-- spec: logic.strategy.goal
theorem newest (h : Hole) (x y : Fact) :
    (present {h with oldestFirst := h.oldestFirst ++ [x,y]}).facts =
      y :: x :: (present h).facts := by simp [present]

-- spec: logic.strategy.goal
theorem loop (older : List Fact) (guard : Source) (i : Nat) :
    let g := present ⟨guard,older ++ [⟨i,guard⟩]⟩
    g.facts.head? = some ⟨i,guard⟩ ∧ want g = says ⟨i,guard⟩ := by
  simp [present,says,want]

end Reference.Validity.StrategyGoal
