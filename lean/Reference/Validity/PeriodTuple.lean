import Reference.Validity.PeriodUse
import Reference.Validity.PeriodLaws
import Reference.Validity.AliasBinder

/-! Grouping of a resolved place whose tuple components implement the scope traits. Binary branching represents an ordered nonempty tuple layout. The tuple predicate is independent of source parentheses. Each leaf contributes one position in the component order. -/
namespace Reference.Validity.PeriodTuple
open AliasKeys PeriodSchedule

-- spec: ops.using.period.one ops.using.head
inductive Shape where
  | leaf (c : Component)
  | parts (left right : Shape)

-- spec: ops.using.period.one ops.using.head
def flatten : Shape → List Component
  | .leaf c => [c]
  | .parts l r => flatten l ++ flatten r

-- spec: ops.using.period.one ops.using.head
inductive Layout : Shape → List Component → Prop where
  | leaf : Layout (.leaf x) [x]
  | append : Layout l xs → Layout r ys → Layout (.parts l r) (xs ++ ys)

-- spec: ops.using.period.one ops.using.head
theorem layout (s : Shape) (xs : List Component) : flatten s = xs ↔ Layout s xs := by
  constructor
  · rintro rfl
    induction s with
    | leaf => exact .leaf
    | parts _ _ a b => exact .append a b
  · intro h
    induction h with
    | leaf => rfl
    | append _ _ a b => rw [flatten,a,b]

-- spec: ops.using.period.one ops.using.head
def stage : Stage Shape (List Component) Unit where
  check s := .ok (flatten s)
  valid := Layout
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,layout]
  errors _ _ := by simp

-- spec: ops.using.period.one ops.using.head
def pipeline (o : Policy) := stage.thenDo (PeriodSchedule.stage o)

-- spec: ops.using.period.one ops.using.head
theorem expanded (o : Policy) (h : Layout s xs) :
    (pipeline o).check s = .ok (plan o xs) := by
  rw [Stage.accepts]
  exact ⟨xs,h,(planned ..).mp rfl⟩

-- spec: ops.using.period.one ops.using.head
theorem regroup (o : Policy) (a b c : Shape) :
    (pipeline o).check (.parts (.parts a b) c) =
      (pipeline o).check (.parts a (.parts b c)) := by
  rw [expanded o ((layout ..).mp rfl),expanded o ((layout ..).mp rfl)]
  simp [flatten,List.append_assoc]

-- spec: ops.using.period.one ops.using.head
theorem pair (o : Policy) :
    (pipeline o).check (.parts (.leaf (.during 3)) (.leaf (.duringMut 3))) =
      .ok (plan o [.during 3,.duringMut 3]) := rfl

-- spec: ops.using.period.one ops.using.period.key
theorem single (o : Policy) :
    let xs := [Component.during 3,.duringMut 3,.during 3]
    (plan o xs).permissions = [.period 3] ∧
      (AliasBinder.pipeline (.single 8)).check xs = .ok ⟨[.period 3],[(.period 3,8)]⟩ :=
  ⟨rfl,rfl⟩

-- spec: ops.using.period.one ops.using.deed
theorem stored :
    let xs := [Component.during 7,.during 7]
    groups xs = [.period 7] ∧
      (PeriodUse.stage (fun _ => some 8) (.period 7)).check .borrow =
        .ok (PeriodUse.write (fun _ => some 8) (.period 7) (some 8)) := ⟨rfl,rfl⟩

-- spec: ops.using.period.one ops.using.deed
theorem away :
    let s : PeriodUse.Store := fun _ => some 8
    let x : PeriodSlots.Slot := ⟨0,.during 7⟩
    let y : PeriodSlots.Slot := ⟨1,.during 7⟩
    ((PeriodUse.stage s (PeriodSlots.key x)).check .move >>= fun mid =>
      (PeriodUse.stage mid (PeriodSlots.key y)).check .borrow) = .error () := rfl

end Reference.Validity.PeriodTuple
