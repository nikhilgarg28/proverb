import Reference.Validity.StrategyFind

/-! In ordinary preorder an if precedes its condition. For split,
finish the condition first, then the enclosing if, then its arms. -/
namespace Reference.Validity.SplitOrder
open StrategyTerm StrategyFind

-- spec: logic.strategy.steps
def priority : Source → List Source
  | .leaf _ => []
  | .pair _ l r => priority l ++ priority r
  | .fork .matchList c a b => priority c ++ priority a ++ priority b
  | .fork .ifThen c a b => priority c ++ (c :: (priority a ++ priority b))

-- spec: logic.strategy.steps
def pick : Source → Option Source
  | .leaf _ => none
  | .pair _ l r => next (pick l) fun _ => pick r
  | .fork .matchList c a b => next (pick c) fun _ => next (pick a) fun _ => pick b
  | .fork .ifThen c _ _ => next (pick c) fun _ => some c

-- spec: logic.strategy.steps
theorem leftmost (xs ys : List Source) :
    next xs.head? (fun _ => ys.head?) = (xs ++ ys).head? := by cases xs <;> rfl

-- spec: logic.strategy.steps
theorem first (t : Source) : pick t = (priority t).head? := by
  induction t with
  | leaf => rfl
  | pair _ l r hl hr => rw [pick,priority,hl,hr,leftmost]
  | fork k c a b hc ha hb =>
    cases k with
    | ifThen =>
      rw [pick,priority,hc,← leftmost]
      rfl
    | matchList => rw [pick,priority,List.append_assoc,hc,ha,hb,leftmost,leftmost]

-- spec: logic.strategy.steps
theorem found (t c : Source) : pick t = some c ↔ ∃ rest, priority t = c :: rest := by
  rw [first]; cases priority t <;> simp

-- spec: logic.strategy.steps
theorem missing (t : Source) : pick t = none ↔ priority t = [] := by
  rw [first]; cases priority t <;> simp

-- spec: logic.strategy.steps
theorem present (t c : Source) :
    c ∈ priority t ↔ ∃ a b, Tree.fork .ifThen c a b ∈ order t := by
  induction t with
  | leaf => simp [priority,order]
  | pair op l r hl hr =>
    simp only [priority,order,List.mem_append,hl,hr,List.mem_cons,reduceCtorEq,false_or]
    simp only [exists_or]
  | fork k d a b hc ha hb =>
    cases k <;> simp only [priority,order,List.mem_append,hc,ha,hb,List.mem_cons,
      Tree.fork.injEq,exists_or,reduceCtorEq,true_and,false_and,false_or]
    all_goals simp [or_assoc,or_left_comm]

-- spec: logic.strategy.steps
theorem absent (t : Source) :
    pick t = none ↔ ∀ c a b, Tree.fork .ifThen c a b ∉ order t := by
  rw [missing]
  constructor
  · intro no c a b mem
    have h := (present t c).mpr ⟨a,b,mem⟩
    rw [no] at h; contradiction
  · intro no
    cases h : priority t with
    | nil => rfl
    | cons c rest =>
      obtain ⟨a,b,mem⟩ := (present t c).mp (by rw [h]; exact .head _)
      exact False.elim (no c a b mem)

-- spec: logic.strategy.steps
theorem condition (c a b d : Source) (inside : pick c = some d) :
    pick (.fork .ifThen c a b) = some d := by rw [pick,inside]; rfl

end Reference.Validity.SplitOrder
