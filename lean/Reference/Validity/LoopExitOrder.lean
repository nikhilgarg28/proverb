import Reference.Validity.LoopExitUse
import Reference.Validity.JoinFactExamples

/-! The exit table keeps each comparison as written. Only after
lookup do we read its opposite. The operands in these cases are
bounded unsigned integers, compared by their natural values. -/
namespace Reference.Validity.LoopExitOrder
open LoopExitGuard LoopExitUse JoinFactExamples JoinFactWhile JoinFactFresh

-- spec: logic.facts.loop-exit
inductive Test where
  | lt | gt | le | ge | ne | eq
  deriving DecidableEq

-- spec: logic.facts.loop-exit
def eval (x y : Nat) : Test → Bool
  | .lt => decide (x < y)
  | .gt => decide (y < x)
  | .le => decide (x ≤ y)
  | .ge => decide (y ≤ x)
  | .ne => decide (x ≠ y)
  | .eq => decide (x = y)

-- spec: logic.facts.loop-exit
def dual : Test → Test
  | .lt => .ge
  | .gt => .le
  | .le => .gt
  | .ge => .lt
  | .ne => .eq
  | .eq => .ne

-- spec: logic.facts.loop-exit logic.hole.fact
theorem complement (x y : Nat) (t : Test) : eval x y (dual t) = !(eval x y t) := by
  rw [Bool.eq_iff_iff]
  cases t <;> simp [eval,dual]

-- spec: logic.facts.loop-exit
def key : Test → Fact
  | .lt => both 20 (name 1) (name 2)
  | .gt => both 21 (name 1) (name 2)
  | .le => both 22 (name 1) (name 2)
  | .ge => both 23 (name 1) (name 2)
  | .ne => both 24 (name 1) (name 2)
  | .eq => both 25 (name 1) (name 2)

-- spec: logic.facts.loop-exit
theorem distinct (t u : Test) (h : key t = key u) : t = u := by
  cases t <;> cases u <;> first | rfl | cases h

-- spec: logic.facts.loop-exit
def compareAt (inverted : Bool) (t answer : Test) : Except Failure Unit :=
  let p := Guard.atom (key t)
  let g := if inverted then Guard.neg p else p
  let q := if answer = t then p else if answer = dual t then Guard.neg p else Guard.atom (key answer)
  useAt anyScope g ⟨[falseEdge (tree g) [],⟨.back,[.write (place 1)]⟩],[],q⟩

set_option maxHeartbeats 1200000 in
-- spec: logic.facts.loop-exit logic.hole.fact
theorem verdict (inv : Bool) (t a : Test) :
    compareAt inv t a = .ok () ↔ a = (if inv then t else dual t) := by
  cases inv <;> cases t <;> cases a <;> constructor <;> intro h <;> first | rfl | cases h

-- spec: logic.facts.loop-exit logic.hole.fact
theorem holds (x y : Nat) (inv : Bool) (t a : Test) (h : compareAt inv t a = .ok ())
    (guard : (if inv then !(eval x y t) else eval x y t) = false) :
    eval x y a = true := by
  obtain rfl := (verdict ..).mp h
  cases inv <;> simp_all [complement]

-- spec: logic.facts.loop-exit
theorem ge_negated : compareAt true .ge .ge = .ok () := rfl
-- spec: logic.facts.loop-exit
theorem different : compareAt false .ne .eq = .ok () := rfl
-- spec: logic.facts.loop-exit
theorem ge : compareAt false .ge .lt = .ok () := rfl
-- spec: logic.facts.loop-exit
theorem lt : compareAt false .lt .ge = .ok () := rfl
-- spec: logic.facts.loop-exit
theorem gt : compareAt false .gt .le = .ok () := rfl
-- spec: logic.facts.loop-exit
theorem le : compareAt false .le .gt = .ok () := rfl

-- spec: logic.facts.loop-exit
theorem climb (i n : Nat) (h : ¬i < n) :
    compareAt false .lt .ge = .ok () ∧ n ≤ i :=
  ⟨lt,Nat.le_of_not_gt h⟩

end Reference.Validity.LoopExitOrder
