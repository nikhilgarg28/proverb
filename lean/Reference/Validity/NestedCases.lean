import Reference.Validity.RecursiveCall

/-! Both tails in dot decrease. The semantic call still passes both
tails in either termination argument. -/
namespace Reference.Validity.NestedCases
open StructuralCalls Smaller CallTree

-- spec: logic.fn.total.nested
def listHead : Head := ⟨4,[0]⟩

-- spec: logic.fn.total.nested
def tail : Step := .field (.nominal listHead)

-- spec: logic.fn.total.nested
def lists (n : Nat) : Header n := ⟨false,fun _ => .data listHead⟩

-- spec: logic.fn.total.nested
def one (steps : List Step) : Call 1 := ⟨0,fun i => .matched i steps⟩

-- spec: logic.fn.total.nested logic.fn.total
theorem length : structural (lists 1) [one [tail]] = .ok [0] := rfl

-- spec: logic.fn.total.nested
theorem deep (k : Nat) :
    Descends (lists 1) 0 ((one (tail :: List.replicate k tail)).argument 0) := by
  refine ⟨0,tail :: List.replicate k tail,rfl,rfl,by simp,?_⟩
  intro s mem
  have eq : s = tail := by
    rcases List.mem_cons.mp mem with h|h
    · exact h
    · exact (List.mem_replicate.mp h).2
  subst s
  exact .data

-- spec: logic.fn.total.nested
def total : List Nat → Nat
  | [] => 1
  | _ :: xs => 1 + total xs

-- spec: logic.fn.total.nested
theorem part_of_body (x : Nat) (xs : List Nat) :
    total (x :: xs) = 1 + total xs ∧ structural (lists 1) [one [tail]] = .ok [0] :=
  ⟨rfl,length⟩

-- spec: logic.fn.total.nested
theorem nested :
    structural (lists 1) [one [.field (.nominal ⟨7,[4]⟩),.field .parameter]] = .error .P0312 := rfl

-- spec: logic.fn.total.nested
theorem tuple : structural (lists 1) [one [.field .tuple,tail]] = .error .P0312 := rfl

-- spec: logic.fn.total.nested
theorem instantiated :
    structural (lists 1) [one [.field .parameter]] = .error .P0312 := rfl

-- spec: logic.fn.total.nested
theorem inner : structural (lists 2)
    [⟨0,fun i => .matched i (if i = 0 then [] else [tail])⟩] = .ok [1] := rfl

-- spec: logic.fn.total.nested
def both : Call 2 := ⟨0,fun i => .matched i [tail]⟩

-- spec: logic.fn.total.nested
theorem tails : structural (lists 2) [both] = .ok [0,1] := rfl

-- spec: logic.fn.total.nested
abbrev Pair := List Nat × List Nat

-- spec: logic.fn.total.nested
inductive Run : Nat → Pair → Pair → Prop where
  | cons : Run 0 (x :: xs,y :: ys) (xs,ys)

-- spec: logic.fn.total.nested
def chain : List Nat → Tree Unit
  | [] => .node (fun _ => False) (fun _ h => h.elim)
  | _ :: xs => .node (fun _ => True) (fun _ _ => chain xs)

-- spec: logic.fn.total.nested
def trees (xs : Pair) (i : Fin 2) := chain (if i = 0 then xs.1 else xs.2)

-- spec: logic.fn.total.nested
theorem projects : Projects (lists 2) [both] Run trees := by
  intro c member a b step i j path matched
  have : c = both := by simpa using member
  subst c
  simp only [both,Argument.matched.injEq] at matched
  obtain ⟨rfl,rfl⟩ := matched
  cases step
  apply Trace.next _ Trace.here
  intro _
  simp only [trees]
  have child (x : Nat) (xs : List Nat) : Child (chain xs) (chain (x :: xs)) :=
    Child.select (has := fun _ => True) (child := fun _ _ => chain xs) () True.intro
  split <;> exact child _ _

-- spec: logic.fn.total.nested
theorem wf : WellFounded (Next [both] Run) :=
  terminating _ _ _ _ projects _ tails

-- spec: logic.fn.total.nested
def body (op : Nat → Nat → Nat) (input : Pair)
    (rec : (y : Pair) → Next [both] Run y input → Nat) : Nat :=
  match input with
  | (x :: xs,y :: ys) =>
    op x y + rec (xs,ys) ⟨both,.head _,Run.cons⟩
  | _ => 0

-- spec: logic.fn.total.nested
def fold (op : Nat → Nat → Nat) : Pair → Nat :=
  wf.fix (C := fun _ => Nat) (body op)

-- spec: logic.fn.total.nested
theorem folded (op : Nat → Nat → Nat) (x y : Nat) (xs ys : List Nat) :
    fold op (x :: xs,y :: ys) = op x y + fold op (xs,ys) :=
  equation _ wf (Y := fun _ => Nat) (body op) _

-- spec: logic.fn.total.nested
theorem empty (op : Nat → Nat → Nat) (ys : List Nat) : fold op ([],ys) = 0 :=
  equation _ wf (Y := fun _ => Nat) (body op) _

-- spec: logic.fn.total.nested
theorem dot : fold (· * ·) ([2],[3,4]) = 6 ∧ fold (· * ·) ([2],[3,4]) ≠ 14 := by
  rw [folded,empty]; decide

-- spec: logic.fn.total.nested
theorem own_head :
    fold (fun x _ => x) ([1,2],[0,0]) = 3 ∧ fold (fun x _ => x) ([1,2],[0,0]) ≠ 2 := by
  rw [folded,folded,empty]; decide

end Reference.Validity.NestedCases
