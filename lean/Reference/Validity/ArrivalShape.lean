import Reference.Validity.CleanupEnd

/-! Compare initialization states, not payload identities. A partially
moved record carries the complete tree of initialized and moved fields.
The exception belongs only to a whole unborrowed local, never to one
disagreeing field of a partially moved record. -/
namespace Reference.Validity.ArrivalShape
open ScopeEnd

-- spec: values.open.join
inductive Shape where
  | moved
  | whole
  | opened (fields : List Shape)

mutual
-- spec: values.open.join
def equal : Shape → Shape → Bool
  | .whole,.whole | .moved,.moved => true
  | .opened xs,.opened ys => fieldsEqual xs ys
  | _,_ => false
-- spec: values.open.join
def fieldsEqual : List Shape → List Shape → Bool
  | [],[] => true
  | a::xs,b::ys => equal a b && fieldsEqual xs ys
  | _,_ => false
end

-- spec: values.open.join
theorem identical (x : Shape) : ∀ y, equal x y = true ↔ x = y := by
  induction x using Shape.rec (motive_2 := fun xs =>
      ∀ ys, fieldsEqual xs ys = true ↔ xs = ys) with
  | whole | moved => intro y; cases y <;> simp [equal]
  | opened _ ih => intro y; cases y <;> simp [equal,ih]
  | nil ys => cases ys <;> simp [fieldsEqual]
  | cons _ _ ih jh ys => cases ys <;> simp [fieldsEqual,ih,jh]

-- spec: values.open.join
instance : DecidableEq Shape := fun x y =>
  decidable_of_iff (equal x y = true) (identical x y)

-- spec: values.open.join
def shape : Tree V → Shape
  | .whole .. => .whole
  | .moved => .moved
  | .opened _ _ _ fs => .opened (fs.map shape)

-- spec: values.open.join
theorem record (d : Duty) (p : LinearHome.Parent) (b : List V → V) (fs : List (Tree V))
    (e : Duty) (q : LinearHome.Parent) (c : List W → W) (gs : List (Tree W)) :
    shape (.opened d p b fs) = shape (.opened e q c gs) ↔
      fs.map shape = gs.map shape := by simp [shape]

-- spec: values.open.join
inductive Home where
  | freeLocal | heldLocal | borrowed | field
  deriving DecidableEq

-- spec: values.open.join
def Atomic (s : Shape) := s = .whole ∨ s = .moved

-- spec: values.open.join
def atomic : Shape → Bool
  | .opened _ => false
  | _ => true

-- spec: values.open.join
theorem atom (s : Shape) : atomic s = true ↔ Atomic s := by cases s <;> simp [atomic,Atomic]

-- spec: values.open.join
def Same (xs : List Shape) (s : Shape) := xs ≠ [] ∧ ∀ t ∈ xs, t = s

-- spec: values.open.join
def Mixed (xs : List Shape) :=
  .whole ∈ xs ∧ .moved ∈ xs ∧ ∀ s ∈ xs, Atomic s

-- spec: values.open.join
def mixed (xs : List Shape) :=
  decide (Shape.whole ∈ xs) && decide (Shape.moved ∈ xs) && xs.all atomic

-- spec: values.open.join
theorem split_iff (xs : List Shape) : mixed xs = true ↔ Mixed xs := by
  simp only [mixed,Mixed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,atom,and_assoc]

-- spec: values.open.join
theorem disjoint (h : Same xs s) (m : Mixed xs) : False := by
  have eq := (h.2 .whole m.1).trans (h.2 .moved m.2.1).symm
  cases eq

end Reference.Validity.ArrivalShape
