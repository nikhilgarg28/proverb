import Std
/-! Shape lemmas ported from #933 db10fec8. Keep just the projections
needed by the shared flow, without a parallel local store or checker. -/
namespace Reference.Shared.ScopeEnd
inductive Duty where
  | plain | supplied | own | linear
  deriving DecidableEq

end Reference.Shared.ScopeEnd

namespace Reference.Shared.ArrivalShape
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

end Reference.Shared.ArrivalShape

namespace Reference.Shared.ArrivalMerge
open ArrivalShape ScopeEnd

-- spec: values.open.join
inductive Error where
  | disagreement | linear

-- spec: values.open.join
structure Policy where
  home : Home
  duty : Duty

-- spec: values.open.join
def uniform : List Shape → Option Shape
  | [] => none
  | a :: xs => if xs.all (equal a) then some a else none

-- spec: values.open.join
theorem uniform_iff (xs : List Shape) (s : Shape) : uniform xs = some s ↔ Same xs s := by
  cases xs with
  | nil => simp [uniform,Same]
  | cons a xs =>
    rw [uniform]
    have guard : ∀ b : Bool, (if b then some a else none) = some s ↔ b = true ∧ a = s := by
      intro b; cases b <;> simp
    rw [guard]
    simp only [Same,List.all_eq_true,identical,List.forall_mem_cons,
      List.cons_ne_nil,ne_eq,not_false_eq_true,true_and]
    exact ⟨fun ⟨m,e⟩ => ⟨e,fun b j => (m b j).symm.trans e⟩,
      fun ⟨e,m⟩ => ⟨fun b j => e.trans (m b j).symm,e⟩⟩

variable (p : Policy)

-- spec: values.open.join
def CanSplit (xs : List Shape) := Mixed xs ∧ p.home = .freeLocal

-- spec: values.open.join
def Rule (xs : List Shape) (out : Option Shape) :=
  (xs = [] ∧ out = none) ∨
  (∃ s, Same xs s ∧ out = some s) ∨
  (CanSplit p xs ∧ p.duty ≠ .linear ∧ out = some .moved)

-- spec: values.open.join
def Reject (xs : List Shape) : Error → Prop
  | .disagreement => xs ≠ [] ∧ (∀ s, ¬ Same xs s) ∧ ¬ CanSplit p xs
  | .linear => CanSplit p xs ∧ p.duty = .linear

-- spec: values.open.join
def merge (xs : List Shape) : Except Error (Option Shape) :=
  if xs.isEmpty then .ok none
  else if mixed xs && decide (p.home = .freeLocal) then
    if p.duty = .linear then .error .linear else .ok (some .moved)
  else match uniform xs with
    | some s => .ok (some s)
    | none => .error .disagreement

-- spec: values.open.join
theorem merged (xs : List Shape) (out : Option Shape) :
    merge p xs = .ok out ↔ Rule p xs out := by
  by_cases z : xs = []
  · subst xs
    simp [Rule,merge,CanSplit,Mixed,Same,eq_comm]
  rw [merge,ite_eq_right (by simpa using z)]
  have can : (mixed xs && decide (p.home = .freeLocal)) = true ↔ CanSplit p xs := by
    rw [Bool.and_eq_true,decide_eq_true_eq,split_iff]; rfl
  simp only [Rule,z,false_and,false_or,← uniform_iff]
  split
  · next yes =>
    have m := can.mp yes
    have no : ¬ ∃ s, uniform xs = some s ∧ out = some s :=
      fun ⟨_,e,_⟩ => disjoint ((uniform_iff ..).mp e) m.1
    rw [or_iff_right no,and_iff_right m]
    split
    · next eq => simp [eq]
    · next ne => simp [ne,eq_comm]
  · next bad =>
    have n : ¬CanSplit p xs := mt can.mpr bad
    cases u : uniform xs <;> simp [n,eq_comm]

-- spec: values.open.join
theorem rejected (xs : List Shape) (e : Error) :
    merge p xs = .error e ↔ Reject p xs e := by
  by_cases z : xs = []
  · subst xs; cases e <;> simp [merge,Reject,CanSplit,Mixed]
  rw [merge,ite_eq_right (by simpa using z)]
  have can : (mixed xs && decide (p.home = .freeLocal)) = true ↔ CanSplit p xs := by
    rw [Bool.and_eq_true,decide_eq_true_eq,split_iff]; rfl
  split
  · next yes =>
    have m := can.mp yes
    split
    · next eq => cases e <;> simp [Reject,m,eq]
    · next ne => cases e <;> simp [Reject,m,ne]
  · next bad =>
    have n : ¬CanSplit p xs := mt can.mpr bad
    cases u : uniform xs <;> cases e <;> simp [Reject,n,z,← uniform_iff,u]

end Reference.Shared.ArrivalMerge

namespace Reference.Shared.JoinState
open ArrivalShape ArrivalMerge

-- spec: core.check.join core.check.loop
inductive Site where
  | ordinary | top | exit
  deriving DecidableEq

-- spec: core.check.join core.check.loop
def Permitted (site : Site) (s : Shape) :=
  site = .exit → Atomic s

-- spec: core.check.join core.check.loop
def permitted (site : Site) (s : Shape) :=
  decide (site ≠ .exit) || atomic s

-- spec: core.check.join core.check.loop
theorem legal (site : Site) (s : Shape) : permitted site s = true ↔ Permitted site s := by
  simp only [permitted,Bool.or_eq_true,decide_eq_true_eq,atom,Permitted]
  cases site <;> simp

-- spec: core.check.join core.check.loop
def Flex (site : Site) (p : Policy) :=
  site ≠ .top ∧ p.home = .freeLocal ∧ p.duty = .plain

-- spec: core.check.join core.check.loop
def flex (site : Site) (p : Policy) :=
  decide (site ≠ .top) && (decide (p.home = .freeLocal) && decide (p.duty = .plain))

-- spec: core.check.join core.check.loop
theorem flexible (site : Site) (p : Policy) : flex site p = true ↔ Flex site p := by
  simp only [flex,Flex,Bool.and_eq_true,decide_eq_true_eq]

-- spec: core.check.join core.check.loop
def Result (site : Site) (p : Policy) (xs : List Shape) (dst : Option Shape) :=
  (xs = [] ∧ dst = none) ∨
  (∃ s, Same xs s ∧ Permitted site s ∧ dst = some s) ∨
  (Mixed xs ∧ Flex site p ∧ dst = some .moved)

-- spec: core.check.join core.check.loop
def resolve (site : Site) (p : Policy) (xs : List Shape) : Except Unit (Option Shape) :=
  if xs.isEmpty then .ok none
  else if mixed xs && flex site p then .ok (some .moved)
  else match uniform xs with
    | some a => if permitted site a then .ok (some a) else .error ()
    | none => .error ()

-- spec: core.check.join core.check.loop
theorem resolved (site : Site) (p : Policy) (xs : List Shape) (dst : Option Shape) :
    resolve site p xs = .ok dst ↔ Result site p xs dst := by
  have mix : (mixed xs && flex site p) = true ↔ Mixed xs ∧ Flex site p := by
    rw [Bool.and_eq_true,split_iff,flexible]
  constructor
  · rw [resolve]; split
    · next nil => intro eq; cases eq; exact .inl ⟨List.isEmpty_iff.mp nil,rfl⟩
    · split
      · next m => intro eq; cases eq; exact .inr (.inr ⟨(mix.mp m).1,(mix.mp m).2,rfl⟩)
      · split
        · next s eq =>
          split
          · intro h; cases h
            exact .inr (.inl ⟨_,(uniform_iff ..).mp eq,(legal ..).mp ‹_›,rfl⟩)
          · intro h; cases h
        · intro h; cases h
  · rintro (⟨rfl,rfl⟩|⟨a,same,ok,rfl⟩|⟨m,allow,rfl⟩)
    · rfl
    · rw [resolve,ite_eq_right (fun h => same.1 (List.isEmpty_iff.mp h)),
        ite_eq_right (fun h => disjoint same (mix.mp h).1),(uniform_iff ..).mpr same]
      exact ite_eq_left ((legal ..).mpr ok)
    · have ne : xs.isEmpty ≠ true := by
        intro h; rw [List.isEmpty_iff.mp h] at m; cases m.1
      rw [resolve,ite_eq_right ne,ite_eq_left (mix.mpr ⟨m,allow⟩)]

-- spec: core.check.join core.check.loop
theorem at_entry (h : Result .top p (a::xs) dst) :
    dst = some a ∧ ∀ b ∈ xs, b = a := by
  rcases h with ⟨bad,_⟩|⟨s,eq,_,rfl⟩|⟨_,no,_⟩
  · cases bad
  · cases eq.2 a List.mem_cons_self
    exact ⟨rfl,fun b m => eq.2 b (.tail _ m)⟩
  · exact (no.1 rfl).elim

-- spec: core.check.join core.check.loop
theorem no_partial (h : Result .exit p xs (some s)) : Atomic s := by
  rcases h with ⟨_,eq⟩|⟨_,_,ok,eq⟩|⟨_,_,eq⟩
  · cases eq
  · cases eq; exact ok rfl
  · cases eq; exact .inr rfl

-- spec: core.check.join core.check.loop values.open.join
theorem agrees (h : Result site p xs dst) : Rule p xs dst := by
  rcases h with empty|⟨s,e,_,rfl⟩|⟨m,⟨_,a,b⟩,rfl⟩
  · exact .inl empty
  · exact .inr (.inl ⟨_,e,rfl⟩)
  · exact .inr (.inr ⟨⟨m,a⟩,by rw [b]; decide,rfl⟩)

end Reference.Shared.JoinState
