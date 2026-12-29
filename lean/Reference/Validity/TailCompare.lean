import Reference.Validity.TailBlock
import Reference.Validity.JoinFactMerge

/-! Compare each ordered class independently. Types are in join names,
including earlier binders identified by class and ordinal. Source order
selects the first arm. A schedule can visit the others in any order. -/
namespace Reference.Validity.TailCompare
open TailEntry VersionPath VersionRead JoinFactMerge JoinFactPath

-- spec: fn.contract.tail.branches
structure Arm where
  edge : Edge
  result : Nat
  entries : List Entry

-- spec: fn.contract.tail.branches
def live (xs : List Arm) := xs.filter fun a => reaches a.edge.exit

-- spec: fn.contract.tail.branches
theorem arrives (xs : List Arm) (a : Arm) :
    a ∈ live xs ↔ a ∈ xs ∧ Arrives a.edge.exit := by
  rw [live,List.mem_filter,JoinFactMerge.arrives]

-- spec: fn.contract.tail.branches
def layout (outer : Nat) (a : Arm) := a.entries.map (transport a.result outer)

-- spec: fn.contract.tail.branches
def select (k : Kind) (xs : List Entry) := xs.filter (fun e => decide (e.key.1 = k))

-- spec: fn.contract.tail.branches
def column (k : Kind) (xs : List Entry) := (select k xs).map Entry.form

-- spec: fn.contract.tail.branches
def Untouched (a : Arm) (forms : List Form) :=
  ∀ t ∈ forms, ∀ p, Ref.read p ∈ refs t.ty →
    ∀ w ∈ footprint a.edge.events, ¬Overlap w p

-- spec: fn.contract.tail.branches
def safe (a : Arm) (forms : List Form) :=
  forms.all fun t => (refs t.ty).all fun r =>
    match r with
    | .read p => (footprint a.edge.events).all fun w => !(touches w p)
    | _ => true

-- spec: fn.contract.tail.branches
theorem unwritten (a : Arm) (forms : List Form) :
    safe a forms = true ↔ Untouched a forms := by
  simp only [safe,Untouched,List.all_eq_true]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  constructor
  · intro h p occurs
    simpa only [List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,overlap]
      using h (.read p) occurs
  · intro h r m
    cases r with
    | read p =>
      simpa only [List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,overlap] using h p m
    | _ => rfl

-- spec: fn.contract.tail.branches
def Agree (outer : Nat) (a : Arm) (others : List Arm) (k : Kind) :=
  let ts := column k (layout outer a)
  ∀ b ∈ others, column k (layout outer b) = ts ∧ Untouched a ts ∧ Untouched b ts

-- spec: fn.contract.tail.branches
def agree (outer : Nat) (a : Arm) (others : List Arm) (k : Kind) :=
  let ts := column k (layout outer a)
  others.all fun b =>
    decide (column k (layout outer b) = ts) && (safe a ts && safe b ts)

-- spec: fn.contract.tail.branches
theorem same (outer : Nat) (a : Arm) (others : List Arm) (k : Kind) :
    agree outer a others k = true ↔ Agree outer a others k := by
  simp only [agree,Agree,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,unwritten]

-- spec: fn.contract.tail.branches
theorem schedule (outer : Nat) (a : Arm) (h : ∀ b, b ∈ xs ↔ b ∈ ys) :
    agree outer a xs = agree outer a ys := by
  funext k
  apply Bool.eq_iff_iff.mpr
  simp only [same,Agree,h]

-- spec: fn.contract.tail.branches
theorem invalidated (m : b ∈ others) (n : t ∈ column k (layout outer a))
    (occurs : Ref.read p ∈ refs t.ty) (wrote : w ∈ footprint a.edge.events ∨
      w ∈ footprint b.edge.events) (hit : Overlap w p) :
    agree outer a others k = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,left,right⟩ := (same ..).mp yes b m
  exact wrote.elim (fun g => left t n p occurs w g hit) (fun g => right t n p occurs w g hit)

-- spec: fn.contract.tail.branches
theorem only (outer : Nat) (a : Arm) (k : Kind) :
    agree outer a [] k = true := rfl

-- spec: fn.contract.tail.branches
theorem unchanged (outer : Nat) (a : Arm) (k : Kind)
    (columns : ∀ b ∈ others, column k (layout outer b) = column k (layout outer a))
    (stable : ∀ b ∈ a::others, Untouched b (column k (layout outer a))) :
    agree outer a others k = true :=
  (same ..).mpr fun b h => ⟨columns b h,stable a List.mem_cons_self,stable b (.tail _ h)⟩

end Reference.Validity.TailCompare
