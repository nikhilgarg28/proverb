import Reference.Validity.ClassicalGuard

/-! Branch, proof and contract obligations in the RFC 0079 and 0113
examples. Numeric decisions below are constructive. The examples use
a preselected predicate and its decider proof. -/
namespace Reference.Validity.DecisionCases
open DecisionFact LogicalIf

-- spec: logic.if logic.decide.facts
def numeric (p : Prop) [Decidable p] : Decision p := ⟨decide p,decide_eq_true_iff⟩

-- spec: logic.if logic.decide.facts
def condition (p : Prop) [Decidable p] : Guard := .decision p (numeric p)

variable (m : Interpretation)

-- spec: logic.if
theorem proposition (p : Prop) : splitIf (.proposition p) = .error () := rfl

-- spec: logic.if
theorem zero (n : Nat) :
    let g := condition (n = 0)
    splitIf (.boolean g) = .ok (context g true,context g false) ∧
    (select m g true false = true ↔ n = 0) := by
  simp [condition,select,splitIf,value,numeric]

-- spec: logic.if
theorem closure (n : Nat) :
    let f := select m (condition (0 < n)) (fun _ : Nat => 0) id
    ∀ k, f k = if 0 < n then 0 else k := by
  by_cases pos : 0 < n <;> simp [select,condition,value,numeric,pos]

-- spec: logic.if
theorem pick (i : Nat) :
    let g := condition (i = i)
    select m g 1 2 = 1 ∧ ¬ (context g false).holds m := by
  simp [select,correct,condition,value,numeric]

-- spec: logic.if
theorem smaller (a b lastA lastB lastResult : Fin (2^32)) :
    let selected := if a ≤ b then a else b
    select m (condition (a ≤ b))
      (selected = a ∧ lastA = lastResult ∧ lastB = b)
      (selected = b ∧ lastB = lastResult ∧ lastA = a) ↔
      (if a ≤ b then lastA = lastResult ∧ lastB = b else lastB = lastResult ∧ lastA = a) := by
  by_cases h : a ≤ b <;> simp [select,condition,value,numeric,h]

-- spec: logic.decide.facts logic.if
theorem named (n name : Nat) :
    let g := condition (0 < n)
    LogicalIf.named name (context g true) = some (name,⟨0 < n,true⟩) ∧
    LogicalIf.named name (context g false) = some (name,⟨0 < n,false⟩) ∧
    ((context g true).holds m → 0 < n) ∧
    ((context g false).holds m → ¬ 0 < n) := by
  intro g
  have yes := binding g (0 < n) rfl name true
  have no := binding g (0 < n) rfl name false
  exact ⟨yes.1,no.1,(yes.2 m).mp,(no.2 m).mp⟩

-- spec: logic.decide.facts
theorem else_zero :
    (context (condition (0 < 0)) false).holds m ∧ ¬ 0 < (0 : Nat) := by
  simp [correct,condition,value,numeric]

-- spec: logic.decide.facts
theorem down (n : Nat) :
    select m (condition (0 < n)) n 0 = n := by
  cases n <;> simp [select,condition,value,numeric]

-- spec: logic.decide.facts
theorem wrong :
    value m (condition (0 < 0)) = false ∧ select m (condition (0 < 0)) 0 1 ≠ (0 : Nat) :=
  ⟨rfl,by change (1 : Nat) ≠ 0; decide⟩

-- spec: logic.decide.facts
theorem linked (z : Bool) (d s : Nat) (link : z = value m (condition (d = s))) :
    (z = true → d = s) ∧ (z = false → ¬ d = s) ∧
    (true = value m (condition (d < s ∧ 0 < d)) → 0 < d) := by
  have law := reading m (condition (d = s)) (d = s) rfl
  have pair := reading m (condition (d < s ∧ 0 < d)) (d < s ∧ 0 < d) rfl true
  exact ⟨fun h => (law true).mp (link.symm.trans h),
    fun h => (law false).mp (link.symm.trans h),
    fun h => (show d < s ∧ 0 < d from pair.mp h.symm).2⟩

-- spec: logic.decide.facts
theorem unlinked :
    ∃ z : Bool, ∃ d s : Nat, z = value m (condition (d = s)) ∧ ¬ d = s :=
  ⟨false,0,1,rfl,Nat.zero_ne_one⟩

-- spec: logic.decide.facts
theorem bare (n : Nat) :
    let d : Decision (n % 2 < 1) := ⟨decide (n % 2 = 0),by simp⟩
    learn (.plain d.result) (some true) = none ∧
    learn (.decision _ d) (some true) = some ⟨n % 2 < 1,true⟩ ∧
    (d.result = true → n % 2 < 1) :=
  explicit _ true

-- spec: logic.decide.facts
theorem search {p : Prop} (d : Decision p) (q : Prop) (hq : p → q) :
    let g := Guard.decision p d
    let flag := select m g 1 0
    (p → flag = 1) ∧ (¬ p → flag = 0) ∧
    (value m g = true → p) ∧ (flag = 0 ∨ q) := by
  intro g flag
  have yes : value m g = true ↔ p := d.correct
  have no : value m g = false ↔ ¬ p := both d.correct false
  refine ⟨fun h => by simp [flag,select,yes.mpr h],
    fun h => by simp [flag,select,no.mpr h],yes.mp,?_⟩
  cases h : value m g with
  | true => exact .inr (hq (yes.mp h))
  | false => exact .inl (by simp [flag,select,h])

-- spec: logic.decide.facts
theorem goal (n : Nat) (d : Decision (n % 2 = 0 ∧ n ≤ n + 1)) (h : n % 2 = 0) :
    d.result = true := d.correct.mpr ⟨h,Nat.le_succ n⟩

-- spec: logic.decide.facts
theorem parts (p : Prop) (a : Nat) (d : Decision (¬ p ∨ a ≤ 3)) (h : a ≤ 3) :
    select m (.decision _ d) 1 0 = (1 : Nat) := by
  simp [select,value,d.correct.mpr (.inr h)]

-- spec: logic.decide.facts
theorem generic {T : Type} (x y z : T) (d : Decision (x = z)) (h : x = y) (j : y = z) :
    select m (.decision _ d) 1 0 = (1 : Nat) := by
  simp [select,value,d.correct.mpr (h.trans j)]

end Reference.Validity.DecisionCases
