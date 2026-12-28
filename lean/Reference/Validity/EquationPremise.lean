import Reference.Validity.EquationCases

/-! The "within" lemma. The check fragment here uses a known bound
a < 5 to discharge a ≤ 9. With no facts the very same instance cannot
supply an equation. A model a = 10 witnesses why the premise matters. -/
namespace Reference.Validity.EquationPremise
open EquationPattern StrategyEquation EquationCases EquationLaw

-- spec: logic.strategy.equation
def within : Name 2 :=
  .lemma (.same (binary 3 (.slot 0) (.slot 1)) (.slot 0)) [binary 4 (.slot 0) (.slot 1)]

-- spec: logic.strategy.equation
def nine : Expr := .leaf (.number 9)

-- spec: logic.strategy.equation
def bounded : Context 2 :=
  {goal 2 with check := fun p => decide (p = call 4 x nine)}

-- spec: logic.strategy.equation
def value (a : Nat) : Expr → Nat
  | .leaf (.localId 0) => a
  | .leaf (.number n) => n.toNat
  | .app (.app (.leaf (.name 3)) l) r => min (value a l) (value a r)
  | _ => 0

-- spec: logic.strategy.equation
def model (a : Nat) : Meaning Nat :=
  ⟨value a,fun
    | .app (.app (.leaf (.name 4)) l) r => value a l ≤ value a r
    | _ => False⟩

-- spec: logic.strategy.equation
theorem law (a : Nat) : Valid (model a) bounded within := by
  intro args _
  change (∀ p ∈ [binary 4 (.slot 0) (.slot 1)], (model a).holds (fill args p)) →
    value a (call 3 (args 0) (args 1)) = value a (args 0)
  intro h
  have bound : value a (args 0) ≤ value a (args 1) := h _ (List.mem_singleton_self _)
  exact Nat.min_eq_left bound

-- spec: logic.strategy.equation
theorem discharge (a : Nat) (fact : a < 5) (p : Expr) (ok : bounded.check p = true) :
    (model a).holds p := by
  have eq : p = call 4 x nine := of_decide_eq_true ok
  subst p
  exact Nat.le_trans (Nat.le_of_lt fact) (by decide : 5 ≤ 9)

-- spec: logic.strategy.equation logic.strategy.steps
theorem available :
    equation bounded within (call 3 x nine) = some ⟨call 3 x nine,x⟩ := rfl

-- spec: logic.strategy.equation logic.strategy.steps
theorem of_both (f : Nat → Nat) (a : Nat) (fact : a < 5) : f (min a 9) = f a :=
  transport (model a) bounded within (law a) (discharge a fact) _ _ available
    (fun z => f z = f a) rfl

-- spec: logic.strategy.equation
theorem without :
    equation (goal 2) within (call 3 x nine) = none ∧
    (model 10).eval (call 3 x nine) ≠ (model 10).eval x :=
  ⟨rfl,by change min (10 : Nat) 9 ≠ 10; decide⟩

-- spec: logic.strategy.equation
theorem second :
    equation bounded (.lemma (.same (binary 3 (.slot 0) (.slot 1)) (.slot 0))
      [binary 4 (.slot 0) (.slot 1),binary 4 (.slot 1) (.slot 0)]) (call 3 x nine) = none := rfl

end Reference.Validity.EquationPremise
