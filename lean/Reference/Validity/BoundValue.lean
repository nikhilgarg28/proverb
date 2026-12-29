import Reference.Validity.SpecializeTerm

/-! The public term contains distances to enclosing binders.
Interpret these distances using a stack. A closed term may have
free locals, whose meanings do not come from the stack. -/
namespace Reference.Validity.BoundValue
open StrategyTerm SpecializeTerm
variable {V : Type}

-- spec: logic.strategy.steps logic.strategy.term
structure Model (V : Type) where
  atom : Leaf → V
  pair : Op Unit → V → V → V
  fork : Fork → V → V → V → V
  bind : V → (V → V) → V

-- spec: logic.strategy.steps logic.strategy.term
def push (env : Nat → V) (v : V) : Nat → V
  | 0 => v
  | i+1 => env i

-- spec: logic.strategy.steps logic.strategy.term
def eval (m : Model V) (env : Nat → V) : Term → V
  | .leaf (.free a) => m.atom a
  | .leaf (.bound i) => env i
  | .pair (.bind _) a p => m.bind (eval m env a) (fun v => eval m (push env v) p)
  | .pair .call a b => m.pair .call (eval m env a) (eval m env b)
  | .pair .same a b => m.pair .same (eval m env a) (eval m env b)
  | .pair .both a b => m.pair .both (eval m env a) (eval m env b)
  | .fork k c a b => m.fork k (eval m env c) (eval m env a) (eval m env b)

-- spec: logic.strategy.steps logic.strategy.term
theorem scope (m : Model V) (t : Source) (s : Scope) (env other : Nat → V)
    (same : ∀ i, i < s.length → env i = other i) :
    eval m env (describe s t) = eval m other (describe s t) := by
  induction t generalizing s env other with
  | leaf a =>
    cases a with
    | ref x =>
      cases h : index x s with
      | none => simp [describe,expose,h,eval]
      | some j => simpa [describe,expose,h,eval] using same j (inside s x j h []).2
    | _ => rfl
  | pair op a b l r =>
    cases op with
    | bind key =>
      simp only [describe,eval,l _ _ _ same]
      apply congrArg (m.bind _)
      funext v
      apply r
      intro n lt
      cases n with
      | zero => rfl
      | succ i => exact same i (Nat.lt_of_succ_lt_succ lt)
    | _ => simp only [describe,eval,l _ _ _ same,r _ _ _ same]
  | fork k a b c x y z => simp only [describe,eval,x _ _ _ same,y _ _ _ same,z _ _ _ same]

-- spec: logic.strategy.steps logic.strategy.term
theorem closed (m : Model V) (arg : Source) (env other : Nat → V) :
    eval m env (describe [] arg) = eval m other (describe [] arg) :=
  scope m arg [] env other fun _ lt => False.elim (Nat.not_lt_zero _ lt)

-- spec: logic.strategy.steps logic.strategy.term logic.prop.forall
theorem substitution (m : Model V) (arg : Source) (t : Term) (depth : Nat)
    (env extended : Nat → V)
    (agree : ∀ n, extended n = if n = depth then eval m env (describe [] arg) else env n) :
    eval m env (fill (describe [] arg) depth t) = eval m extended t := by
  induction t generalizing depth env extended with
  | leaf a =>
    cases a with
    | free => rfl
    | bound n => by_cases h : n = depth <;> simp [eval,fill,agree,h]
  | pair op a b l r =>
    cases op with
    | bind key =>
      simp only [fill,eval,l _ _ _ agree]
      apply congrArg (m.bind _)
      funext v
      apply r
      intro n
      cases n with
      | zero => rfl
      | succ i =>
        simp only [push,Nat.succ.injEq,closed m arg (push env v) env]
        exact agree i
    | _ => simp only [fill,eval,l _ _ _ agree,r _ _ _ agree]
  | fork k a b c x y z => simp only [fill,eval,x _ _ _ agree,y _ _ _ agree,z _ _ _ agree]

-- spec: logic.strategy.steps logic.strategy.term logic.prop.forall
theorem instance_value (m : Model V) (base : V) (i : Nat) (a p : Source)
    (safe : Fresh i a [] p) :
    eval m (fun _ => base) (describe [] (applyAt i a p)) =
      eval m (push (fun _ => base) (eval m (fun _ => base) (describe [] a)))
        (describe [some i] p) := by
  rw [opened _ _ _ _ safe]
  exact substitution m a _ 0 _ _ (by intro n; cases n <;> rfl)

end Reference.Validity.BoundValue
