import Reference.Validity.StrategyEquation

/-! The permissions for obtaining an equation can be stricter than
the conditions under which it is true. Transfer validity of the
definition or lemma to a successful lookup and then to a goal. -/
namespace Reference.Validity.EquationLaw
open EquationPattern StrategyEquation
variable {n : Nat}

-- spec: logic.strategy.equation
structure Meaning (V : Type) where
  eval : Expr → V
  holds : Expr → Prop

-- spec: logic.strategy.equation
def Valid {V : Type} (m : Meaning V) (g : Context n) (name : Name n) :=
  ∀ a, g.application a = true →
    match name with
    | .definition owner _ body => m.eval (fill a (head n owner)) = m.eval (fill a body)
    | .lemma (.same l r) ps =>
      (∀ p ∈ ps, m.holds (fill a p)) → m.eval (fill a l) = m.eval (fill a r)
    | .lemma (.other p) ps => (∀ q ∈ ps, m.holds (fill a q)) → m.holds (fill a p)

-- spec: logic.strategy.equation logic.strategy.steps
theorem sound {V : Type} (m : Meaning V) (g : Context n) (name : Name n)
    (valid : Valid m g name) (soundCheck : ∀ p, g.check p = true → m.holds p)
    (t : Expr) (e : Equation) (yes : equation g name t = some e) :
    e.left = t ∧ m.eval e.left = m.eval e.right := by
  have result := (gives ..).mp yes
  cases name with
  | definition f method body =>
    obtain ⟨a,rfl,ok,_,rfl⟩ := result
    exact ⟨rfl,valid a ok⟩
  | lemma conclusion ps =>
    cases conclusion with
    | other => exact False.elim result
    | same =>
      obtain ⟨_,a,rfl,ok,hs,rfl⟩ := result
      exact ⟨rfl,valid a ok (fun p mem => soundCheck _ (hs p mem))⟩

-- spec: logic.strategy.equation logic.strategy.steps
theorem transport {V : Type} (m : Meaning V) (g : Context n) (name : Name n)
    (valid : Valid m g name) (soundCheck : ∀ p, g.check p = true → m.holds p)
    (t : Expr) (e : Equation) (yes : equation g name t = some e)
    (goal : V → Prop) (proof : goal (m.eval e.right)) : goal (m.eval t) := by
  obtain ⟨rfl,eq⟩ := sound m g name valid soundCheck t e yes
  exact eq.symm ▸ proof

-- spec: logic.strategy.equation
theorem closed (g : Context n) (owner : Nat) (a : Args n) (i : Fin n)
    (body : Pattern n) (unknown : g.known (a i) = false) :
    equation g (.definition owner (.structural i) body) (fill a (head n owner)) = none := by
  rw [missing]
  rintro ⟨e,b,eq,_,known,_⟩
  obtain rfl : b = a := unique _ _ _ (full owner) eq
  exact Bool.false_ne_true (unknown.symm.trans known)

-- spec: logic.strategy.equation
theorem needs_all (g : Context n) (l r : Pattern n) (ps : List (Pattern n))
    (a : Args n) (p : Pattern n) (mem : p ∈ ps) (no : g.check (fill a p) = false) :
    equation g (.lemma (.same l r) ps) (fill a l) = none := by
  rw [missing]
  rintro ⟨e,all,b,eq,_,checks,_⟩
  obtain rfl : b = a := unique _ _ _ all eq
  exact Bool.false_ne_true (no.symm.trans (checks _ mem))

-- spec: logic.strategy.equation
theorem absent (g : Context n) (l r : Pattern n) (ps : List (Pattern n)) (i : Fin n)
    (no : ¬ InLeft i l) (t : Expr) :
    equation g (.lemma (.same l r) ps) t = none := by
  rw [missing]
  exact fun ⟨_,all,_⟩ => no (all i)

-- spec: logic.strategy.equation
theorem unanimous (g : Context n) (owner : Nat) (a : Args n) (body : Pattern n)
    (is : List (Fin n)) (b : Bool) (agree : ∀ i ∈ is, g.known (a i) = b)
    (i j : Fin n) (hi : i ∈ is) (hj : j ∈ is) :
    let lookup := fun k => equation g (.definition owner (.structural k) body)
      (fill a (head n owner))
    lookup i = lookup j := by
  simp only [equation,instanceOf,canOpen,mode,(solved ..).mpr ⟨full owner,rfl⟩,
    Option.bind_some,agree i hi,agree j hj]

end Reference.Validity.EquationLaw
