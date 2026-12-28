import Reference.Validity.StrategyGoal
import Reference.Validity.StrategyFind

/-! A proof of identity gives a directed rewrite on resolved, hygienic
terms. Occurrences are tested against the original tree. The replacement
itself is never visited. A step on a goal leaves its facts untouched. -/
namespace Reference.Validity.StrategySwap
open StrategyTerm StrategyGoal

-- spec: logic.strategy.steps logic.eq.replace
structure Equation where
  left : Source
  right : Source

-- spec: logic.strategy.steps logic.eq.replace
def replace (e : Equation) : Source → Source
  | .leaf a => if .leaf a = e.left then e.right else .leaf a
  | .pair op l r => if .pair op l r = e.left then e.right else
      .pair op (replace e l) (replace e r)
  | .fork k c a b => if .fork k c a b = e.left then e.right else
      .fork k (replace e c) (replace e a) (replace e b)

-- spec: logic.strategy.steps logic.eq.replace
inductive Every (e : Equation) : Source → Source → Prop where
  | hit : Every e e.left e.right
  | miss : .leaf a ≠ e.left → Every e (.leaf a) (.leaf a)
  | pair : .pair op l r ≠ e.left → Every e l x → Every e r y →
      Every e (.pair op l r) (.pair op x y)
  | fork : .fork k c a b ≠ e.left → Every e c d → Every e a x → Every e b y →
      Every e (.fork k c a b) (.fork k d x y)

-- spec: logic.strategy.steps logic.eq.replace
theorem hit (e : Equation) : replace e e.left = e.right := by
  cases e with
  | mk l r => cases l <;> simp [replace]

-- spec: logic.strategy.steps logic.eq.replace
theorem replaced (e : Equation) (x y : Source) : replace e x = y ↔ Every e x y := by
  constructor
  · rintro rfl
    induction x with
    | leaf a =>
      rw [replace]; split
      · rename_i eq; rw [eq]; exact .hit
      · exact .miss ‹_›
    | pair op l r hl hr =>
      rw [replace]; split
      · rename_i eq; rw [eq]; exact .hit
      · exact .pair ‹_› hl hr
    | fork k c a b hc ha hb =>
      rw [replace]; split
      · rename_i eq; rw [eq]; exact .hit
      · exact .fork ‹_› hc ha hb
  · intro h
    induction h with
    | hit => exact hit e
    | miss ne => simp [replace,ne]
    | pair ne _ _ l r => rw [replace,ite_eq_right ne,l,r]
    | fork ne _ _ _ c a b => rw [replace,ite_eq_right ne,c,a,b]

-- spec: logic.strategy.steps logic.eq.replace
theorem absent (e : Equation) (t : Source) (no : e.left ∉ StrategyFind.order t) :
    replace e t = t := by
  induction t with
  | leaf => simp only [StrategyFind.order,List.mem_singleton] at no; simp [replace,Ne.symm no]
  | pair op l r hl hr =>
    simp [StrategyFind.order] at no
    rw [replace,ite_eq_right (Ne.symm no.1),hl no.2.1,hr no.2.2]
  | fork k c a b hc ha hb =>
    simp [StrategyFind.order] at no
    rw [replace,ite_eq_right (Ne.symm no.1),hc no.2.1,ha no.2.2.1,hb no.2.2.2]

-- spec: logic.strategy.steps logic.eq.replace
def swap (e : Equation) (g : Goal) : Goal := {g with proposition := replace e g.proposition}

-- spec: logic.strategy.steps logic.eq.replace
theorem swapped (e : Equation) (g out : Goal) :
    swap e g = out ↔ Every e g.proposition out.proposition ∧ g.facts = out.facts := by
  cases out; simp [swap,← replaced]

-- spec: logic.strategy.steps logic.eq.replace
def stage (e : Equation) : Stage Goal Goal Empty :=
  ⟨fun g out => Every e g.proposition out.proposition ∧ g.facts = out.facts,
    fun _ _ => False,fun g => .ok (swap e g),
    fun g out => by simp only [Except.ok.injEq,swapped],fun _ err => nomatch err⟩

/-- Congruence at all surrounding binders. The relation can quantify
over every environment, so equality inside a binder cannot be inferred
from a coincidental equality at one value of its variable. -/
-- spec: logic.strategy.steps logic.eq.replace
structure Meaning where
  equal : Source → Source → Prop
  holds : Source → Prop
  refl : ∀ t, equal t t
  pair : ∀ op l r a b, equal l a → equal r b → equal (.pair op l r) (.pair op a b)
  fork : ∀ k c x y d a b, equal c d → equal x a → equal y b →
    equal (.fork k c x y) (.fork k d a b)
  proposition : ∀ p q, equal p q → (holds p ↔ holds q)
  identity : ∀ p q, holds (.pair .same p q) → equal p q

-- spec: logic.strategy.steps logic.eq.replace
theorem sound (m : Meaning) (e : Equation) (law : m.equal e.left e.right)
    (t u : Source) (h : Every e t u) : m.equal t u := by
  induction h with
  | hit => exact law
  | miss => exact m.refl _
  | pair _ _ _ l r => exact m.pair _ _ _ _ _ l r
  | fork _ _ _ _ c a b => exact m.fork _ _ _ _ _ _ _ c a b

-- spec: logic.strategy.steps logic.eq.replace
theorem proof (m : Meaning) (e : Equation) (law : m.equal e.left e.right)
    (g : Goal) (after : m.holds (swap e g).proposition) : m.holds g.proposition :=
  (m.proposition _ _ (sound m e law _ _ ((replaced ..).mp rfl))).mpr after

end Reference.Validity.StrategySwap
