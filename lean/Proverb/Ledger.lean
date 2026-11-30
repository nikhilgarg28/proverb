/-
Resources, tokens and the ledger (chapter 8; core.ghost).

The obligation of core.sound.trusted for the token rules: each rule
preserves the invariant `perm.invariant`. Proved here for every resource.
-/
namespace Proverb

/-- perm.resource -/
class Resource (R : Type) where
  join : R → R → R
  valid : R → Prop
  empty : R
  comm : ∀ a b, join a b = join b a
  assoc : ∀ a b c, join (join a b) c = join a (join b c)
  unit : ∀ a, join a empty = a
  valid_part : ∀ a b, valid (join a b) → valid a

namespace Resource
variable {R : Type} [Resource R]

/-- The join of all the token values that exist for one location. -/
def sum : List R → R
  | [] => empty
  | a :: as => join a (sum as)

theorem join_left_comm (a b c : R) : join a (join b c) = join b (join a c) := by
  rw [← assoc, comm a b, assoc]

/-- The join does not depend on the order in which tokens are listed. -/
theorem sum_perm {l₁ l₂ : List R} (h : l₁.Perm l₂) : sum l₁ = sum l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sum, ih]
  | swap x y l => exact join_left_comm y x (sum l)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The tokens that exist, by location. -/
abbrev Ledger (R : Type) := Nat → List R

def Ledger.set (led : Ledger R) (l : Nat) (ts : List R) : Ledger R :=
  fun l' => if l' = l then ts else led l'

/-- perm.invariant, read over the locations that have a token. -/
def Inv (led : Ledger R) : Prop := ∀ l, led l ≠ [] → valid (sum (led l))

/-- The token rules that change the ledger (perm.rules). -/
inductive Step : Ledger R → Ledger R → Prop
  | create (led : Ledger R) (l : Nat) (v : R) :
      led l = [] → valid v → Step led (led.set l [v])
  | split (led : Ledger R) (l : Nat) (a b : R) (rest : List R) :
      (led l).Perm (join a b :: rest) → Step led (led.set l (a :: b :: rest))
  | merge (led : Ledger R) (l : Nat) (a b : R) (rest : List R) :
      (led l).Perm (a :: b :: rest) → Step led (led.set l (join a b :: rest))
  | update (led : Ledger R) (l : Nat) (a b : R) (rest : List R) :
      (led l).Perm (a :: rest) → (∀ f, valid (join a f) → valid (join b f)) →
      Step led (led.set l (b :: rest))

theorem inv_set {led : Ledger R} (h : Inv led) (l : Nat) (ts : List R)
    (hts : ts ≠ [] → valid (sum ts)) : Inv (led.set l ts) := by
  intro l' hne
  by_cases e : l' = l
  · simp only [Ledger.set, e, ite_true] at hne ⊢
    exact hts hne
  · simp only [Ledger.set, e, ite_false] at hne ⊢
    exact h l' hne

omit [Resource R] in
theorem perm_cons_ne_nil {l : List R} {a : R} {rest : List R} (h : l.Perm (a :: rest)) : l ≠ [] := by
  intro e
  have := h.length_eq
  rw [e] at this
  simp at this

/-- Every token rule preserves the invariant. -/
theorem step_inv {led led' : Ledger R} (h : Inv led) (s : Step led led') : Inv led' := by
  cases s with
  | create l v _ hv =>
      apply inv_set h
      intro _
      show valid (join v empty)
      rw [unit]; exact hv
  | split l a b rest hp =>
      apply inv_set h
      intro _
      have hv := h l (perm_cons_ne_nil hp)
      rw [sum_perm hp] at hv
      show valid (join a (join b (sum rest)))
      rw [← assoc]; exact hv
  | merge l a b rest hp =>
      apply inv_set h
      intro _
      have hv := h l (perm_cons_ne_nil hp)
      rw [sum_perm hp] at hv
      show valid (join (join a b) (sum rest))
      rw [assoc]; exact hv
  | update l a b rest hp hf =>
      apply inv_set h
      intro _
      have hv := h l (perm_cons_ne_nil hp)
      rw [sum_perm hp] at hv
      exact hf (sum rest) hv

/-- Validate: a token's value is valid. -/
theorem validate {led : Ledger R} (h : Inv led) {l : Nat} {a : R} {rest : List R}
    (hp : (led l).Perm (a :: rest)) : valid a := by
  have hv := h l (perm_cons_ne_nil hp)
  rw [sum_perm hp] at hv
  exact valid_part a (sum rest) hv

/-- Validate-two: two different tokens for one location have a valid join. -/
theorem validate_two {led : Ledger R} (h : Inv led) {l : Nat} {a b : R} {rest : List R}
    (hp : (led l).Perm (a :: b :: rest)) : valid (join a b) := by
  have hv := h l (perm_cons_ne_nil hp)
  rw [sum_perm hp] at hv
  have : valid (join (join a b) (sum rest)) := by rw [assoc]; exact hv
  exact valid_part _ _ this

/-- The invariant holds along any sequence of token rules. -/
inductive Steps : Ledger R → Ledger R → Prop
  | refl (led : Ledger R) : Steps led led
  | tail {a b c : Ledger R} : Steps a b → Step b c → Steps a c

theorem steps_inv {led led' : Ledger R} (h : Inv led) (s : Steps led led') : Inv led' := by
  induction s with
  | refl => exact h
  | tail _ st ih => exact step_inv ih st

/-- The ledger with no tokens satisfies the invariant. -/
theorem inv_initial : Inv (fun _ => ([] : List R)) := fun _ hne => absurd rfl hne

end Resource
end Proverb
