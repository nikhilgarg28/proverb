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
  valid_empty : valid empty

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

/-- perm.invariant includes locations whose token list is empty. -/
def Inv (led : Ledger R) : Prop := ∀ l, valid (sum (led l))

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
    (hts : valid (sum ts)) : Inv (led.set l ts) := by
  intro l'
  by_cases e : l' = l
  · simp only [Ledger.set, e, ite_true]
    exact hts
  · simp only [Ledger.set, e, ite_false]
    exact h l'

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
      show valid (join v empty)
      rw [unit]; exact hv
  | split l a b rest hp =>
      apply inv_set h
      have hv := h l
      rw [sum_perm hp] at hv
      show valid (join a (join b (sum rest)))
      rw [← assoc]; exact hv
  | merge l a b rest hp =>
      apply inv_set h
      have hv := h l
      rw [sum_perm hp] at hv
      show valid (join (join a b) (sum rest))
      rw [assoc]; exact hv
  | update l a b rest hp hf =>
      apply inv_set h
      have hv := h l
      rw [sum_perm hp] at hv
      exact hf (sum rest) hv

/-- Validate: a token's value is valid. -/
theorem validate {led : Ledger R} (h : Inv led) {l : Nat} {a : R} {rest : List R}
    (hp : (led l).Perm (a :: rest)) : valid a := by
  have hv := h l
  rw [sum_perm hp] at hv
  exact valid_part a (sum rest) hv

/-- Affine weakening uses a Resource law to forget one owned contribution. -/
theorem discard_inv {led : Ledger R} (h : Inv led) {l : Nat} {a : R} {rest : List R}
    (hp : (led l).Perm (a :: rest)) : Inv (led.set l rest) := by
  have hv := h l
  rw [sum_perm hp] at hv
  change valid (join a (sum rest)) at hv
  rw [comm] at hv
  exact inv_set h l rest (valid_part _ _ hv)

/-- Validate-two: two different tokens for one location have a valid join. -/
theorem validate_two {led : Ledger R} (h : Inv led) {l : Nat} {a b : R} {rest : List R}
    (hp : (led l).Perm (a :: b :: rest)) : valid (join a b) := by
  have hv := h l
  rw [sum_perm hp] at hv
  have : valid (join (join a b) (sum rest)) := by rw [assoc]; exact hv
  exact valid_part _ _ this

/-- Two borrowed contributions can use the owned-pair validity lemma when
their values differ. Erasing the first occurrence leaves the second. -/
theorem validate_two_borrowed {led : Ledger R} (h : Inv led) {l : Nat} {a b : R}
    (first : a ∈ led l) (second : b ∈ led l) (different : a ≠ b) :
    valid (join a b) := by
  classical
  have second_after_first : b ∈ (led l).erase a :=
    (List.mem_erase_of_ne different.symm).mpr second
  have pair := (List.perm_cons_erase first).trans ((List.perm_cons_erase second_after_first).cons a)
  exact validate_two h pair

/-- A wrapper proves agreement when equal contributions imply equal
snapshots and a valid join of the two contributions also implies agreement.
Only unequal contributions require evidence of two separate tokens. -/
theorem borrowed_snapshot_agreement {S : Type} {x y : S}
    {led : Ledger R} (h : Inv led) {l : Nat} {a b : R}
    (same_piece : a = b → x = y)
    (compatible : valid (join a b) → x = y)
    (different : a ≠ b → ∃ rest, (led l).Perm (a :: b :: rest)) :
    x = y := by
  classical
  by_cases same : a = b
  · exact same_piece same
  · obtain ⟨rest, pair⟩ := different same
    exact compatible (validate_two h pair)

/-- The invariant holds along any sequence of token rules. -/
inductive Steps : Ledger R → Ledger R → Prop
  | refl (led : Ledger R) : Steps led led
  | tail {a b c : Ledger R} : Steps a b → Step b c → Steps a c

theorem steps_inv {led led' : Ledger R} (h : Inv led) (s : Steps led led') : Inv led' := by
  induction s with
  | refl => exact h
  | tail _ st ih => exact step_inv ih st

/-- The ledger with no tokens satisfies the invariant. -/
theorem inv_initial : Inv (fun _ => ([] : List R)) := fun _ => valid_empty

end Resource
end Proverb
