/-
Types as seen by the generic checker, for `gen.any.prebuilt` and
`gen.any.keys`. Only what the two rules look at is modelled: type
parameters, types introduced by a destructure, `using` keys, and type
constructors that can wrap them (`Ptr`, a two-field `Pair`).

Throwaway spike: nothing in `lean/` or the compiler depends on this.
-/

namespace AnyLean.Gen

inductive GTy where
  | base
  | tp (p : Nat)      -- a type parameter of the enclosing generic declaration
  | sk (i : Nat)      -- a type introduced by a destructure
  | key (k : Nat)     -- a type mentioning the `using` key `k`, e.g. `Keep<k>`
  | ptr (t : GTy)
  | pair (t u : GTy)
  deriving DecidableEq, Repr

namespace GTy

/-- Instantiate type parameters. Destructured types and keys are not
parameters: instantiating a generic declaration leaves them alone. -/
def subst (σ : Nat → GTy) : GTy → GTy
  | .tp p => σ p
  | .ptr t => .ptr (t.subst σ)
  | .pair t u => .pair (t.subst σ) (u.subst σ)
  | t => t

def HasP (q : Nat) : GTy → Prop
  | .tp p => p = q
  | .ptr t => t.HasP q
  | .pair t u => t.HasP q ∨ u.HasP q
  | _ => False

def HasS (j : Nat) : GTy → Prop
  | .sk i => i = j
  | .ptr t => t.HasS j
  | .pair t u => t.HasS j ∨ u.HasS j
  | _ => False

def HasK (k : Nat) : GTy → Prop
  | .key k' => k' = k
  | .ptr t => t.HasK k
  | .pair t u => t.HasK k ∨ u.HasK k
  | _ => False

theorem hasP_subst {σ : Nat → GTy} {q : Nat} :
    ∀ (t : GTy), (t.subst σ).HasP q ↔ ∃ p, t.HasP p ∧ (σ p).HasP q := by
  intro t
  induction t with
  | tp p => simp [subst, HasP]
  | ptr t ih => simpa [subst, HasP] using ih
  | pair t u iht ihu =>
    simp only [subst, HasP, iht, ihu]
    constructor
    · rintro (⟨p, h1, h2⟩ | ⟨p, h1, h2⟩)
      · exact ⟨p, .inl h1, h2⟩
      · exact ⟨p, .inr h1, h2⟩
    · rintro ⟨p, h1 | h1, h2⟩
      · exact .inl ⟨p, h1, h2⟩
      · exact .inr ⟨p, h1, h2⟩
  | _ => simp [subst, HasP]

theorem hasS_subst {σ : Nat → GTy} {j : Nat} :
    ∀ (t : GTy), (t.subst σ).HasS j ↔ t.HasS j ∨ ∃ p, t.HasP p ∧ (σ p).HasS j := by
  intro t
  induction t with
  | tp p => simp [subst, HasS, HasP]
  | ptr t ih => simpa [subst, HasS, HasP] using ih
  | pair t u iht ihu =>
    simp only [subst, HasS, HasP, iht, ihu]
    constructor
    · rintro ((h | ⟨p, h1, h2⟩) | (h | ⟨p, h1, h2⟩))
      · exact .inl (.inl h)
      · exact .inr ⟨p, .inl h1, h2⟩
      · exact .inl (.inr h)
      · exact .inr ⟨p, .inr h1, h2⟩
    · rintro ((h | h) | ⟨p, h1 | h1, h2⟩)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr ⟨p, h1, h2⟩)
      · exact .inr (.inr ⟨p, h1, h2⟩)
  | _ => simp [subst, HasS, HasP]

theorem hasK_subst {σ : Nat → GTy} {k : Nat} :
    ∀ (t : GTy), (t.subst σ).HasK k ↔ t.HasK k ∨ ∃ p, t.HasP p ∧ (σ p).HasK k := by
  intro t
  induction t with
  | tp p => simp [subst, HasK, HasP]
  | ptr t ih => simpa [subst, HasK, HasP] using ih
  | pair t u iht ihu =>
    simp only [subst, HasK, HasP, iht, ihu]
    constructor
    · rintro ((h | ⟨p, h1, h2⟩) | (h | ⟨p, h1, h2⟩))
      · exact .inl (.inl h)
      · exact .inr ⟨p, .inl h1, h2⟩
      · exact .inl (.inr h)
      · exact .inr ⟨p, .inr h1, h2⟩
    · rintro ((h | h) | ⟨p, h1 | h1, h2⟩)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr ⟨p, h1, h2⟩)
      · exact .inr (.inr ⟨p, h1, h2⟩)
  | _ => simp [subst, HasK, HasP]

end GTy

end AnyLean.Gen
