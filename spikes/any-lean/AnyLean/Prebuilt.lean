/-
`gen.any.prebuilt` and the closed class `Prebuilt`.

Question: is the witness rule, checked once at a generic declaration, still
true of every instantiation that passes the class check at the
instantiation site? And does it give what it is for: every dictionary a
constructed trait value needs is either a constant or one another trait
value already refers to?

`pb p` says the parameter `p` of the declaration being checked has
`Prebuilt` in its bound.
-/
import AnyLean.Gen

namespace AnyLean.Prebuilt

open AnyLean.Gen GTy

/-- The class: no destructured type, no `using` key, and only parameters
that are themselves bounded by `Prebuilt`. -/
def Prebuilt (pb : Nat → Prop) (t : GTy) : Prop :=
  (∀ j, ¬ t.HasS j) ∧ (∀ k, ¬ t.HasK k) ∧ (∀ p, t.HasP p → pb p)

/-- The witness rule: exactly a destructured type, or a type that mentions
no destructured type and no parameter outside `Prebuilt`. Keys are left to
`gen.any.keys`. -/
def Witness (pb : Nat → Prop) (c : GTy) : Prop :=
  (∃ i, c = .sk i) ∨ ((∀ j, ¬ c.HasS j) ∧ (∀ p, c.HasP p → pb p))

/-- The check at an instantiation site whose own `Prebuilt` parameters are
`pb'`: every argument given for a `Prebuilt` parameter has the class there. -/
def ClassOK (pb pb' : Nat → Prop) (σ : Nat → GTy) : Prop :=
  ∀ p, pb p → Prebuilt pb' (σ p)

theorem prebuilt_subst {pb pb' : Nat → Prop} {σ : Nat → GTy} {t : GTy}
    (ht : Prebuilt pb t) (hσ : ClassOK pb pb' σ) : Prebuilt pb' (t.subst σ) := by
  obtain ⟨hs, hk, hp⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · intro j h
    rcases (hasS_subst t).1 h with h | ⟨p, hp', hj⟩
    · exact hs j h
    · exact (hσ p (hp p hp')).1 j hj
  · intro k h
    rcases (hasK_subst t).1 h with h | ⟨p, hp', hk'⟩
    · exact hk k h
    · exact (hσ p (hp p hp')).2.1 k hk'
  · intro q h
    obtain ⟨p, hp', hq⟩ := (hasP_subst t).1 h
    exact (hσ p (hp p hp')).2.2 q hq

/-- The witness rule survives instantiation. -/
theorem witness_subst {pb pb' : Nat → Prop} {σ : Nat → GTy} {c : GTy}
    (hc : Witness pb c) (hσ : ClassOK pb pb' σ) : Witness pb' (c.subst σ) := by
  rcases hc with ⟨i, rfl⟩ | ⟨hs, hp⟩
  · exact .inl ⟨i, rfl⟩
  · refine .inr ⟨?_, ?_⟩
    · intro j h
      rcases (hasS_subst c).1 h with h | ⟨p, hp', hj⟩
      · exact hs j h
      · exact (hσ p (hp p hp')).1 j hj
    · intro q h
      obtain ⟨p, hp', hq⟩ := (hasP_subst c).1 h
      exact (hσ p (hp p hp')).2.2 q hq

/-- `gen.any.keys` for a witness that is not exactly a destructured type,
checked at the generic declaration against the trait value type `a`, still
holds after instantiation: a `Prebuilt` argument carries no key. -/
theorem keys_subst {pb pb' : Nat → Prop} {σ : Nat → GTy} {c a : GTy}
    (hc : Witness pb c) (hσ : ClassOK pb pb' σ)
    (hk : ∀ k, c.HasK k → a.HasK k) :
    ∀ k, (c.subst σ).HasK k → (a.subst σ).HasK k := by
  intro k h
  rcases hc with ⟨i, rfl⟩ | ⟨_, hp⟩
  · simp [subst, HasK] at h
  · rcases (hasK_subst c).1 h with h | ⟨p, hp', hk'⟩
    · exact (hasK_subst a).2 (.inl (hk k h))
    · exact absurd hk' ((hσ p (hp p hp')).2.1 k)

/-- A dictionary built only from constants: no parameter and no
destructured type is left to supply one at run time. -/
def Constant (c : GTy) : Prop := (∀ j, ¬ c.HasS j) ∧ (∀ p, ¬ c.HasP p)

/-- Fully instantiated (the caller is monomorphic, so it has no `Prebuilt`
parameters), every witness is either a destructured type, whose dictionary
the source trait value already refers to, or needs only constant
dictionaries. This is the property `gen.any.compile` relies on. -/
theorem mono_witness {pb : Nat → Prop} {σ : Nat → GTy} {c : GTy}
    (hc : Witness pb c) (hσ : ClassOK pb (fun _ => False) σ) :
    (∃ i, c.subst σ = .sk i) ∨ Constant (c.subst σ) := by
  rcases witness_subst hc hσ with h | ⟨hs, hp⟩
  · exact .inl h
  · exact .inr ⟨hs, fun p h => hp p h⟩

/-! ## What the closed class rules out

Before the class was closed, a parameter bound by the old marker could be
instantiated with a destructured type (the marker held for it in the
destructure's scope), and nothing excluded keys. -/

/-- The old check: no key, parameters bounded by the marker, and nothing
said about destructured types. -/
def ClassOld (pb pb' : Nat → Prop) (σ : Nat → GTy) : Prop :=
  ∀ p, pb p → (∀ k, ¬ (σ p).HasK k) ∧ (∀ q, (σ p).HasP q → pb' q)

/-- `fn wrap<T: Prebuilt>(x: Pair<T>) -> AnyShow`, called with `T` a
destructured type: the old check passes and the witness becomes `Pair<T>`
for a destructured `T`, whose dictionary would be built at run time. -/
theorem old_class_breaks_witness :
    let c := GTy.pair (.tp 0) .base
    let pb := fun p => p = 0
    let σ := fun _ => GTy.sk 0
    Witness pb c ∧ ClassOld pb (fun _ => False) σ ∧ ¬ Witness (fun _ => False) (c.subst σ) := by
  refine ⟨.inr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j h; simp [HasS] at h
  · intro p h; simp [HasP] at h; exact h.symm
  · intro p _; exact ⟨fun k h => by simp [HasK] at h, fun q h => by simp [HasP] at h⟩
  · rintro (⟨i, h⟩ | ⟨hs, _⟩)
    · simp [subst] at h
    · exact hs 0 (by simp [subst, HasS])

/-- A generic wrapper that hides its argument, `fn hide<T: Show>(x: T) ->
AnyShow`, checked with a class that allows keys: the keys rule holds at the
declaration (`T` mentions no key) and fails for the instantiation
`T = Keep<k>`. -/
theorem keyed_argument_breaks_keys :
    let c := GTy.tp 0
    let a := GTy.base
    let σ := fun _ => GTy.key 0
    (∀ k, c.HasK k → a.HasK k) ∧ (c.subst σ).HasK 0 ∧ ¬ (a.subst σ).HasK 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [HasK, subst]

end AnyLean.Prebuilt
