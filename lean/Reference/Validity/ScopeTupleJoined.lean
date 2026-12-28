import Reference.Validity.ScopeTupleExclusive

/-! An owned pair accounts for two occurrences in a ledger. Merge them
and validate the resulting share. Borrowed validation reaches the same
proposition without consuming either operand if the stakes differ. -/
namespace Reference.Validity.ScopeTupleJoined
open Proverb Proverb.Charter
variable {R : Type} {l : Ledger R} {k : Nat} {x y : R} {rest : List R}

-- spec: perm.rules.validate-two
def combine [Charter R] (l : Ledger R) (k : Nat) (x y : R) (rest : List R) :=
  l.set k (join x y :: rest)

variable [Charter R]

-- spec: perm.rules.validate-two
theorem merged (inv : Inv l) (two : (l k).Perm (x :: y :: rest)) :
    Step l (combine l k x y rest) ∧ Inv (combine l k x y rest) ∧ valid (join x y) := by
  have step := Step.merge l k x y rest two
  have next := step_inv inv step
  refine ⟨step,next,Proverb.Charter.validate (l := k) (rest := rest) next ?_⟩
  simp [Ledger.set]

-- spec: perm.rules.validate-two
theorem agreement (inv : Inv l) (two : (l k).Perm (x :: y :: rest))
    {P : Prop} (law : valid (join x y) → P) : P := law (merged inv two).2.2

-- spec: perm.rules.validate-two
theorem impossible (inv : Inv l) (no : ¬ valid (join x y)) :
    ¬ (l k).Perm (x :: y :: rest) := fun h => no (merged inv h).2.2

-- spec: perm.rules.validate-two perm.rules.validate-two.borrowed
theorem distinct (inv : Inv l) (a : x ∈ l k) (b : y ∈ l k) (ne : x ≠ y) :
    ∃ tail, (l k).Perm (x :: y :: tail) ∧
      Step l (combine l k x y tail) ∧ Inv (combine l k x y tail) ∧ valid (join x y) := by
  obtain ⟨tail,p⟩ := (ScopeTupleShares.count a b).resolve_left ne
  exact ⟨_,p,merged inv p⟩

-- spec: perm.rules.validate-two
theorem reuse (inv : Inv l) (a : x ∈ l k) (b : y ∈ l k) (ne : x ≠ y)
    (fresh : l j = []) : Inv (l.set j [join x y]) :=
  step_inv inv (.create _ _ _ fresh (ScopeTupleShares.validate inv a b ne))

-- spec: perm.rules.validate-two
theorem update (inv : Inv l) (two : (l k).Perm (x :: y :: rest))
    (frame : ∀ f, valid (join y f) → valid (join z f)) :
    Inv ((l.set k (z :: x :: rest)).set k (join x z :: rest)) := by
  have next := step_inv inv (.update l k y z (x :: rest)
    (two.trans (List.Perm.swap _ _ _)) frame)
  apply step_inv next (.merge _ k x z rest ?_)
  simp only [Ledger.set,ite_true]
  exact List.Perm.swap _ _ _

/- At these three applications the required normalized propositions have
distinct heads. An explicit proof term must have the requested type,
even if another proposition is also provable. -/
-- spec: perm.rules.validate-two
inductive Claim where
  | equality (a b : Nat)
  | distinctStakes (a b : Nat)
  | joined (a b : Nat)
  | frame (old new : Nat)
  deriving DecidableEq

-- spec: perm.rules.validate-two
def supply (expected got : Claim) : Except Unit Claim :=
  if expected = got then .ok got else .error ()

-- spec: perm.rules.validate-two
theorem supplied (expected got out : Claim) :
    supply expected got = .ok out ↔ expected = got ∧ got = out := by
  rw [supply,guard_success,Except.ok.injEq]

-- spec: perm.rules.validate-two
def stage (expected : Claim) :=
  Stage.ofDecision (supply expected) (fun got out => expected = got ∧ got = out) (supplied expected)

-- spec: perm.rules.validate-two
theorem wrong_frame : (stage (.frame 1 1)).check (.equality 0 0) = .error () := by
  rw [Stage.errors]; rintro ⟨_,h,_⟩; cases h

-- spec: perm.rules.validate-two
theorem wrong_distinct : (stage (.distinctStakes 0 1)).check (.equality 0 0) = .error () := by
  rw [Stage.errors]; rintro ⟨_,h,_⟩; cases h

-- spec: perm.rules.validate-two
theorem wrong_result : (stage (.equality 0 1)).check (.joined 0 1) = .error () := by
  rw [Stage.errors]; rintro ⟨_,h,_⟩; cases h

end Reference.Validity.ScopeTupleJoined
