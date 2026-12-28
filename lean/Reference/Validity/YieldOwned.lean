import Reference.Validity.YieldColumns

/-! Keep the effect of the ordinary return operand. A move
records the home whose contents are missing afterwards. A copy,
a proof, or a value built independently leaves no missing home.
Parent identities are those of the calling convention after
resolving projections. -/
namespace Reference.Validity.YieldOwned
open YieldColumns

-- spec: fn.accessor.mixed core.check.accessor-def core.check.return
structure Context where
  lent : List Nat
  moves : Nat → List Nat

variable (c : Context)

-- spec: fn.accessor.mixed core.check.accessor-def core.check.return
def Intact (xs : List Nat) := ∀ n ∈ xs, ∀ i ∈ c.moves n, i ∉ c.lent

-- spec: fn.accessor.mixed core.check.accessor-def core.check.return
def preserves (xs : List Nat) :=
  xs.all (fun n => (c.moves n).all (fun i => c.lent.all (fun j => decide (i ≠ j))))

-- spec: fn.accessor.mixed core.check.accessor-def core.check.return
theorem intact (xs : List Nat) : preserves c xs = true ↔ Intact c xs := by
  simp only [Intact,preserves,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h n a i b m; exact h n a i b i m rfl
  · intro h n a i b j m eq; cases eq; exact h n a i b m

-- spec: fn.accessor.mixed core.check.accessor-def core.check.return
def check (v : View) : Except Unit View :=
  if preserves c v.values then .ok v else .error ()

-- spec: fn.accessor.mixed core.check.accessor-def core.check.return
theorem checked (v w : View) :
    check c v = .ok w ↔ Intact c v.values ∧ v = w := by
  rw [check,← intact]
  split <;> simp_all

-- spec: fn.accessor.mixed core.check.accessor-def core.check.return
def stage := Stage.ofDecision (check c) (fun v w => Intact c v.values ∧ v = w) (checked c)

-- spec: fn.accessor.mixed core.check.accessor-def core.check.return
theorem missing {v : View} (p : n ∈ v.values) (gone : i ∈ c.moves n) (held : i ∈ c.lent) :
    (stage c).check v = .error () := by
  rw [Stage.errors]
  rintro ⟨_,a,_⟩
  exact a n p i gone held

end Reference.Validity.YieldOwned
