import Reference.Validity.LawClosure

/-! Only a successfully extracted plan has a program verdict. A
missing symbol, unfilled argument or absent source job is a failure
of the plan judgment and supplies no proof of program invalidity. -/
namespace Reference.Validity.LawReview
open LawGraph LawOrder LawAdmission

-- spec: core.check.generic-logic
def review (p : Checks) (q : Plan) : Except Unit Bool :=
  match builtGraph : build q with
  | .error _ => .error ()
  | .ok edges => .ok (ready p ⟨q,edges,(built ..).mp builtGraph⟩)

-- spec: core.check.generic-logic
def Approved (p : Checks) (q : Plan) :=
  (∃ r, Ordered q r) ∧
    ∀ k ∈ q.keys, p.kernel.valid k.decl () ∧ p.totality.valid k.decl ()

-- spec: core.check.generic-logic
theorem reviewed (p : Checks) (q : Plan) (b : Bool) :
    review p q = .ok b ↔ (∃ es, Builds q es) ∧ (b = true ↔ Approved p q) := by
  rw [review]
  split
  · rename_i he
    simp only [← built,he]
    simp
  · rename_i es he
    let g : Prepared := ⟨q,es,(built ..).mp he⟩
    have correct : ready p g = true ↔ Approved p q := checked p g
    simp only [← built,he,Except.ok.injEq,exists_eq',true_and,← correct]
    exact Bool.eq_iff_iff.trans ⟨Iff.symm,Iff.symm⟩

-- spec: core.check.generic-logic
theorem incomplete (p : Checks) (q : Plan) (e : Unit) :
    review p q = .error e ↔ ¬ ∃ es, Builds q es := by
  cases e
  rw [review]
  split <;> rename_i he <;> simp [← built,he]

-- spec: core.check.generic-logic
def stage (p : Checks) : Stage Plan Bool Unit :=
  ⟨fun q b => (∃ es, Builds q es) ∧ (b = true ↔ Approved p q),
    fun q _ => ¬ ∃ es, Builds q es,review p,reviewed p,incomplete p⟩

-- spec: core.check.generic-logic
theorem success (p : Checks) (q : Plan) :
    review p q = .ok true ↔ (∃ es, Builds q es) ∧ Approved p q := by
  simp [reviewed]

-- spec: core.check.generic-logic
theorem failure (p : Checks) (q : Plan) :
    review p q = .ok false ↔ (∃ es, Builds q es) ∧ ¬ Approved p q := by
  simp [reviewed]

-- spec: core.check.generic-logic
theorem untouched (p : Checks) (q : Plan) (k : LawTarget.Key)
    (root : k ∈ q.keys) (ok : review p q = .ok true) :
    p.kernel.valid k.decl () ∧ p.totality.valid k.decl () :=
  ((success ..).mp ok).2.2 k root

end Reference.Validity.LawReview
