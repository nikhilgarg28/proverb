import Reference.Validity.LawApply

/-! In an interpretation of the argument types and propositions,
proving a law means giving the indicated proof for every legal
assignment. Generic code may instantiate it at a single legal call.
No decision procedure for the propositions is needed. -/
namespace Reference.Validity.LawMeaning
open LawApply

variable {A T P E : Type} (typed : A → T → Prop) (holds : P → Prop)

-- spec: gen.trait.laws
def Proves : Telescope A T P → Prop
  | .conclusion fact => holds fact
  | .binder ty rest => ∀ x, typed x ty → Proves (rest x)

-- spec: gen.trait.laws
theorem instantiate {s : Telescope A T P} {xs : List A} {fact : P}
    (term : Proves typed holds s) (application : Applies typed s xs fact) : holds fact := by
  induction application with
  | done => exact term
  | next h _ ih => exact ih (term _ h)

-- spec: gen.trait.laws
theorem universal (s : Telescope A T P) :
    Proves typed holds s ↔ ∀ xs fact, Applies typed s xs fact → holds fact := by
  constructor
  · exact fun term _ _ => instantiate typed holds term
  · induction s with
    | conclusion fact => exact fun calls => calls [] fact .done
    | binder ty rest ih =>
      intro calls x ok
      exact ih x fun xs fact app => calls (x :: xs) fact (.next ok app)

-- spec: gen.trait.laws
theorem calls (p : Stage (A × T) Unit E) (s : Telescope A T P) :
    Proves (accepts p) holds s ↔ ∀ xs fact, call p s xs = .ok fact → holds fact := by
  simp only [universal,applied]

-- spec: gen.trait.laws
theorem counterexample (s : Telescope A T P) (xs : List A) (fact : P)
    (app : Applies typed s xs fact) (no : ¬ holds fact) : ¬ Proves typed holds s :=
  fun term => no (instantiate typed holds term app)

end Reference.Validity.LawMeaning
