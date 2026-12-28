import Reference.Validity.DecisionAtom

/-! Numeric operands here are their mathematical values. This covers
the embeddings of natural numbers, integers and the bounded integer
models. Chains share the middle operand between successive links. -/
namespace Reference.Validity.DecisionPrimitive
open DecisionAtom DecisionLogic DecisionFact
open Reference.Validity.Equivalence (ExactLaws)

-- spec: logic.decide.forms logic.decide
def compare (x y : Int) : Op → Bool
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (y < x)
  | .ge => decide (y ≤ x)
  | .equality .identity | .equality .related => decide (x = y)
  | .equality .different | .equality .unrelated => decide (x ≠ y)

-- spec: logic.decide.forms logic.decide
def Holds (x y : Int) : Op → Prop
  | .lt => x < y
  | .le => x ≤ y
  | .gt => x > y
  | .ge => x ≥ y
  | .equality .identity | .equality .related => x = y
  | .equality .different | .equality .unrelated => x ≠ y

-- spec: logic.decide.forms logic.decide
theorem compared (x y : Int) (op : Op) : compare x y op = true ↔ Holds x y op := by
  cases op with
  | equality e => cases e <;> exact decide_eq_true_iff
  | _ => exact decide_eq_true_iff

-- spec: logic.decide.forms
def chain (x : Int) : List (Op × Int) → Bool
  | [] => true
  | (op,y) :: tail => compare x y op && chain y tail

-- spec: logic.decide.forms
inductive Related : Int → List (Op × Int) → Prop where
  | nil : Related x []
  | cons : Holds x y op → Related y tail → Related x ((op,y) :: tail)

-- spec: logic.decide.forms
theorem linked (x : Int) (tail : List (Op × Int)) :
    chain x tail = true ↔ Related x tail := by
  constructor
  · induction tail generalizing x with
    | nil => exact fun _ => .nil
    | cons link rest ih =>
      rcases link with ⟨op,y⟩
      rw [chain,Bool.and_eq_true,compared]
      exact fun h => .cons h.1 (ih y h.2)
  · intro good
    induction good with
    | nil => rfl
    | cons h _ ih => rw [chain,Bool.and_eq_true,compared]; exact ⟨h,ih⟩

-- spec: logic.decide.forms logic.decide
def bits (x y : Bool) : Equality → Bool
  | .identity | .related => x == y
  | .different | .unrelated => x != y

-- spec: logic.decide.forms logic.decide
theorem booleans (x y : Bool) :
    (bits x y .identity = true ↔ x = y) ∧ (bits x y .related = true ↔ x = y) ∧
    (bits x y .different = true ↔ x ≠ y) ∧ (bits x y .unrelated = true ↔ x ≠ y) := by
  cases x <;> cases y <;> decide

-- spec: logic.decide.forms gen.std.decidable-eq
def test {A : Type} (entry : DecidableMember.Entry A) (x y : A) : Equality → Bool
  | .identity | .related => entry.same x y
  | .different | .unrelated => !entry.same x y

-- spec: logic.decide.forms gen.std.decidable-eq
def Meaning {A : Type} (rel : A → A → Prop) (x y : A) : Equality → Prop
  | .identity => x = y
  | .different => x ≠ y
  | .related => rel x y
  | .unrelated => ¬ rel x y

-- spec: logic.decide.forms gen.std.decidable-eq
theorem opaque_law {A : Type} (entry : DecidableMember.Entry A) (rel : A → A → Prop)
    (x y : A) (op : Equality) (law : needsExact op = true → ExactLaws rel) :
    test entry x y op = true ↔ Meaning rel x y op := by
  cases op with
  | identity => exact entry.decides x y
  | different => exact DecidableMember.negative entry x y
  | related => exact (DecidableMember.relation entry rel (law rfl) x y).1
  | unrelated =>
    rw [test,Bool.not_eq_true']
    exact (DecidableMember.relation entry rel (law rfl) x y).2

-- spec: logic.decide.forms logic.decide.decider
theorem installed {A : Type} (rel : A → A → Prop) (x y : A)
    (entry : Option (DecidableMember.Entry A)) (law : Option (PLift (ExactLaws rel)))
    (facts : DecisionCall.Facts) (t : Nat) (op : Equality)
    (ok : select (scope entry law facts) (.comparison t op) = some (.same t)) :
    ∃ e, entry = some e ∧ (test e x y op = true ↔ Meaning rel x y op) := by
  obtain ⟨⟨e,he⟩,exactLaw⟩ := (evidence ..).mp ok
  refine ⟨e,he,opaque_law _ _ _ _ _ ?_⟩
  intro required
  obtain ⟨p,_⟩ := exactLaw required
  exact p.down

end Reference.Validity.DecisionPrimitive
