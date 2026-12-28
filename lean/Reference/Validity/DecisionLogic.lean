import Reference.Validity.DecisionFact

/-! Construct decisions with proof-dependent right operands. The
conjunction and disjunction propositions are the dependent encodings
of RFC 0042. No right operand is evaluated outside its premise. -/
namespace Reference.Validity.DecisionLogic
open DecisionFact

variable {P Q : Prop}

-- spec: logic.decide.forms logic.decide.decider
def boolean (b : Bool) : Decision (b = true) := ⟨b,Iff.rfl⟩

-- spec: logic.decide.forms
theorem truth (b : Bool) : (boolean b).result = b := rfl

-- spec: logic.decide.forms logic.decide
def negate (a : Decision P) : Decision (¬ P) :=
  ⟨!a.result,by rw [Bool.not_eq_true']; exact both a.correct false⟩

-- spec: logic.decide.forms logic.decide
theorem negated (a : Decision P) : (negate a).result = true ↔ ¬ P := (negate a).correct

-- spec: logic.decide.forms logic.decide
def iffBit (a : Decision P) (b : Decision Q) : Decision (P ↔ Q) :=
  ⟨a.result == b.result,by
    rw [beq_iff_eq]
    exact Bool.eq_iff_iff.trans (iff_congr a.correct b.correct)⟩

-- spec: logic.decide.forms logic.decide
theorem equivalent (a : Decision P) (b : Decision Q) :
    (iffBit a b).result = true ↔ (P ↔ Q) := (iffBit a b).correct

-- spec: logic.decide.forms logic.facts.flow
def guarded (a : Decision P) (R : P → Prop) (right : ∀ h, Decision (R h)) (fallback : Bool) :
    Bool :=
  if e : a.result = true then (right (a.correct.mp e)).result else fallback

-- spec: logic.decide.forms logic.facts.flow
theorem taken (a : Decision P) (R : P → Prop) (right : ∀ h, Decision (R h)) (fallback : Bool)
    (h : P) : guarded a R right fallback = (right h).result := by
  unfold guarded
  split
  · rfl
  · exact absurd (a.correct.mpr h) (by assumption)

-- spec: logic.decide.forms logic.facts.flow
theorem skipped (a : Decision P) (R : P → Prop) (right : ∀ h, Decision (R h)) (fallback : Bool)
    (h : ¬ P) : guarded a R right fallback = fallback := by
  unfold guarded
  split
  · exact (h (a.correct.mp (by assumption))).elim
  · rfl

-- spec: logic.decide.forms logic.decide logic.facts.flow
theorem and_law (a : Decision P) (R : P → Prop) (right : ∀ h, Decision (R h)) :
    guarded a R right false = true ↔ P ∧ (∀ h, R h) := by
  cases eq : a.result with
  | false =>
    have no : ¬ P := (both a.correct false).mp eq
    rw [skipped _ _ _ _ no]
    simp [no]
  | true =>
    have p := a.correct.mp eq
    rw [taken _ _ _ _ p,(right p).correct]
    exact ⟨fun yes => ⟨p,fun _ => yes⟩,fun yes => yes.2 p⟩

-- spec: logic.decide.forms logic.decide logic.facts.flow
theorem implies_law (a : Decision P) (R : P → Prop) (right : ∀ h, Decision (R h)) :
    guarded a R right true = true ↔ ∀ h, R h := by
  cases eq : a.result with
  | false =>
    have no : ¬ P := (both a.correct false).mp eq
    rw [skipped _ _ _ _ no]
    exact ⟨fun _ p => (no p).elim,fun _ => rfl⟩
  | true =>
    have p := a.correct.mp eq
    rw [taken _ _ _ _ p,(right p).correct]
    exact ⟨fun yes _ => yes,fun yes => yes p⟩

-- spec: logic.decide.forms logic.decide logic.facts.flow
theorem or_law (a : Decision P) (R : (¬ P) → Prop) (right : ∀ h, Decision (R h)) :
    guarded (negate a) R right true = true ↔ P ∨ (∀ h, R h) := by
  rw [implies_law]
  exact ⟨Or.inr,fun yes no => yes.elim (fun p => (no p).elim) (· no)⟩

-- spec: logic.decide.forms logic.decide.decider
def conjunction (a : Decision P) (R : P → Prop) (right : ∀ h, Decision (R h)) :
    Decision (P ∧ ∀ h, R h) := ⟨_,and_law a R right⟩

-- spec: logic.decide.forms logic.decide.decider
def implication (a : Decision P) (R : P → Prop) (right : ∀ h, Decision (R h)) :
    Decision (∀ h, R h) := ⟨_,implies_law a R right⟩

-- spec: logic.decide.forms logic.decide.decider
def disjunction (a : Decision P) (R : (¬ P) → Prop) (right : ∀ h, Decision (R h)) :
    Decision (P ∨ ∀ h, R h) := ⟨_,or_law a R right⟩

-- spec: logic.decide.forms logic.decide.decider
theorem binary (a : Decision P) (b : Decision Q) :
    ((conjunction a (fun _ => Q) (fun _ => b)).result = true ↔ P ∧ Q) ∧
    ((disjunction a (fun _ => Q) (fun _ => b)).result = true ↔ P ∨ Q) ∧
    ((implication a (fun _ => Q) (fun _ => b)).result = true ↔ (P → Q)) := by
  refine ⟨(and_law a (fun _ => Q) (fun _ => b)).trans ?_,
          (or_law a (fun _ => Q) (fun _ => b)).trans ?_,
          implies_law a (fun _ => Q) (fun _ => b)⟩
  · exact ⟨fun h => ⟨h.1,h.2 h.1⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩
  · constructor
    · intro h
      cases eq : a.result with
      | false =>
        have no : ¬ P := (both a.correct false).mp eq
        exact .inr (h.elim (fun p => (no p).elim) (· no))
      | true => exact .inl (a.correct.mp eq)
    · exact fun h => h.imp_right fun q _ => q

/-- A selected alternative carries its pattern environment. For an if
the index is a boolean and the evidence is the branch equation. -/
-- spec: logic.decide.forms logic.facts.flow
def branch {I : Type} {Env : I → Prop} (goal : (i : I) → Env i → Prop)
    (arms : ∀ i h, Decision (goal i h)) (i : I) (h : Env i) := (arms i h).result

-- spec: logic.decide.forms logic.facts.flow
theorem chosen {I : Type} {Env : I → Prop} (goal : (i : I) → Env i → Prop)
    (arms : ∀ i h, Decision (goal i h)) (i : I) (h : Env i) :
    branch goal arms i h = true ↔ goal i h := (arms i h).correct

-- spec: logic.decide.forms
theorem matches_guard (pattern : Decision P) (guard : P → Prop)
    (check : ∀ h, Decision (guard h)) :
    (conjunction pattern guard check).result = true ↔ P ∧ ∀ h, guard h := and_law ..

end Reference.Validity.DecisionLogic
