import Reference.Validity.EquationValue

/-! At a resolved block boundary, compare the outgoing statement
against the expected type after ordinary checking and conversion.
The live predicate includes identities bound inside that statement.
Module resolution supplies the audience. Only the resulting type is
tested, never an intermediate proof or a definition receipt. -/
namespace Reference.Validity.ProofBoundary
open EquationPattern OpeningIdentity VisibleOpening OpeningAudience

-- spec: logic.unfold.scope
structure Boundary where
  live : Nat → Bool
  policy : Policy
  audience : Audience
  expected : Expr

-- spec: logic.unfold.scope
def fits (live : Nat → Bool) : Expr → Bool
  | .leaf (.localId i) => live i
  | .leaf _ => true
  | .app f x => fits live f && fits live x

-- spec: logic.unfold.scope
def Closed (live : Nat → Bool) (q : Expr) :=
  ∀ i, Mentions (.localId i) q → live i = true

-- spec: logic.unfold.scope
theorem closed (live : Nat → Bool) (q : Expr) : fits live q = true ↔ Closed live q := by
  induction q with
  | leaf a =>
    constructor
    · intro h i m; cases m; exact h
    · intro h; cases a <;> try rfl
      exact h _ .leaf
  | app f x l r =>
    rw [fits,Bool.and_eq_true,l,r]
    constructor
    · exact fun h i m => ((both ..).mp m).elim (h.1 i) (h.2 i)
    · exact fun h => ⟨fun i m => h i (.fn m),fun i m => h i (.arg m)⟩

-- spec: logic.unfold.scope logic.unfold.privacy
def Allowed (b : Boundary) (q : Expr) :=
  q = b.expected ∧ Closed b.live q ∧ VisibleTo b.policy b.audience q

-- spec: logic.unfold.scope logic.unfold.privacy
def permit (b : Boundary) (q : Expr) :=
  decide (q = b.expected) && fits b.live q && safe b.policy b.audience q

-- spec: logic.unfold.scope logic.unfold.privacy
theorem permitted (b : Boundary) (q : Expr) : permit b q = true ↔ Allowed b q := by
  simp only [permit,Bool.and_eq_true,decide_eq_true_eq,closed,visible,Allowed,and_assoc]

-- spec: logic.unfold.scope logic.unfold.privacy
def leave (b : Boundary) (q : Expr) : Except Unit Expr :=
  if permit b q then .ok q else .error ()

-- spec: logic.unfold.scope logic.unfold.privacy
theorem leaves (b : Boundary) (q v : Expr) : leave b q = .ok v ↔ Allowed b q ∧ q = v := by
  rw [leave,← permitted]; split <;> simp_all

-- spec: logic.unfold.scope logic.unfold.privacy
theorem stops (b : Boundary) (q : Expr) (e : Unit) : leave b q = .error e ↔ ¬ Allowed b q := by
  cases e
  simp [leave,← permitted]

-- spec: logic.unfold.scope logic.unfold.privacy
def stage (b : Boundary) : Stage Expr Expr Unit :=
  ⟨fun q v => Allowed b q ∧ q = v,fun q _ => ¬ Allowed b q,leave b,leaves b,stops b⟩

-- spec: logic.unfold.scope
theorem local_reference (b : Boundary) (q : Expr) (i : Nat)
    (ref : Mentions (.localId i) q) (gone : b.live i = false) :
    leave b q = .error () := by
  apply (stops ..).mpr
  exact fun ok => Bool.false_ne_true (gone.symm.trans (ok.2.1 i ref))

end Reference.Validity.ProofBoundary
