import Reference.Validity.EquivalenceStage

/-! Arbitrary-order evaluation of the *resolved* structural derive and
exact-helper query. The helper bound can be inspected speculatively. Its
failure is observable only after the derive succeeds. -/
namespace Reference.Validity.EquivalenceOrder
open Reference.Validity.Equivalence Reference.Validity.DerivedRelation Reference.Validity.EquivalenceStage

variable {ι : Type} {A : ι → Type} {schema : Schema ι} {r : ∀ i, A i → A i → Prop}

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
inductive Obligation (ι : Type) where
  | request | parent | component (field : ι) | helperBound

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
inductive Outcome where
  | success | helperError | deriveError
  deriving DecidableEq

/-- An upstream failure determines the result even if an unavailable
helper bound has already been seen. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def merge : Outcome → Outcome → Outcome
  | .deriveError, _ | _, .deriveError => .deriveError
  | .helperError, _ | _, .helperError => .helperError
  | .success, .success => .success

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def inspect (q : Query schema r) : Obligation ι → Outcome
  | .request => if q.requested q.site q.level then .success else .deriveError
  | .parent => if (parentOf q.level).all (q.parent q.site) then .success else .deriveError
  | .component i => if q.component i q.level then .success else .deriveError
  | .helperBound => if q.level = .exactEquiv then .success else .helperError

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
inductive State (ι : Type) where
  | pending (work : List (Obligation ι)) (seen : Outcome)
  | done (out : Outcome)

/-- Remove any one occurrence of a pending obligation, or return a completed verdict. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
inductive CheckStep (q : Query schema r) : State ι → State ι → Prop where
  | inspectOne (before after : List (Obligation ι)) (job : Obligation ι) (seen : Outcome) :
      CheckStep q (.pending (before ++ job :: after) seen)
        (.pending (before ++ after) (merge seen (inspect q job)))
  | finish (seen : Outcome) : CheckStep q (.pending [] seen) (.done seen)

/-- A second rule may stop as soon as a failed derive obligation is known. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
inductive EarlyExit : State ι → State ι → Prop where
  | deriveFailure (remaining : List (Obligation ι)) : EarlyExit (.pending remaining .deriveError) (.done .deriveError)

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
abbrev Step (q : Query schema r) (s t : State ι) := CheckStep q s t ∨ EarlyExit s t

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def start (schema : Schema ι) : State ι := .pending
  (.request :: .helperBound :: .parent :: schema.root.fields.map .component) .success

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def summary (q : Query schema r) : List (Obligation ι) → Outcome
  | [] => .success
  | j :: js => merge (inspect q j) (summary q js)

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def meaning (q : Query schema r) : State ι → Outcome
  | .pending work seen => merge seen (summary q work)
  | .done o => o

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem merge_assoc (x y z : Outcome) : merge (merge x y) z = merge x (merge y z) := by
  cases x <;> cases y <;> cases z <;> rfl

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem merge_comm (x y : Outcome) : merge x y = merge y x := by cases x <;> cases y <;> rfl

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem take_any (q : Query schema r) (pre post : List (Obligation ι)) (j : Obligation ι) :
    summary q (pre ++ j :: post) = merge (inspect q j) (summary q (pre ++ post)) := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, summary, ih]
    rw [← merge_assoc, merge_comm (inspect q x) (inspect q j), merge_assoc]

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem check_preserves {q : Query schema r} (h : CheckStep q s t) : meaning q s = meaning q t := by
  cases h with
  | inspectOne pre post j seen => exact (congrArg (merge seen) (take_any q pre post j)).trans (merge_assoc ..).symm
  | finish seen => cases seen <;> rfl

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def rank : State ι → Nat
  | .pending work _ => work.length + 1
  | .done _ => 0

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
private def checkNormalization (q : Query schema r) : Normalization (CheckStep q) (fun s o => s = .done o) where
  meaning := meaning q
  smaller t s := rank t < rank s
  wellFounded := (measure rank).wf
  preserves := check_preserves
  decreases h := by cases h <;> simp [rank] <;> omega
  reads h := by cases h; rfl
  stops h _ next := by cases h; cases next
  progress := fun
    | .done o => .inl ⟨o, rfl⟩
    | .pending [] seen => .inr ⟨_, .finish seen⟩
    | .pending (j :: js) seen => .inr ⟨_, .inspectOne [] js j seen⟩

/-- Register the early exit by proving what it does to the shared meaning
and rank. The check rules and every order of those rules are inherited. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def normalization (q : Query schema r) : Normalization (Step q) (fun s o => s = .done o) :=
  (checkNormalization q).extend EarlyExit (by intro _ _ h; cases h; rfl)
    (by intro _ _ h; cases h; simp [checkNormalization, rank])
    (by intro _ _ done _ next; cases done; cases next)

/-- From any fork (including intermediate states reached by distinct
rules), both continuations can reach exactly the same final state. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem joins {q : Query schema r} (left : Steps (Step q) s t) (right : Steps (Step q) s u) :
    ∃ o, Steps (Step q) t (.done o) ∧ Steps (Step q) u (.done o) := by
  let p := normalization q
  obtain ⟨_, l, rfl⟩ := p.finishes t
  obtain ⟨_, k, rfl⟩ := p.finishes u
  exact ⟨_, l, ((p.preserves_steps right).symm.trans (p.preserves_steps left)) ▸ k⟩

-- spec: gen.derive.exact-equiv
theorem field_summary (q : Query schema r) (fields : List ι) :
    summary q (fields.map .component) =
      if fields.all (fun i => q.component i q.level) then .success else .deriveError := by
  induction fields with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, summary, inspect, ih, List.all_cons]
    have combine (a b : Bool) :
        merge (if a then .success else .deriveError) (if b then .success else .deriveError) =
          (if a && b then .success else .deriveError) := by cases a <;> cases b <;> rfl
    exact combine _ _

/-- Independent normative outcomes from the existing declarative stage
contract. Eligibility is a proposition about the request, parent and all
compared fields. It makes no reference to this machine's steps. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def Spec (q : Query schema r) : Outcome → Prop
  | .deriveError => ¬ q.Eligible
  | .helperError => q.Eligible ∧ q.level ≠ .exactEquiv
  | .success => q.Eligible ∧ q.level = .exactEquiv

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem initial_spec (q : Query schema r) (o : Outcome) : meaning q (start schema) = o ↔ Spec q o := by
  simp only [start, meaning, summary, field_summary, inspect]
  cases o <;> simp only [Spec, ← eligible_iff, Query.checkRequest]
  all_goals
    cases q.requested q.site q.level <;> cases (parentOf q.level).all (q.parent q.site) <;>
      cases schema.root.fields.all (fun i => q.component i q.level) <;> by_cases h : q.level = .exactEquiv <;>
      simp [h, merge]

/-- Sound and complete for *all* legal schedules. Strong normalization
and progress above ensure that every maximal schedule finishes. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem outcomes_iff (q : Query schema r) (o : Outcome) :
    Steps (Step q) (start schema) (.done o) ↔ Spec q o := by
  constructor
  · intro path; exact (initial_spec q o).mp ((normalization q).preserves_steps path)
  · intro valid
    obtain ⟨_, path, rfl⟩ := (normalization q).finishes (start schema)
    exact (initial_spec q o).mpr valid ▸ path

/-- The existing typed pipeline reconstructs a proof of equality on
success. The observable errors retain which of the two stages failed. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem agrees_with_pipeline {a b : V (A := A) schema} (h : Rel schema r a b) (q : Query schema r) (o : Outcome) :
    Steps (Step q) (start schema) (.done o) ↔
      match o with
      | .success => ∃ proof, (pipeline h).check q = .ok proof
      | .deriveError => (pipeline h).check q = .error (.inl ())
      | .helperError => (pipeline h).check q = .error (.inr ()) := by
  rw [outcomes_iff]
  cases o with
  | success => exact (success_domain h q).symm
  | deriveError => exact (pipeline_errors h q).1.symm
  | helperError => exact (pipeline_errors h q).2.symm

/-- Scheduling freedom is real: inspecting the derive request and
inspecting the helper bound leave different obligations pending. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem initial_fork (q : Query schema r) :
    ∃ left right, Step q (start schema) left ∧ Step q (start schema) right ∧ left ≠ right := by
  let tail := Obligation.parent :: schema.root.fields.map Obligation.component
  refine ⟨_, _, Or.inl (CheckStep.inspectOne [] (.helperBound :: tail) .request .success),
    Or.inl (CheckStep.inspectOne [.request] tail .helperBound .success), ?_⟩
  intro eq
  cases eq

/-- This query returns a verdict. Here both raw failure origins observe as
false. A stage returning a program must retain that complete program. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def successful : Outcome → Bool
  | .success => true
  | .deriveError | .helperError => false

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
inductive EarlyHelper : State ι → State ι → Prop where
  | failed (work : List (Obligation ι)) : EarlyHelper (.pending work .helperError) (.done .helperError)

/-- Early helper failure preserves the acceptance verdict even when another
schedule reports a derive failure. This certificate concerns verdicts alone.
The fixed pipeline's error-origin contract is characterized separately below. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def verdictNormalization (q : Query schema r) :
    Normalization (fun s t => Step q s t ∨ EarlyHelper s t)
      (fun s verdict => ∃ o, s = .done o ∧ successful o = verdict) :=
  ((normalization q).observe successful).extend EarlyHelper (by
    intro s t h
    cases h with
    | failed work =>
      change successful (merge .helperError (summary q work)) = false
      cases summary q work <;> rfl)
    (by intro s t h; cases h; change 0 < _ + 1; omega)
    (by intro s o done t next; obtain ⟨_, rfl, _⟩ := done; cases next)

/-- Counterexample for an extension: the derive is requested at Equiv
with no visible parent. Inspecting the helper first really finds that its
bound fails. Reporting that failure before settling the derive creates
two different raw error origins. They agree on rejection, as shown by
verdictNormalization. They cannot both meet a contract requiring identical origins. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem premature_rejection_inconsistent (base : Query schema r) :
    let q : Query schema r := { base with
      level := .equiv
      requested := fun _ _ => true
      parent := fun _ _ => false
      parentEvidence := by simp }
    ∀ extra : State ι → State ι → Prop,
      (∀ {s t}, Step q s t → extra s t) →
      (∀ work, extra (.pending work .helperError) (.done .helperError)) →
      ¬ Nonempty (Normalization extra (fun s o => s = .done o)) := by
  dsimp only
  intro extra old premature ⟨cert⟩
  let q : Query schema r := { base with
    level := .equiv
    requested := fun _ _ => true
    parent := fun _ _ => false
    parentEvidence := by simp }
  have ineligible : ¬ q.Eligible := by simp [Query.Eligible, Generates, parentOf, q]
  have derive : Steps extra (start schema) (.done .deriveError) :=
    ((outcomes_iff q .deriveError).mpr ineligible).mono old
  let tail := Obligation.parent :: schema.root.fields.map Obligation.component
  have first : Step q (start schema) (.pending (.request :: tail) .helperError) :=
    Or.inl (CheckStep.inspectOne [.request] tail .helperBound .success)
  have helper : Steps extra (start schema) (.done .helperError) :=
    .next (old first) (.next (premature _) .refl)
  have clash := cert.unique_outcome derive helper rfl rfl
  cases clash

end Reference.Validity.EquivalenceOrder
