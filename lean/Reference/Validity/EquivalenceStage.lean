import Reference.Validity.Stage
import Reference.Validity.DerivedRelation

/-! Two executable stages on the resolved RFC 0084 interface. The first
installs one requested structural derive. The second uses the resulting
evidence at a call of exact with an already established relational fact. -/
namespace Reference.Validity.EquivalenceStage
open Reference.Validity.Equivalence Reference.Validity.DerivedRelation

variable {ι : Type} {A : ι → Type} (schema : Schema ι) (r : ∀ i, A i → A i → Prop)

-- spec: gen.derive.exact-equiv
abbrev V := Value A schema.root schema.root

-- spec: gen.derive.exact-equiv
abbrev Rel : V (A := A) schema → V (A := A) schema → Prop := Related r

/-- Request and lookup results at resolved nominal types. Every visible
evidence entry has the laws of that very relation. A valid law may be absent. -/
-- spec: gen.derive.exact-equiv
structure Query where
  site : Site
  level : Level
  requested : Site → Level → Bool
  parent : Site → Level → Bool
  component : ι → Level → Bool
  parentEvidence : ∀ s l, parent s l = true → l.Laws (Rel schema r)
  evidence : ∀ i l, component i l = true → l.Laws (r i)

variable {schema r}

-- spec: gen.derive.exact-equiv
def Query.Eligible (q : Query schema r) : Prop :=
  Generates schema (fun s l => q.requested s l = true) (fun s l => q.parent s l = true)
    (fun i l => q.component i l = true) q.site q.level

-- spec: gen.derive.exact-equiv
def Query.checkRequest (q : Query schema r) : Bool :=
  q.requested q.site q.level &&
    ((parentOf q.level).all (q.parent q.site)) &&
    schema.root.fields.all (fun i => q.component i q.level)

-- spec: gen.derive.exact-equiv
theorem eligible_iff (q : Query schema r) : q.checkRequest = true ↔ q.Eligible := by
  unfold Query.checkRequest Query.Eligible Generates
  cases parentOf q.level <;> simp [Option.all, and_assoc]

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv gen.derive.exact-equiv
abbrev Entry {α : Type} (rel : α → α → Prop) := {l : Level // Declared rel l}

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv gen.derive.exact-equiv
def install (q : Query schema r) : Except Unit (Entry (Rel schema r)) :=
  if h : q.checkRequest then
    .ok ⟨q.level, generated_members schema ((eligible_iff q).mp h) (fun i => q.evidence i q.level)⟩
  else .error ()

/-- The independent output judgment fixes the installed level and requires
the declarative derive premises. The output type carries the ordinary law members. -/
-- spec: gen.derive.exact-equiv
theorem install_iff (q : Query schema r) (entry : Entry (Rel schema r)) :
    install q = .ok entry ↔ q.Eligible ∧ entry.val = q.level := by
  unfold install
  split <;> rename_i h
  · simp [(eligible_iff q).mp h, Subtype.ext_iff, eq_comm]
  · have no : ¬ q.Eligible := fun yes => h ((eligible_iff q).mpr yes)
    simp [no]

-- spec: gen.derive.exact-equiv
def installStage : Stage (Query schema r) (Entry (Rel schema r)) Unit where
  check := install
  valid q entry := q.Eligible ∧ entry.val = q.level
  rejects q _ := ¬ q.Eligible
  accepts := install_iff
  errors q e := by
    cases e
    rw [← eligible_iff]
    unfold install
    split <;> simp_all

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv gen.std.exact-equiv.helper
def exports : Level → Level → Bool
  | _, .partialEquiv => true
  | .partialEquiv, _ => false
  | _, .equiv => true
  | .equiv, .exactEquiv => false
  | .exactEquiv, .exactEquiv => true

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv gen.std.exact-equiv.helper
def context {rel : α → α → Prop} (entry : Entry rel) : Context rel where
  visible l := exports entry.val l = true
  evidence l := by
    obtain ⟨level, declared⟩ := entry
    have laws := (declarations ..).mp declared
    cases level <;> cases l <;> simp_all [exports, Level.Laws]
    all_goals first | exact laws.toPartialLaws | exact laws.toEquivLaws

-- spec: gen.std.exact-equiv.helper
def call {rel : α → α → Prop} {a b : α} (h : rel a b) (entry : Entry rel) :
    Except Unit (PLift (a = b)) :=
  if found : exports entry.val .exactEquiv then
    .ok ⟨helper_equality ((context entry).evidence _ found) h⟩
  else .error ()

-- spec: gen.std.exact-equiv.helper
theorem call_iff {rel : α → α → Prop} {a b : α} (h : rel a b) (entry : Entry rel) (out : PLift (a = b)) :
    call h entry = .ok out ↔ Helper (context entry) h out.down := by
  unfold call
  split <;> rename_i found
  · exact ⟨fun _ => .apply found, fun _ => rfl⟩
  · constructor
    · intro impossible; cases impossible
    · intro use
      exact False.elim (found ((helper_available (context entry) h).mp ⟨_, use⟩))

-- spec: gen.std.exact-equiv.helper
def callStage {rel : α → α → Prop} {a b : α} (h : rel a b) : Stage (Entry rel) (PLift (a = b)) Unit :=
  Stage.ofDecision (call h) (fun e out => Helper (context e) h out.down) (call_iff h)

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def pipeline {a b : V (A := A) schema} (h : Rel schema r a b) :=
  (installStage (schema := schema) (r := r)).thenDo (callStage h)

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem pipeline_accepts {a b : V (A := A) schema} (h : Rel schema r a b) (q : Query schema r)
    (out : PLift (a = b)) :
    (pipeline h).check q = .ok out ↔ ∃ entry : Entry (Rel schema r),
      q.Eligible ∧ entry.val = q.level ∧ Helper (context entry) h out.down := by
  rw [(pipeline h).accepts]
  exact ⟨fun ⟨e, ⟨ok, l⟩, use⟩ => ⟨e, ok, l, use⟩, fun ⟨e, ok, l, use⟩ => ⟨e, ⟨ok, l⟩, use⟩⟩

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem pipeline_errors {a b : V (A := A) schema} (h : Rel schema r a b) (q : Query schema r) :
    ((pipeline h).check q = .error (.inl ()) ↔ ¬ q.Eligible) ∧
    ((pipeline h).check q = .error (.inr ()) ↔ q.Eligible ∧ q.level ≠ .exactEquiv) := by
  constructor
  · exact (pipeline h).errors q (.inl ())
  rw [(pipeline h).errors]
  change (∃ e : Entry (Rel schema r), (q.Eligible ∧ e.val = q.level) ∧
    ¬ ∃ out : PLift (a = b), Helper (context e) h out.down) ↔ _
  have canUse (e : Entry (Rel schema r)) :
      (∃ out : PLift (a = b), Helper (context e) h out.down) ↔ e.val = .exactEquiv := by
    have liftProof : (∃ out : PLift (a = b), Helper (context e) h out.down) ↔
        ∃ same, Helper (context e) h same :=
      ⟨fun ⟨o, valid⟩ => ⟨o.down, valid⟩, fun ⟨eq, valid⟩ => ⟨⟨eq⟩, valid⟩⟩
    rw [liftProof, helper_available]
    cases e with | mk level _ => cases level <;> simp [context, exports]
  constructor
  · rintro ⟨e, ⟨ok, eq⟩, no⟩
    exact ⟨ok, fun exactLevel => no ((canUse e).mpr (eq.trans exactLevel))⟩
  · rintro ⟨ok, weak⟩
    let e : Entry (Rel schema r) := ⟨q.level, generated_members schema ok (fun i => q.evidence i q.level)⟩
    exact ⟨e, ⟨ok, rfl⟩, fun use => weak ((canUse e).mp use)⟩

/-- This existential success theorem does not assume the equality that a
successful call would produce. Together with pipeline_errors it partitions
every input into exactly one of the three observable outcomes. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem success_domain {a b : V (A := A) schema} (h : Rel schema r a b) (q : Query schema r) :
    (∃ out, (pipeline h).check q = .ok out) ↔ q.Eligible ∧ q.level = .exactEquiv := by
  obtain ⟨early, late⟩ := pipeline_errors h q
  constructor
  · rintro ⟨out, run⟩
    obtain ⟨_, ok, _, _⟩ := (pipeline_accepts h q out).mp run
    refine ⟨ok, ?_⟩
    cases level : q.level <;> first | rfl | (
      have stopped := late.mpr ⟨ok, by simp [level]⟩
      rw [run] at stopped
      contradiction)
  · rintro ⟨ok, exactLevel⟩
    cases run : (pipeline h).check q with
    | ok out => exact ⟨out, rfl⟩
    | error why =>
      cases why with
      | inl u => cases u; exact False.elim ((early.mp run) ok)
      | inr u => cases u; exact False.elim ((late.mp run).2 exactLevel)

end Reference.Validity.EquivalenceStage
