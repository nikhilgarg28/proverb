import Std

namespace Reference.Validity

/-- Exact decisions over a specified input domain. The relations describe the
permitted answers independently of the implementation. Incomplete analysis
and exhausted resources must be kept outside the rejection relation. -/
structure Stage (I O E : Type) where
  valid : I → O → Prop
  rejects : I → E → Prop
  check : I → Except E O
  accepts : ∀ i o, check i = .ok o ↔ valid i o
  errors : ∀ i e, check i = .error e ↔ rejects i e

namespace Stage

variable {I M O E F : Type}

theorem total (p : Stage I O E) (i : I) :
    (∃ o, p.valid i o) ∨ (∃ e, p.rejects i e) := by
  cases h : p.check i with
  | ok o => exact .inl ⟨o, (p.accepts ..).mp h⟩
  | error e => exact .inr ⟨e, (p.errors ..).mp h⟩

theorem unique (p : Stage I O E) (x : p.valid i a) (y : p.valid i b) : a = b := by
  exact Except.ok.inj (((p.accepts ..).mpr x).symm.trans ((p.accepts ..).mpr y))

theorem exclusive (p : Stage I O E) (yes : p.valid i o) (no : p.rejects i e) : False := by
  cases ((p.accepts ..).mpr yes).symm.trans ((p.errors ..).mpr no)

/-- An error from the downstream stage needs a valid intermediate.
    The implementation never constructs or searches for that witness. -/
-- plumbing: compose two certified decisions, retaining the stage that failed
def thenDo (p : Stage I M E) (q : Stage M O F) : Stage I O (Sum E F) where
  valid i o := ∃ m, p.valid i m ∧ q.valid m o
  rejects i
    | .inl e => p.rejects i e
    | .inr f => ∃ m, p.valid i m ∧ q.rejects m f
  check i := match p.check i with
    | .error e => .error (.inl e)
    | .ok m => match q.check m with
      | .error f => .error (.inr f)
      | .ok o => .ok o
  accepts i o := by
    simp only [← p.accepts, ← q.accepts]
    cases p.check i with
    | error => simp
    | ok m => simp; cases q.check m <;> simp
  errors i err := by
    cases err <;> simp only [← p.errors, ← p.accepts, ← q.errors] <;>
      cases p.check i with
      | error => simp
      | ok m => simp; cases q.check m <;> simp

end Stage

/-- Package an existing total checker when the rule specifies the decision
but leaves diagnostic choice open. The caller must still prove exact success
against an independent relation. Every error must be a genuine rejection. -/
-- plumbing: forget diagnostic detail when certifying a verdict alone
def Stage.ofDecision {I O E : Type} (run : I → Except E O) (allowed : I → O → Prop)
    (exactly : ∀ i o, run i = .ok o ↔ allowed i o) : Stage I O Unit where
  valid := allowed
  rejects i _ := ¬ ∃ o, allowed i o
  check i := (run i).mapError fun _ => ()
  accepts i o := by
    rw [← exactly]
    cases run i <;> simp [Except.mapError]
  errors i e := by
    cases e
    simp only [← exactly]
    cases run i <;> simp [Except.mapError]

/-- Any finite sequence of permitted transformations, including zero. -/
inductive Steps (step : S → S → Prop) : S → S → Prop where
  | refl : Steps step s s
  | next : step s t → Steps step t u → Steps step s u

theorem Steps.mono {first second : S → S → Prop} (h : ∀ {s t}, first s t → second s t)
    (path : Steps first a b) : Steps second a b := by
  induction path with
  | refl => exact .refl
  | next step _ ih => exact .next (h step) ih

/-- A deterministic stage may allow many evaluation orders. Each rule
preserves one observation and descends in one well-founded order. Progress
and finality are stated for the whole transition relation. -/
structure Normalization (step : S → S → Prop) (final : S → O → Prop) where
  meaning : S → O
  smaller : S → S → Prop
  wellFounded : WellFounded smaller
  preserves : ∀ {s t}, step s t → meaning s = meaning t
  decreases : ∀ {s t}, step s t → smaller t s
  reads : ∀ {s o}, final s o → meaning s = o
  stops : ∀ {s o}, final s o → ∀ t, ¬ step s t
  progress : ∀ s, (∃ o, final s o) ∨ ∃ t, step s t

namespace Normalization
variable {step : S → S → Prop} {final : S → O → Prop} (p : Normalization step final)

include p
theorem preserves_steps (path : Steps step s t) : p.meaning s = p.meaning t := by
  induction path with
  | refl => rfl
  | next first _ ih => exact (p.preserves first).trans ih

/-- Strong normalization rules out even an unfair infinite schedule. -/
theorem terminates : WellFounded (fun t s => step s t) :=
  Subrelation.wf (fun h => p.decreases h) p.wellFounded

theorem finishes (s : S) : ∃ t, Steps step s t ∧ final t (p.meaning s) := by
  induction s using p.terminates.induction with
  | h s ih =>
    rcases p.progress s with ⟨o, done⟩ | ⟨t, next⟩
    · exact ⟨s, .refl, (p.reads done).symm ▸ done⟩
    · obtain ⟨u, path, done⟩ := ih t next
      exact ⟨u, .next next path, p.preserves next ▸ done⟩

theorem unique_outcome (left : Steps step s t) (right : Steps step s u)
    (one : final t a) (two : final u b) : a = b :=
  ((p.preserves_steps left).trans (p.reads one)).symm.trans ((p.preserves_steps right).trans (p.reads two))

/-- Compare final states through a chosen observation. For program stages
the observation retains the complete successful tree and forgets diagnostic
choice on rejection. Justification of each reported diagnostic is separate. -/
-- plumbing: project a terminal observation without changing the legal transitions
def observe (view : O → V) :
    Normalization step (fun s v => ∃ o, final s o ∧ view o = v) where
  meaning s := view (p.meaning s)
  smaller := p.smaller
  wellFounded := p.wellFounded
  preserves h := congrArg view (p.preserves h)
  decreases := p.decreases
  reads := fun ⟨_, done, eq⟩ => (congrArg view (p.reads done)).trans eq
  stops := fun ⟨_, done, _⟩ => p.stops done
  progress s := (p.progress s).imp_left (fun ⟨o, done⟩ => ⟨view o, o, done, rfl⟩)

/-- Add a transformation to a total stage on the same observable domain.
Only this rule's obligations are new. The resulting certificate covers
all schedules mixing it with any number of previously registered steps. -/
-- plumbing: extend a normalization certificate by one checked transition relation
def extend (added : S → S → Prop)
    (preserve : ∀ {s t}, added s t → p.meaning s = p.meaning t)
    (decrease : ∀ {s t}, added s t → p.smaller t s)
    (stop : ∀ {s o}, final s o → ∀ t, ¬ added s t) :
    Normalization (fun s t => step s t ∨ added s t) final where
  meaning := p.meaning
  smaller := p.smaller
  wellFounded := p.wellFounded
  preserves := fun h => h.elim p.preserves preserve
  decreases := fun h => h.elim p.decreases decrease
  reads := p.reads
  stops := fun done t h => h.elim (p.stops done t) (stop done t)
  progress s := (p.progress s).imp_right (fun ⟨t, h⟩ => ⟨t, Or.inl h⟩)

end Normalization

end Reference.Validity
