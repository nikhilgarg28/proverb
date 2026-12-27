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

end Reference.Validity
