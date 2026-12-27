import Ownership

namespace Ground

/-- A common boundary for total deterministic decisions. The domain is a type:
new passes narrow it to the supported inputs rather than treating a skip as rejection. -/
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

theorem exclusive (p : Stage I O E) (yes : p.valid i o) (no : p.rejects i e) : False := by
  cases ((p.accepts ..).mpr yes).symm.trans ((p.errors ..).mpr no)

/-- An error from the downstream stage needs a valid intermediate.
    The implementation never constructs or searches for that witness. -/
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

namespace Local

structure Source where
  attrs : Marks
  fields : List Field
  body : List Cmd

structure Typed where
  kind : Kind
  body : List Cmd

/-- Monomorphic declarations, after field types and any Drop body have
    been checked. Each clause is stated directly over the field list. -/
def Admissible (a : Marks) (fs : List Field) : Prop :=
  (a.copy = true → a.linear = false ∧ a.drop = false ∧ ∀ f ∈ fs, f.kind = .copy) ∧
  ¬(a.linear = true ∧ a.drop = true) ∧
  ((∃ f ∈ fs, f.kind = .linear) → a.linear = true ∨ a.drop = true) ∧
  (a.logical = true → ∀ f ∈ fs, f.logical = true)

def Classification (a : Marks) (fs : List Field) (k : Kind) : Prop :=
  Admissible a fs ∧
  (k = .copy ↔ a.copy = true) ∧
  (k = .linear ↔ a.linear = true) ∧
  (k = .managed ↔ a.linear = false ∧ (a.drop = true ∨ ∃ f ∈ fs, f.kind = .managed))

theorem requirements (a : Marks) (fs : List Field) :
    (copyOK a fs && fieldsOK a fs && logicOK a fs) = true ↔ Admissible a fs := by
  simp [copyOK, fieldsOK, logicOK, Admissible]
  grind

theorem classes (a : Marks) (fs : List Field) (k : Kind) :
    classify a fs = some k ↔ Classification a fs k := by
  have distinct (h : Admissible a fs) (hc : a.copy = true) :
      ¬ ∃ f ∈ fs, f.kind = .managed := by
    rintro ⟨f,hf,hm⟩
    have := (h.1 hc).2.2 f hf
    cases hm.symm.trans this
  have clean (h : Admissible a fs) (hc : a.copy = true) :
      a.linear = false ∧ a.drop = false := ⟨(h.1 hc).1, (h.1 hc).2.1⟩
  unfold Classification classify
  have req := requirements a fs
  have managed : (fs.any fun f => decide (f.kind = .managed)) = true ↔ ∃ f ∈ fs, f.kind = .managed := by simp
  cases k <;> grind

def typing : Stage Source Typed Unit where
  valid s t := Classification s.attrs s.fields t.kind ∧ s.body = t.body
  rejects s _ := ¬Admissible s.attrs s.fields
  check s := match classify s.attrs s.fields with
    | some k => .ok ⟨k, s.body⟩
    | none => .error ()
  accepts s t := by
    rw [← classes]
    cases t; cases classify s.attrs s.fields <;> simp
  errors s e := by
    cases e
    unfold classify
    have req := requirements s.attrs s.fields
    grind

def elaboration : Stage Typed (List Op) Fault where
  valid t code := ∃ events, Valid t.kind .fresh t.body code events
  rejects t e := Reject t.kind .fresh t.body e
  check t := check t.kind .fresh t.body
  accepts _ _ := ⟨sound, fun ⟨_, h⟩ => complete h⟩
  errors _ _ := ⟨reject_sound, reject_complete⟩

def compile := typing.thenDo elaboration

theorem checkedThroughErasure (h : compile.check src = .ok code) :
    ∃ k obs, Classification src.attrs src.fields k ∧ Valid k .fresh src.body code obs ∧
      core k none code = true ∧ ∀ bits, run bits (erase code) = obs := by
  obtain ⟨t, ⟨cls, same⟩, obs, valid⟩ := (compile.accepts ..).mp h
  rw [same]
  exact ⟨t.kind, obs, cls, valid, preserves valid, fun _ => erasure valid (by simp [Represents, content])⟩

end Local
end Ground
