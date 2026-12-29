import Reference.Validity.CaptureLive

/-! Compose evidence, rebasing and permission acquisition on a single
resolved list. Ordinary named value captures have already contributed
their place restrictions to the definition site. The two orders check
the same inputs without reordering any operand or changing the site. -/
namespace Reference.Validity.CaptureCombined
open CaptureResolution (Binding)
open CaptureFacts (Fact)
open CaptureAcquire (Saved)

-- spec: fn.capture.by-type fn.capture.fact fn.capture.about
structure Context where
  schema : CaptureTypes.Schema
  site : CaptureEvidence.Site
  types : Nat → PermissionType.Request
  env : ClosureEntries.Env
  world : CaptureSearch.World

variable (c : Context)

-- spec: fn.capture.by-type fn.capture.fact
def inputs (xs : List Binding) := xs.filterMap (CaptureData.extract c.schema c.types)

-- spec: fn.capture.by-type fn.capture.fact fn.capture.about
def Valid (xs : List Binding) (o : List Fact × Saved) :=
  CaptureFacts.Valid c.schema c.site xs o.1 ∧
    Each (CaptureData.Admits c.env) (inputs c xs) o.2.entries ∧
    CaptureAcquire.Valid c.world o.2.entries o.2

-- spec: fn.capture.by-type fn.capture.fact fn.capture.about
def check (xs : List Binding) : Except Unit (List Fact × Saved) := do
  let gs ← (CaptureSchedule.stage c.schema c.site).check xs
  let s ← ((CaptureAcquire.pipeline c.env c.world).check (inputs c xs)).mapError (fun _ => ())
  return (gs,s)

-- spec: fn.capture.by-type fn.capture.fact fn.capture.about
def other (xs : List Binding) : Except Unit (List Fact × Saved) := do
  let s ← ((CaptureAcquire.pipeline c.env c.world).check (inputs c xs)).mapError (fun _ => ())
  let gs ← ((CaptureFacts.pipeline c.schema c.site).check xs).mapError (fun _ => ())
  return (gs,s)

-- spec: fn.capture.by-type fn.capture.fact fn.capture.about
theorem checked (xs : List Binding) (o : List Fact × Saved) :
    check c xs = .ok o ↔ Valid c xs o := by
  rcases o with ⟨gs,s⟩
  simp only [check,bind_ok,CaptureSchedule.equivalent,CaptureFacts.captured,
    observed_ok,CaptureAcquire.captured,pure,Except.pure,Except.ok.injEq,
    Prod.mk.injEq,Valid]
  constructor
  · rintro ⟨_,a,_,h,rfl,rfl⟩; exact ⟨a,h⟩
  · rintro ⟨a,h⟩; exact ⟨_,a,_,h,rfl,rfl⟩

-- spec: fn.capture.by-type fn.capture.fact fn.capture.about
theorem reversed (xs : List Binding) (o : List Fact × Saved) :
    other c xs = .ok o ↔ Valid c xs o := by
  rcases o with ⟨gs,s⟩
  simp only [other,bind_ok,observed_ok,CaptureFacts.captured,
    CaptureAcquire.captured,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq,Valid]
  constructor
  · rintro ⟨_,h,_,a,rfl,rfl⟩; exact ⟨a,h⟩
  · rintro ⟨a,h⟩; exact ⟨_,h,_,a,rfl,rfl⟩

-- spec: fn.capture.by-type fn.capture.fact fn.capture.about
def stage := Stage.ofDecision (check c) (Valid c) (checked c)

-- spec: fn.capture.by-type fn.capture.fact fn.capture.about
theorem agree (xs : List Binding) : check c xs = other c xs := by
  have same (o) := (checked c xs o).trans (reversed c xs o).symm
  cases h : check c xs with
  | ok o => exact ((same o).mp h).symm
  | error =>
    cases g : other c xs with
    | ok o => cases h.symm.trans ((same o).mpr g)
    | error => rfl

-- spec: fn.capture.entry fn.capture.by-type fn.capture.fact fn.capture.about
def pipeline (env : CaptureResolution.Environment) :=
  (CaptureResolution.pipeline env).thenDo (stage c)

-- spec: fn.capture.entry fn.capture.by-type fn.capture.fact fn.capture.about
theorem source (env : CaptureResolution.Environment) (xs : List CaptureSyntax.Raw)
    (o : List Fact × Saved) :
    (pipeline c env).check xs = .ok o ↔
      ∃ bs, (∃ es, Each CaptureSyntax.Parses xs es ∧ Each (CaptureResolution.Resolves env) es bs) ∧
        Valid c bs o := Stage.accepts ..

end Reference.Validity.CaptureCombined
