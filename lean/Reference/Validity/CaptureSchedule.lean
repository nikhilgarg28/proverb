import Reference.Validity.CaptureFacts

/-! Two orders for the logical checks, after resolving the ordered
bindings. The normal order rebases all dependencies before issuing facts.
The reverse order checks the tail first, then seeks evidence before
rebasing the head. It never reorders capture evaluation or its effects.
Only successful outputs have to coincide, including the evidence. -/
namespace Reference.Validity.CaptureSchedule
open CaptureTypes CaptureEvidence CaptureFacts CaptureAnchor VersionRead
open CaptureResolution (Binding)

variable (d : Schema) (s : Site)

-- spec: fn.capture.about fn.capture.fact
def reverseCheck (pre : List Binding) : List Binding → Except Unit (List Fact)
  | [] => .ok []
  | b :: xs => do
    let tail ← reverseCheck (pre ++ [b]) xs
    match (d b).kind with
    | .data =>
      let _ ← rewriteType pre (d b).term
      return tail
    | .proof =>
      let w ← prove s (read s.now (d b).term) b
      let t ← rewriteType pre (d b).term
      return ⟨⟨b,t⟩,w⟩ :: tail

-- spec: fn.capture.about fn.capture.fact
theorem reversed (pre xs : List Binding) (gs : List Fact) :
    reverseCheck d s pre xs = .ok gs ↔
      ∃ fs, Layout d pre xs fs ∧ Issues d s fs gs := by
  induction xs generalizing pre gs with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨_,.nil,.nil⟩
    · rintro ⟨_,h,g⟩; cases h; cases g; rfl
  | cons b xs ih =>
    rw [reverseCheck,bind_ok]
    constructor
    · rintro ⟨tail,h,g⟩
      obtain ⟨fs,a,p⟩ := (ih _ _).mp h
      cases e : (d b).kind with
      | data =>
        rw [e] at g
        simp only [bind_ok,rebased,pure,Except.pure,Except.ok.injEq] at g
        obtain ⟨t,r,rfl⟩ := g
        exact ⟨_,.cons r a,.data e p⟩
      | proof =>
        rw [e] at g
        simp only [bind_ok,proved,rebased,pure,Except.pure,Except.ok.injEq] at g
        obtain ⟨w,u,t,r,rfl⟩ := g
        exact ⟨_,.cons r a,.proof e u p⟩
    · rintro ⟨fs,a,p⟩
      cases a with
      | cons r rest =>
        cases p with
        | data e g =>
          refine ⟨_,(ih _ _).mpr ⟨_,rest,g⟩,?_⟩
          simp only at e
          rw [e]; simp only [bind_ok,rebased,pure,Except.pure]
          exact ⟨_,r,trivial⟩
        | proof e u g =>
          refine ⟨_,(ih _ _).mpr ⟨_,rest,g⟩,?_⟩
          simp only at e
          rw [e]; simp only [bind_ok,proved,rebased,pure,Except.pure,Except.ok.injEq]
          exact ⟨_,u,_,r,rfl⟩

-- spec: fn.capture.about fn.capture.fact
def stage := Stage.ofDecision (reverseCheck d s []) (Valid d s) (reversed d s [])

-- spec: fn.capture.about fn.capture.fact
theorem equivalent (xs : List Binding) (gs : List Fact) :
    (stage d s).check xs = .ok gs ↔ (pipeline d s).check xs = .ok gs := by
  rw [Stage.accepts,captured]; rfl

-- spec: fn.capture.about fn.capture.fact
theorem identical (a : (stage d s).check xs = .ok gs)
    (b : (pipeline d s).check xs = .ok hs) : gs = hs :=
  Except.ok.inj (((equivalent ..).mp a).symm.trans b)

-- spec: fn.capture.about fn.capture.fact
theorem rejects (xs : List Binding) :
    (stage d s).check xs = .error () ↔ ∃ e, (pipeline d s).check xs = .error e := by
  rw [Stage.errors]
  change (¬ ∃ gs, Valid d s xs gs) ↔ _
  simp only [← captured]
  cases (pipeline d s).check xs <;> simp

end Reference.Validity.CaptureSchedule
