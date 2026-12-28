import Reference.Validity.CaptureTypes
import Reference.Validity.CaptureEvidence

/-! The logical environment contributed by the capture list. Resolve
dependencies of all entries, then discharge each proof at the original
definition site. A captured fact contributes its transported proposition
and one piece of evidence. It needs no new search at an invocation. -/
namespace Reference.Validity.CaptureFacts
open CaptureTypes CaptureHistory CaptureEvidence VersionRead
open CaptureResolution (Binding)

-- spec: fn.capture.fact
structure Fact where
  field : Field
  witness : Witness

variable (d : Schema) (s : Site)

-- spec: fn.capture.fact
inductive Issues : List Field → List Fact → Prop where
  | nil : Issues [] []
  | data : (d f.binding).kind = .data → Issues fs gs → Issues (f :: fs) gs
  | proof : (d f.binding).kind = .proof →
      Proves s (read s.now (d f.binding).term) f.binding w → Issues fs gs →
      Issues (f :: fs) (⟨f,w⟩ :: gs)

-- spec: fn.capture.fact
def issue : List Field → Except Unit (List Fact)
  | [] => .ok []
  | f :: fs => match (d f.binding).kind with
    | .data => issue fs
    | .proof => do
      let w ← prove s (read s.now (d f.binding).term) f.binding
      let gs ← issue fs
      return ⟨f,w⟩ :: gs

-- spec: fn.capture.fact
theorem issued (fs : List Field) (gs : List Fact) :
    issue d s fs = .ok gs ↔ Issues d s fs gs := by
  induction fs generalizing gs with
  | nil =>
    rw [issue,Except.ok.injEq]
    exact ⟨by rintro rfl; constructor,by intro h; cases h; rfl⟩
  | cons f fs ih =>
    constructor
    · rw [issue]
      cases e : (d f.binding).kind with
      | data => exact fun h => .data e ((ih gs).mp h)
      | proof =>
        simp only [bind_ok,proved,ih,pure,Except.pure,Except.ok.injEq]
        rintro ⟨w,p,tail,a,rfl⟩; exact .proof e p a
    · intro h; cases h with
      | data e a => rw [issue,e]; exact (ih _).mpr a
      | proof e p a =>
        rw [issue,e]
        simp only [bind_ok,proved,ih,pure,Except.pure,Except.ok.injEq]
        exact ⟨_,p,_,a,rfl⟩

-- spec: fn.capture.fact
def stage := Stage.ofDecision (issue d s) (Issues d s) (issued d s)

-- spec: fn.capture.fact fn.capture.about
def pipeline := (CaptureTypes.stage d).thenDo (stage d s)

-- spec: fn.capture.fact fn.capture.about
def Valid (xs : List Binding) (gs : List Fact) :=
  ∃ fs, Layout d [] xs fs ∧ Issues d s fs gs

-- spec: fn.capture.fact fn.capture.about
theorem captured (xs : List Binding) (gs : List Fact) :
    (pipeline d s).check xs = .ok gs ↔ Valid d s xs gs := Stage.accepts ..

-- spec: fn.capture.fact fn.capture.entry fn.capture.about
def fromSource (env : CaptureResolution.Environment) :=
  (CaptureResolution.pipeline env).thenDo (pipeline d s)

-- spec: fn.capture.fact fn.capture.entry fn.capture.about
theorem from_source (env : CaptureResolution.Environment)
    (xs : List CaptureSyntax.Raw) (gs : List Fact) :
    (fromSource d s env).check xs = .ok gs ↔
      ∃ es bs, Each CaptureSyntax.Parses xs es ∧ Each (CaptureResolution.Resolves env) es bs ∧
        Valid d s bs gs := by
  rw [Stage.accepts]
  change (∃ bs, (CaptureResolution.pipeline env).valid xs bs ∧ Valid d s bs gs) ↔ _
  simp only [← Stage.accepts,CaptureResolution.interpreted]
  constructor
  · rintro ⟨bs,⟨es,a,b⟩,h⟩; exact ⟨es,bs,a,b,h⟩
  · rintro ⟨es,bs,a,b,h⟩; exact ⟨bs,⟨es,a,b⟩,h⟩

variable {d : Schema} {s : Site}

-- spec: fn.capture.fact
theorem origin (h : Issues d s fs gs) (m : g ∈ gs) :
    g.field ∈ fs ∧ (d g.field.binding).kind = .proof ∧
      Proves s (read s.now (d g.field.binding).term) g.field.binding g.witness := by
  induction h with
  | nil => cases m
  | data _ _ ih =>
    obtain ⟨p,a⟩ := ih m; exact ⟨List.mem_cons_of_mem _ p,a⟩
  | proof e p _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨List.mem_cons_self,e,p⟩
    · obtain ⟨r,a⟩ := ih m; exact ⟨List.mem_cons_of_mem _ r,a⟩

-- spec: fn.capture.fact
theorem included (h : Issues d s fs gs) (m : f ∈ fs) (p : (d f.binding).kind = .proof) :
    ∃ w, Fact.mk f w ∈ gs := by
  induction h with
  | nil => cases m
  | data e _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · cases e.symm.trans p
    · exact ih m
  | proof _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self⟩
    · obtain ⟨w,r⟩ := ih m; exact ⟨w,List.mem_cons_of_mem _ r⟩

-- spec: fn.capture.fact fn.capture.about
theorem at_call (ok : Valid d s xs gs) (m : g ∈ gs)
    (history : Steps (Step xs) (initial xs s.now) t) :
    subst t g.field.inside = read s.now (d g.field.binding).term ∧
    Supports s (subst t g.field.inside) g.witness := by
  obtain ⟨fs,a,b⟩ := ok
  obtain ⟨f,_,p⟩ := origin b m
  have held := preserved history (initialized xs s.now)
  have eq := same_read a (by rw [List.nil_append]; exact held) g.field f
  rw [eq]; exact ⟨rfl,supports p⟩

-- spec: fn.capture.fact
def Sound (s : Site) (holds : Statement → Prop) :=
  (∀ q t, s.hole.valid q t → holds q) ∧ (∀ h q, s.known h = some q → holds q)

-- spec: fn.capture.fact
theorem sound (trusted : Sound s holds) (ok : Valid d s xs gs)
    (history : Steps (Step xs) (initial xs s.now) t) :
    ∀ g ∈ gs, holds (subst t g.field.inside) := by
  intro g m
  have valid := (at_call ok m history).2
  cases h : g.witness with
  | named n => rw [h] at valid; exact trusted.2 n _ valid
  | synthesized a => rw [h] at valid; exact trusted.1 _ a valid

end Reference.Validity.CaptureFacts
