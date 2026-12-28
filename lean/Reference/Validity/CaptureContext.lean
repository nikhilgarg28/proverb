import Reference.Validity.CaptureAccess
import Reference.Validity.CaptureFacts
import Reference.Validity.ClosureMethod

/-! Instantiate visibility with the actual method and capture judgments.
Identities here are for membership only. Operand multiplicity, name
aliases and modes are still checked by the ordinary contract judgment. -/
namespace Reference.Validity.CaptureContext
open CaptureScope CaptureAccess
open ClosureOwn (Context)
open ClosureMethod (Entry)
open UnitOperand (Need)
open CaptureFacts (Fact)

-- spec: fn.capture.all fn.closure.needs.method
def method (key : Need → Nat) (c : Context) (es : List Entry) (l : Layer) : Layer :=
  { l with
    parameters := c.parameters.map Local.runtime ++ l.parameters
    method := c.facts.map Local.fact ++ c.permissions.map (Local.permission ∘ key)
    needs := (ClosureMethod.others c es).map key }

-- spec: fn.capture.all fn.closure.needs.method
theorem inherited (key : Need → Nat) (s : World) (l : Layer) (es : List Entry)
    (h : ClosureOwn.Inherits ps rs c) :
    (∀ i ∈ ps, Visible (body s (method key c es l)) (.direct (.runtime i))) ∧
    (∀ i, ClosureOwn.Entry.fact i ∈ rs → Visible (body s (method key c es l)) (.hole [i])) ∧
    (∀ q, ClosureOwn.Entry.permission q ∈ rs →
      Visible (body s (method key c es l)) (.permission [key q])) := by
  obtain ⟨p,f,r⟩ := ClosureOwn.exact_members h
  refine ⟨?_,?_,?_⟩
  · intro i m
    apply (only ..).mpr; apply Origin.parameter
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,p.symm ▸ m,rfl⟩)
  · intro i m a g; cases List.mem_singleton.mp g
    apply (only ..).mpr; apply Origin.method
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,(f i).mpr m,rfl⟩)
  · intro q m a g; cases List.mem_singleton.mp g
    apply (only ..).mpr; apply Origin.method
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,(r q).mpr m,rfl⟩)

-- spec: fn.capture.all fn.closure.needs fn.closure.needs.method
theorem requirements (key : Need → Nat) (s : World) (l : Layer) (es : List Entry)
    (c : Context) (e : Entry) (m : e ∈ es) :
    Visible (body s (method key c es l)) (.permission [key e.need]) := by
  intro i g; cases List.mem_singleton.mp g
  apply (only ..).mpr
  cases eq : ClosureMethod.classify c e with
  | mk o x =>
    cases (ClosureMethod.classified ..).mp eq with
    | inherited h =>
      apply Origin.method
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)
    | additional h =>
      apply Origin.contract
      exact List.mem_map.mpr ⟨_,(ClosureMethod.residual ..).mpr ⟨⟨e,m,rfl⟩,h⟩,rfl⟩

-- spec: fn.capture.all fn.capture.fact
def grants (key : Fact → Nat) (deps : Fact → List Local) (gs : List Fact) :=
  gs.map (fun g => Import.proof (deps g) (key g))

-- spec: fn.capture.all fn.capture.fact
def withFacts (key : Fact → Nat) (deps : Fact → List Local) (gs : List Fact) (l : Layer) :=
  { l with captures := some (source l ++ grants key deps gs) }

-- spec: fn.capture.all fn.capture.fact
theorem at_creation (key : Fact → Nat) (deps : Fact → List Local) (gs : List Fact)
    (l : Layer) (s : World) :
    Allowed s (withFacts key deps gs l) ↔
      Allowed s l ∧ ∀ g ∈ gs, ∀ a ∈ deps g, a ∈ s.locals := by
  change (∀ c ∈ source l ++ grants key deps gs, ∀ a ∈ reads c, a ∈ s.locals) ↔ _
  rw [List.forall_mem_append]
  constructor
  · rintro ⟨h,p⟩
    exact ⟨h,fun g m => p _ (List.mem_map.mpr ⟨g,m,rfl⟩)⟩
  · rintro ⟨h,p⟩
    refine ⟨h,?_⟩
    intro c m; obtain ⟨g,a,rfl⟩ := List.mem_map.mp m; exact p g a

-- spec: fn.capture.all fn.capture.fact
theorem at_use (key : Fact → Nat) (deps : Fact → List Local) (gs : List Fact)
    (l : Layer) (s : World) (a : Local) :
    a ∈ (body s (withFacts key deps gs l)).locals ↔
      a ∈ (body s l).locals ∨ ∃ g ∈ gs, .fact (key g) = a := by
  rw [only,only]
  constructor
  · intro h; cases h with
    | parameter m => exact .inl (.parameter m)
    | method m => exact .inl (.method m)
    | contract m => exact .inl (.contract m)
    | introduced m => exact .inl (.introduced m)
    | entry m =>
      rcases List.mem_append.mp m with r | r
      · exact .inl (.entry r)
      · obtain ⟨g,a,rfl⟩ := List.mem_map.mp r; exact .inr ⟨g,a,rfl⟩
  · rintro (h|⟨g,m,rfl⟩)
    · cases h with
      | entry m => exact .entry (List.mem_append_left _ m)
      | parameter m => exact .parameter m
      | method m => exact .method m
      | contract m => exact .contract m
      | introduced m => exact .introduced m
    · apply Origin.entry (a := .proof (deps g) (key g))
      change _ ∈ source l ++ grants key deps gs
      exact List.mem_append_right _ (List.mem_map.mpr ⟨g,m,rfl⟩)

-- spec: fn.capture.all fn.capture.fact fn.capture.about
theorem known (key : Fact → Nat) (deps : Fact → List Local)
    (l : Layer) (s : World) (ok : CaptureFacts.Valid d location xs gs)
    (hist : Steps (CaptureHistory.Step xs) (CaptureHistory.initial xs location.now) t)
    (m : g ∈ gs) :
    Visible (body s (withFacts key deps gs l)) (.hole [key g]) ∧
    CaptureEvidence.Supports location (VersionRead.subst t g.field.inside) g.witness := by
  refine ⟨?_,(CaptureFacts.at_call ok m hist).2⟩
  intro i e; cases List.mem_singleton.mp e
  exact (at_use ..).mpr (.inr ⟨g,m,rfl⟩)

end Reference.Validity.CaptureContext
