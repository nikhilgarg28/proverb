import Reference.Validity.ClosureBody
import Reference.Validity.CaptureResolution

/-! Join the runtime closure productions to resolution in the OUTER
environment. Neither the new parameters nor earlier entries change it.
A resolved closure keeps its syntax, including absent versus written []. -/
namespace Reference.Validity.ClosureNames
open ClosureStart ClosureBody CaptureResolution

-- spec: syntax.closure.needs syntax.capture.entry fn.capture.entry
inductive Output where
  | fallback
  | qualified
  | closure (head : Header) (body : Body) (captures : List Binding)

-- spec: syntax.closure.needs syntax.capture.entry fn.capture.entry
inductive ResolvesIn (s : Environment) : ClosureBody.Output → Output → Prop where
  | fallback : ResolvesIn s .fallback .fallback
  | qualified : ResolvesIn s .qualified .qualified
  | closure {head : Header} : Each (Resolves s) (head.captures.getD []) bs →
      ResolvesIn s (.closure head body) (.closure head body bs)

-- spec: syntax.closure.needs syntax.capture.entry fn.capture.entry
def resolveIn (s : Environment) : ClosureBody.Output → Except Unit Output
  | .fallback => .ok .fallback
  | .qualified => .ok .qualified
  | .closure h b => (resolveAll s (h.captures.getD [])).map (.closure h b)

-- spec: syntax.closure.needs syntax.capture.entry fn.capture.entry
theorem resolved_in (s : Environment) (x : ClosureBody.Output) (y : Output) :
    resolveIn s x = .ok y ↔ ResolvesIn s x y := by
  constructor
  · cases x with
    | fallback | qualified => intro h; cases h; constructor
    | closure =>
      rw [resolveIn]; cases e : resolveAll _ _ <;> intro h <;> cases h
      exact .closure ((bindings ..).mp e)
  · intro h; cases h with
    | closure p => rw [resolveIn,(bindings ..).mpr p]; rfl
    | _ => rfl

-- spec: syntax.closure.needs syntax.capture.entry fn.capture.entry
def stage (s : Environment) := Stage.ofDecision (resolveIn s) (ResolvesIn s) (resolved_in s)

-- spec: syntax.closure.needs syntax.capture.entry fn.capture.entry
def pipeline (s : Environment) (tail : Suffix) :=
  (ClosureBody.pipeline tail).thenDo (stage s)

-- spec: syntax.closure.needs syntax.capture.entry fn.capture.entry
theorem composed (s : Environment) (tail : Suffix) (x : Input) (h : Header)
    (b : Body) (bs : List Binding) :
    (pipeline s tail).check x = .ok (.closure h b bs) ↔
      ClosureStart.pipeline.check x = .ok (.closure h) ∧
      ReadsBody tail b ∧ Each (Resolves s) (h.captures.getD []) bs := by
  rw [Stage.accepts]
  change (∃ z, (ClosureBody.pipeline tail).valid x z ∧ ResolvesIn s z (.closure h b bs)) ↔ _
  constructor
  · rintro ⟨z,p,r⟩; cases r with
    | closure e =>
      obtain ⟨a,t⟩ := (literal ..).mp ((Stage.accepts ..).mpr p)
      exact ⟨a,t,e⟩
  · rintro ⟨a,t,e⟩
    exact ⟨_,(Stage.accepts ..).mp ((literal ..).mpr ⟨a,t⟩),.closure e⟩

-- spec: syntax.closure.needs syntax.capture.entry fn.capture.entry
theorem independent (s : Environment) (tail : Suffix) (xs : List CaptureSyntax.Raw)
    (ns : Option (List Nat)) (ps : List Parameter) (r : Option Nat)
    (b : Body) (bs : List Binding) :
    (∃ h, (pipeline s tail).check ⟨some xs,ns,some ps,r⟩ = .ok (.closure h b bs)) ↔
      (CaptureResolution.pipeline s).check xs = .ok bs ∧ ReadsBody tail b := by
  simp only [composed,written,interpreted]
  constructor
  · rintro ⟨h,⟨es,p,e⟩,t,g⟩; cases e; exact ⟨⟨es,p,g⟩,t⟩
  · rintro ⟨⟨es,p,g⟩,t⟩; exact ⟨_,⟨es,p,rfl⟩,t,g⟩

end Reference.Validity.ClosureNames
