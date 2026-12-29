import Reference.Validity.ClosureBrace
import Reference.Validity.ClosureStart

/-! Results of the expression, needs-list and block subgrammars are
indexed by one suffix after the header. A failed selected production
cannot switch to another, even if the other subgrammar would succeed.
Opaque syntax IDs refer to the intact subtrees in the enclosing parser. -/
namespace Reference.Validity.ClosureBody
open ClosureBrace ClosureStart

-- spec: syntax.closure.needs
structure Suffix where
  frames : List Frame
  tokens : List Token
  expression : Option Nat
  requirements : Option (List Nat)
  block : Option Nat

-- spec: syntax.closure.needs
inductive Body where
  | expression (term : Nat)
  | block (entries : List Nat) (term : Nat)

-- spec: syntax.closure.needs
def Owns (s : Suffix) := Starts s.tokens ∧ ¬Reserved s.frames

-- spec: syntax.closure.needs
inductive ReadsBody (s : Suffix) : Body → Prop where
  | ordinary : ¬Owns s → s.expression = some e → ReadsBody s (.expression e)
  | contract : Owns s → s.requirements = some ns → s.block = some b →
      ReadsBody s (.block ns b)

-- spec: syntax.closure.needs
def parse (s : Suffix) : Except Unit Body :=
  if contract s.frames s.tokens then
    match s.requirements,s.block with
    | some ns,some b => .ok (.block ns b)
    | _,_ => .error ()
  else match s.expression with
    | some e => .ok (.expression e)
    | none => .error ()

-- spec: syntax.closure.needs
theorem parsed (s : Suffix) (b : Body) : parse s = .ok b ↔ ReadsBody s b := by
  constructor
  · unfold parse; split
    · next p =>
      cases e : s.requirements <;> cases f : s.block <;> intro h <;> cases h
      exact .contract ((ownership ..).mp p) e f
    · next p =>
      cases e : s.expression <;> intro h <;> cases h
      exact .ordinary (fun q => p ((ownership ..).mpr q)) e
  · intro h; cases h with
    | ordinary p e => rw [parse,ite_eq_right (fun q => p ((ownership ..).mp q)),e]
    | contract p e f => rw [parse,ite_eq_left ((ownership ..).mpr p),e,f]

-- spec: syntax.closure.needs
theorem committed (owns : Owns s) (bad : s.requirements = none ∨ s.block = none) :
    parse s = .error () := by
  rw [parse,ite_eq_left ((ownership ..).mpr owns)]
  cases bad with
  | inl h => rw [h]
  | inr h => rw [h]; cases s.requirements <;> rfl

-- spec: syntax.closure.needs
inductive Output where
  | fallback
  | qualified
  | closure (header : Header) (body : Body)

-- spec: syntax.closure.needs
inductive Finishes (s : Suffix) : ClosureStart.Output → Output → Prop where
  | fallback : Finishes s .fallback .fallback
  | qualified : Finishes s .qualified .qualified
  | closure : ReadsBody s b → Finishes s (.closure h) (.closure h b)

-- spec: syntax.closure.needs
def finish (s : Suffix) : ClosureStart.Output → Except Unit Output
  | .fallback => .ok .fallback
  | .qualified => .ok .qualified
  | .closure h => (parse s).map (.closure h)

-- spec: syntax.closure.needs
theorem finished (s : Suffix) (x : ClosureStart.Output) (y : Output) :
    finish s x = .ok y ↔ Finishes s x y := by
  constructor
  · cases x with
    | fallback | qualified => intro h; cases h; constructor
    | closure =>
      rw [finish]; cases e : parse s <;> intro h <;> cases h
      exact .closure ((parsed ..).mp e)
  · intro h; cases h with
    | closure p => rw [finish,(parsed ..).mpr p]; rfl
    | _ => rfl

-- spec: syntax.closure.needs
def stage (s : Suffix) := Stage.ofDecision (finish s) (Finishes s) (finished s)

-- spec: syntax.closure.needs syntax.capture.entry
def pipeline (s : Suffix) := ClosureStart.pipeline.thenDo (stage s)

-- spec: syntax.closure.needs syntax.capture.entry
theorem literal (s : Suffix) (x : Input) (h : Header) (b : Body) :
    (pipeline s).check x = .ok (.closure h b) ↔
      ClosureStart.pipeline.check x = .ok (.closure h) ∧ ReadsBody s b := by
  rw [Stage.accepts,Stage.accepts]
  change (∃ z, ClosureStart.pipeline.valid x z ∧ Finishes s z (.closure h b)) ↔ _
  constructor
  · rintro ⟨z,p,f⟩; cases f; exact ⟨p,by assumption⟩
  · rintro ⟨p,f⟩; exact ⟨_,p,.closure f⟩

-- spec: syntax.closure.needs syntax.capture.entry fn.closure.generics
theorem generic (s : Suffix) (xs : List CaptureSyntax.Raw) (ns : List Nat)
    (ps : List Parameter) (r : Option Nat) (h : Header) (b : Body) :
    (pipeline s).check ⟨some xs,some ns,some ps,r⟩ = .ok (.closure h b) ↔
      (∃ es, Each CaptureSyntax.Parses xs es ∧ h = ⟨some es,some ns,ps,r⟩) ∧
      ReadsBody s b := by
  rw [literal,written]
  simp only [ClosureStart.Output.closure.injEq]

-- spec: syntax.closure.needs
theorem ordinary (s : Suffix) (ps : List Parameter) (r : Option Nat) (b : Body) :
    (pipeline s).check ⟨none,none,some ps,r⟩ =
      .ok (.closure ⟨none,none,ps,r⟩ b) ↔ ReadsBody s b := by
  rw [literal]; exact ⟨And.right,fun h => ⟨rfl,h⟩⟩

end Reference.Validity.ClosureBody
