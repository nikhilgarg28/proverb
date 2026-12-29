import Reference.Validity.ViewText

/-! Pull back the byte slice operations along the byte model. The
order and the event type and framing of the byte trace are inputs
from the library. Equal traces do not imply equal contents. -/
namespace Reference.Validity.TextCompare
open ViewText

-- spec: text.compare
structure BytesOps (Event : Type) where
  order : List UInt8 → List UInt8 → Ordering
  equal : ∀ a b, order a b = .eq ↔ a = b
  trace : List UInt8 → List Event

-- spec: text.compare
structure Answer (Event : Type) where
  equal : Bool
  ordering : Ordering
  events : List Event

variable {w : Nat} {Event : Type} (ops : BytesOps Event)

-- spec: text.compare text.str
def compare (s t : Text w) : Answer Event :=
  ⟨decide (model s = model t),ops.order (model s) (model t),ops.trace (model s)⟩

-- spec: text.compare text.str
def Agrees (s t : Text w) (a : Answer Event) :=
  (a.equal = true ↔ s.bytes.content.items = t.bytes.content.items) ∧
  a.ordering = ops.order s.bytes.content.items t.bytes.content.items ∧
  a.events = ops.trace s.bytes.content.items

-- spec: text.compare text.str
theorem agreement (s t : Text w) (a : Answer Event) :
    compare ops s t = a ↔ Agrees ops s t a := by
  constructor
  · rintro rfl
    exact ⟨decide_eq_true_eq .. |>.to_iff,rfl,rfl⟩
  · rcases a with ⟨b,o,e⟩
    simp only [Agrees]
    rintro ⟨h,rfl,rfl⟩
    have eq : decide (model s = model t) = b := by
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      exact h.symm
    rw [compare,eq]; rfl

-- spec: text.compare
def stage (s : Text w) : Stage (Text w) (Answer Event) Unit :=
  Stage.ofDecision (E := Unit) (fun t => .ok (compare ops s t)) (Agrees ops s)
    (fun t a => by rw [Except.ok.injEq]; exact agreement ..)

-- spec: text.compare
theorem coherent (s t : Text w) :
    ((compare ops s t).equal = true ↔ (compare ops s t).ordering = .eq) ∧
    ((compare ops s t).equal = true → (compare ops s t).events = (compare ops t s).events) := by
  simp only [compare,decide_eq_true_eq,ops.equal,iff_self, true_and]
  exact fun h => congrArg ops.trace h

-- spec: text.compare text.str
theorem relocated {s s' t t' : Text w} (a : model s = model s') (b : model t = model t') :
    compare ops s t = compare ops s' t' := by simp only [compare,a,b]

-- spec: text.compare
theorem distinct {s t : Text w} (a : model s = [0xc3,0xa9])
    (b : model t = [0x65,0xcc,0x81]) :
    (compare ops s t).equal = false ∧ (compare ops s t).ordering ≠ .eq ∧
    (compare ops s t).events = ops.trace [0xc3,0xa9] ∧
    (compare ops t s).events = ops.trace [0x65,0xcc,0x81] := by
  simp only [compare,a,b,ne_eq,ops.equal]
  exact ⟨rfl,by decide,trivial,trivial⟩

end Reference.Validity.TextCompare
