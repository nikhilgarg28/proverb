import Reference.Validity.Stage

/-! A decider supplies its own proof. The noncomputing form is
interpreted relative to the single contract from assumed.classical.
Fact extraction reads a known boolean equation. It never evaluates
that contract to find a truth value. -/
namespace Reference.Validity.DecisionFact

-- spec: logic.classical
structure Interpretation where
  answer : Prop → Bool
  correct : ∀ p, answer p = true ↔ p

-- spec: logic.decide.facts logic.decide.decider
structure Decision (p : Prop) where
  result : Bool
  correct : result = true ↔ p

-- spec: logic.decide.facts logic.if logic.classical
inductive Guard where
  | plain (b : Bool)
  | decision (p : Prop) (d : Decision p)
  | classical (p : Prop)

-- spec: logic.decide.facts logic.if logic.classical
def value (model : Interpretation) : Guard → Bool
  | .plain b => b
  | .decision _ d => d.result
  | .classical p => model.answer p

-- spec: logic.decide.facts logic.if logic.classical
def statement : Guard → Option Prop
  | .plain _ => none
  | .decision p _ | .classical p => some p

-- spec: logic.decide.facts logic.if
structure Fact where
  proposition : Prop
  direction : Bool

-- spec: logic.decide.facts logic.if
def Fact.holds (f : Fact) : Prop :=
  match f.direction with
  | true => f.proposition
  | false => ¬ f.proposition

-- spec: logic.decide.facts logic.classical
theorem both {p : Prop} {d : Bool} (h : d = true ↔ p) (b : Bool) :
    d = b ↔ (Fact.mk p b).holds := by
  cases b
  · change d = false ↔ ¬ p
    rw [← h]
    cases d <;> simp
  · exact h

-- spec: logic.decide.facts logic.classical
theorem reading (m : Interpretation) (g : Guard) (p : Prop) (tag : statement g = some p)
    (b : Bool) : value m g = b ↔ (Fact.mk p b).holds := by
  cases g with
  | plain => contradiction
  | decision _ d => obtain rfl := Option.some.inj tag; exact both d.correct b
  | classical _ => obtain rfl := Option.some.inj tag; exact both (m.correct _) b

-- spec: logic.decide.facts
def learn (g : Guard) (known : Option Bool) : Option Fact := do
  let b ← known
  let p ← statement g
  return ⟨p,b⟩

-- spec: logic.decide.facts
theorem learned (g : Guard) (known : Option Bool) (f : Fact) :
    learn g known = some f ↔ known = some f.direction ∧ statement g = some f.proposition := by
  cases f
  cases known <;> cases g <;> simp [learn,statement,eq_comm,and_comm]

-- spec: logic.decide.facts
theorem silent (g : Guard) (known : Option Bool) :
    learn g known = none ↔ known = none ∨ statement g = none := by
  cases known <;> cases g <;> simp [learn,statement]

-- spec: logic.decide.facts
def stage (g : Guard) : Stage (Option Bool) (Option Fact) Empty where
  check seen := .ok (learn g seen)
  valid seen
    | none => seen = none ∨ statement g = none
    | some f => seen = some f.direction ∧ statement g = some f.proposition
  rejects _ _ := False
  accepts seen out := by
    rw [Except.ok.injEq]
    cases out with
    | none => exact silent g seen
    | some f => exact learned g seen f
  errors _ e := nomatch e

-- spec: logic.decide.facts logic.if
theorem sound (m : Interpretation) (g : Guard) (seen : Option Bool)
    (justified : ∀ b, seen = some b → value m g = b) (f : Fact) (h : learn g seen = some f) :
    f.holds := by
  obtain ⟨known,tag⟩ := (learned ..).mp h
  exact (reading m g _ tag _).mp (justified _ known)

-- spec: logic.decide.facts
theorem alias (m : Interpretation) (g : Guard) (z b : Bool)
    (link : z = value m g ∨ value m g = z) (obs : z = b ∨ b = z)
    (f : Fact) (h : learn g (some b) = some f) : f.holds := by
  apply sound m g (some b) _ f h
  intro k known
  obtain rfl := Option.some.inj known
  exact (link.elim Eq.symm id).trans (obs.elim id Eq.symm)

-- spec: logic.decide.facts logic.classical
theorem unsplit (g : Guard) (p : Prop) (h : statement g = some p) (b : Bool) :
    learn g (some b) = some ⟨p,b⟩ ∧ learn g none = none :=
  ⟨(learned ..).mpr ⟨rfl,h⟩,(silent ..).mpr (.inl rfl)⟩

-- spec: logic.decide.facts
theorem explicit {p : Prop} (d : Decision p) (b : Bool) :
    learn (.plain d.result) (some b) = none ∧
    learn (.decision p d) (some b) = some ⟨p,b⟩ ∧
    (d.result = b → (Fact.mk p b).holds) :=
  ⟨rfl,rfl,(both d.correct b).mp⟩

-- spec: logic.decide.facts
theorem unknown :
    ¬ (∀ (p : Prop) (d : Decision p) (z : Bool), z = d.result → p) :=
  fun h => h False ⟨false,by simp⟩ false rfl

-- spec: logic.decide.facts logic.classical
theorem agreement (m : Interpretation) (p : Prop) (d : Decision p) (seen : Option Bool) :
    value m (.decision p d) = value m (.classical p) ∧
    learn (.decision p d) seen = learn (.classical p) seen := by
  exact ⟨(both d.correct (m.answer p)).mpr ((both (m.correct p) _).mp rfl), rfl⟩

end Reference.Validity.DecisionFact
