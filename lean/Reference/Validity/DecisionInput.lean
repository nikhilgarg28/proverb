import Reference.Validity.DecisionScan
import Reference.Validity.DecisionPrimitive
import Reference.Validity.RangeRun

/-! Semantics at one argument tuple. A term supplies operands, the
interpretations of visible method signatures, and the active match
alternative. The proposition index does not mention plan execution.
Even when only one arm runs, admission checks the entire source. -/
namespace Reference.Validity.DecisionInput
open DecisionAtom DecisionForm DecisionScan DecisionPrimitive DecisionFact
open Reference.Validity.Equivalence (ExactLaws)

-- spec: logic.decide.decider logic.decide.forms
def Checked (r : Resolve) (ctx : Scope) (f : Form) :=
  Every (fun q => ∃ op, Uses r q op) ctx f

-- spec: logic.decide.decider logic.decide.forms
theorem checked (r : Resolve) (ctx : Scope) (f : Form) :
    Checked r ctx f ↔ ∃ out, compile r ctx f = .ok out := (all_parts ..).symm

-- spec: logic.decide.decider logic.decide.forms
theorem choices (r : Resolve) (qs : List Request) (ops : List Selection)
    (plan : Plan r qs ops) :
    qs.map (fun q => select (r q.site q.scope).context q.atom) = ops.map some := by
  induction plan with
  | empty => rfl
  | cons use _ ih => simp only [List.map_cons, (selected ..).mpr use.2, ih]

/-- A binder in the plan fixes which occurrences are eligible. Their
values are read again at each invocation, including each outer index. -/
-- spec: logic.decide.decider logic.decide.range
def shape (parts : List RangeBound.Part) :=
  parts.map (fun p => (RangeBound.limit p).isSome)

-- spec: logic.decide.decider logic.decide.range
theorem position (ps qs : List RangeBound.Part) (same : shape ps = shape qs) :
    (RangeBound.find ps).map (fun c => c.before.length) =
    (RangeBound.find qs).map (fun c => c.before.length) := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp_all [shape,RangeBound.find]
  | cons p ps ih =>
    cases qs with
    | nil => simp [shape] at same
    | cons q qs =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      rw [RangeBound.find,RangeBound.find]
      cases hp : RangeBound.limit p <;> cases hq : RangeBound.limit q <;>
        simp [hp,hq] at head ⊢
      have eq := congrArg (Option.map Nat.succ) (ih qs tail)
      simpa [Function.comp_def] using eq

-- spec: logic.decide.decider logic.decide.forms
inductive Term (r : Resolve) : Scope → Form → Prop → Type 1 where
  | boolean (b : Bool) : Term r ctx (.boolean i) (b = true)
  | numbers (kind : Number) (x y : Int) (op : Op) (tail : List (Op × Int)) :
      Term r ctx (.numeric i kind op (tail.map Prod.fst)) (Related x ((op,y) :: tail))
  | bits (x y : Bool) (op : Equality) :
      Term r ctx (.bits i op) (Meaning Eq x y op)
  | opaqueEq {A : Type} (x y : A) (rel : A → A → Prop) (op : Equality)
      (lookup : (r i ctx).context.entry t = true → DecidableMember.Entry A)
      (law : (r i ctx).context.exactLaw t = true → ExactLaws rel) :
      Term r ctx (.comparison i t op) (Meaning rel x y op)
  | call {X : Type} (m : DecisionCall.Meaning X) (s : DecisionHeader.Signature) (x : X)
      (facts : m.facts x = (r i ctx).context.facts) (law : DecisionCall.Correct m s) :
      Term r ctx (.call i (some s)) (m.claim s.owner x)
  | pattern (b : Bool) : Term r ctx (.matchesP i) (b = true)
  | guarded (b : Bool) (R : b = true → Prop)
      (guard : ∀ h, Term r (.pattern i :: ctx) g (R h)) :
      Term r ctx (.guarded i g) (b = true ∧ ∀ h, R h)
  | neg (p : Term r ctx f P) : Term r ctx (.neg f) (¬ P)
  | and (p : Term r ctx f P) (R : P → Prop)
      (q : ∀ h, Term r (.truth i true :: ctx) g (R h)) :
      Term r ctx (.binary .and i f g) (P ∧ ∀ h, R h)
  | implies (p : Term r ctx f P) (R : P → Prop)
      (q : ∀ h, Term r (.truth i true :: ctx) g (R h)) :
      Term r ctx (.binary .implies i f g) (∀ h, R h)
  | or (p : Term r ctx f P) (R : (¬ P) → Prop)
      (q : ∀ h, Term r (.truth i false :: ctx) g (R h)) :
      Term r ctx (.binary .or i f g) (P ∨ ∀ h, R h)
  | iff (p : Term r ctx f P) (q : Term r ctx g Q) :
      Term r ctx (.binary .iff i f g) (P ↔ Q)
  | branch (b : Bool) (R : Bool → Prop)
      (yes : b = true → Term r (.truth i true :: ctx) f (R true))
      (no : b = false → Term r (.truth i false :: ctx) g (R false)) :
      Term r ctx (.branch i f g) (R b)
  | left (p : Term r ctx f P) : Term r ctx (.alternatives f g) P
  | right (p : Term r ctx g P) : Term r ctx (.alternatives f g) P
  | arm (p : Term r (.pattern i :: ctx) f P) : Term r ctx (.arm i f) P
  | block (p : Term r (.localFacts i :: ctx) f P) : Term r ctx (.block i f) P
  | unfolded (p : Term r ctx f P) : Term r ctx (.unfolded f) P
  | universal (c current : RangeBound.Conjunction)
      (same : shape (RangeBound.flatten c) = shape (RangeBound.flatten current))
      (q : Nat → Prop)
      (body : ∀ cut, RangeBound.First (RangeBound.flatten current) cut →
        ∀ j : Fin cut.size, Term r (.inRange i :: ctx) f (RangePlan.Residual cut q j.val)) :
      Term r ctx (.universal i (.nat c) f) (RangePlan.Universal current q)
  | transport (p : Term r ctx f P) (eq : P ↔ Q) : Term r ctx f Q
  | unavailable (no : ¬ Checked r ctx f) : Term r ctx f P

end Reference.Validity.DecisionInput
