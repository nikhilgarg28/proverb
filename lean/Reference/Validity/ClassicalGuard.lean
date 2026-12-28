import Reference.Validity.LogicalIf

/-! The only semantic hypothesis is the equation in assumed.classical.
A separate consistency witness uses Lean's classical logic. Neither the
condition checker nor the evaluator has access to that witness. -/
namespace Reference.Validity.ClassicalGuard
open DecisionFact LogicalIf

open Classical in
-- spec: logic.classical
theorem satisfiable : Nonempty Interpretation :=
  ⟨⟨fun p => decide p,fun _ => decide_eq_true_iff⟩⟩

-- spec: logic.classical
theorem determined (m n : Interpretation) (p : Prop) : m.answer p = n.answer p := by
  cases h : m.answer p with
  | true => exact ((n.correct p).mpr ((m.correct p).mp h)).symm
  | false => exact ((both (n.correct p) false).mpr ((both (m.correct p) false).mp h)).symm

-- spec: logic.classical
inductive Mode where
  | logic | runtime

-- spec: logic.classical
def form (p : Prop) : Mode → Except Unit Guard
  | .logic => .ok (.classical p)
  | .runtime => .error ()

-- spec: logic.classical logic.if
theorem formed (p : Prop) (mode : Mode) (g : Guard) :
    form p mode = .ok g ↔ mode = .logic ∧ g = .classical p := by
  cases mode <;> simp [form,eq_comm]

-- spec: logic.classical
def stage (p : Prop) : Stage Mode Guard Unit :=
  Stage.ofDecision (form p) (fun mode g => mode = .logic ∧ g = .classical p) (formed p)

-- spec: logic.classical logic.if
theorem classical_if (m : Interpretation) (p : Prop) :
    ((context (.classical p) true).holds m ↔ p) ∧
    ((context (.classical p) false).holds m ↔ ¬ p) :=
  proofs m _ p rfl

-- spec: logic.classical logic.if
theorem cases_of (m : Interpretation) (p : Prop) : p ∨ ¬ p :=
  eliminate m (.classical p)
    (fun h => .inl ((classical_if m p).1.mp h))
    (fun h => .inr ((classical_if m p).2.mp h))

/-- Only demanded queries occur on a run. Ordinary boolean inputs and
computing decisions here are supplied with their evaluated values. -/
-- spec: logic.classical
inductive Program (R : Type) where
  | done (out : R)
  | ask (g : Guard) (next : Bool → Program R)

variable {R : Type}

-- spec: logic.classical
def run : Program R → Except Unit R
  | .done r => .ok r
  | .ask (.plain b) k => run (k b)
  | .ask (.decision _ d) k => run (k d.result)
  | .ask (.classical _) _ => .error ()

-- spec: logic.classical
inductive Returns : Program R → R → Prop where
  | done : Returns (.done r) r
  | plain : Returns (k b) r → Returns (.ask (.plain b) k) r
  | decision : Returns (k d.result) r → Returns (.ask (.decision p d) k) r

-- spec: logic.classical
inductive Demands : Program R → Prop where
  | stop : Demands (.ask (.classical p) k)
  | plain : Demands (k b) → Demands (.ask (.plain b) k)
  | decision : Demands (k d.result) → Demands (.ask (.decision p d) k)

-- spec: logic.classical
theorem returns (t : Program R) (out : R) : run t = .ok out ↔ Returns t out := by
  constructor
  · induction t with
    | done r => intro h; obtain rfl := Except.ok.inj h; exact .done
    | ask g k ih =>
      cases g with
      | classical => simp [run]
      | plain b => exact fun h => .plain (ih b h)
      | decision _ d => exact fun h => .decision (ih d.result h)
  · intro h
    induction h with
    | done => rfl
    | plain _ ih | decision _ ih => exact ih

-- spec: logic.classical
theorem stuck (t : Program R) : run t = .error () ↔ Demands t := by
  constructor
  · induction t with
    | done => simp [run]
    | ask g k ih =>
      cases g with
      | classical => exact fun _ => .stop
      | plain b => exact fun h => .plain (ih b h)
      | decision _ d => exact fun h => .decision (ih d.result h)
  · intro h
    induction h with
    | stop => rfl
    | plain _ ih | decision _ ih => exact ih

-- spec: logic.classical
def computation (R : Type) : Stage (Program R) R Unit :=
  ⟨Returns,fun t _ => Demands t,run,returns,fun t _ => stuck t⟩

-- spec: logic.classical
def meaning (m : Interpretation) : Program R → R
  | .done r => r
  | .ask g k => meaning m (k (value m g))

-- spec: logic.classical
theorem agreement (m : Interpretation) {t : Program R} {r : R} (h : Returns t r) :
    meaning m t = r := by
  induction h with
  | done => rfl
  | plain _ ih | decision _ ih => exact ih

-- spec: logic.classical
theorem no_body (p : Prop) (k : Bool → Program R) :
    run (.ask (.classical p) k) = .error () := rfl

-- spec: logic.classical
theorem one : run (.ask (.classical ((1 : Nat) = 1)) Program.done) = .error () := rfl

end Reference.Validity.ClassicalGuard
