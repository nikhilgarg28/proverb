import Reference.Validity.DecisionRecursion
import Reference.Validity.DecisionCall
import Reference.Validity.DecidableMember

/-! The boolean function and its proof can have different recursive
call sites. Construct the function by recursion on the former. Only
then use induction on the latter to establish the decision law. -/
namespace Reference.Validity.DecisionEquation
open DecisionUses DecisionRecursion Smaller RecursiveCall CallTree DecisionFact
open DecisionCall DecisionHeader

variable {X V B : Type} {n : Nat} {arg : X → Fin n → V}
  {compute justify : Invokes X}

-- spec: logic.decide.itself
structure Definition (n : Nat) where
  body : Uses n
  proof : Uses n

-- spec: logic.decide.itself
structure Pair (n : Nat) where
  body : Plan n
  proof : Plan n

-- spec: logic.decide.itself
structure Setup (arg : X → Fin n → V) (compute justify : Invokes X) where
  key : Key
  parameters : Fin n → Parameter
  body : Method arg compute
  proof : Method arg justify

variable (s : Setup arg compute justify)

-- spec: logic.decide.itself
def prepare (d : Definition n) : Except Error (Pair n) :=
  match verify s.key s.parameters .body s.body d.body,
        verify s.key s.parameters .proof s.proof d.proof with
  | .ok b, .ok p => .ok ⟨b,p⟩
  | _, _ => .error .P0326

-- spec: logic.decide.itself
def Ready (d : Definition n) (out : Pair n) :=
  (∃ cs, Calls s.key d.body cs ∧ Valid s.parameters .body s.body cs out.body) ∧
  (∃ cs, Calls s.key d.proof cs ∧ Valid s.parameters .proof s.proof cs out.proof)

-- spec: logic.decide.itself
theorem prepared (d : Definition n) (out : Pair n) :
    prepare s d = .ok out ↔ Ready s d out := by
  cases out
  simp only [prepare,Ready,← verified]
  cases verify s.key s.parameters .body s.body d.body <;>
    cases verify s.key s.parameters .proof s.proof d.proof <;> simp

-- spec: logic.decide.itself
theorem invalid (d : Definition n) :
    prepare s d = .error .P0326 ↔ ¬ ∃ out, Ready s d out := by
  simp only [← prepared]
  cases prepare s d <;> simp

-- spec: logic.decide.itself
def stage : Stage (Definition n) (Pair n) Error :=
  ⟨Ready s,fun d _ => ¬ ∃ out, Ready s d out,prepare s,prepared s,fun d e => by
    cases e; exact invalid s d⟩

-- spec: logic.decide.itself logic.fn.total
theorem separate (d : Definition n) (out : Pair n) (ok : prepare s d = .ok out)
    (bodyModel : s.body = .inferred →
      ∃ tree : X → Fin n → Tree B, Projects (header s.parameters .body) out.body.calls compute tree)
    (proofModel : s.proof = .inferred →
      ∃ tree : X → Fin n → Tree B, Projects (header s.parameters .proof) out.proof.calls justify tree) :
    (out.body.target = .body ∧ Calls s.key d.body out.body.calls ∧
      WellFounded (Next out.body.calls compute)) ∧
    (out.proof.target = .proof ∧ Calls s.key d.proof out.proof.calls ∧
      WellFounded (Next out.proof.calls justify)) := by
  have ready := (prepared ..).mp ok
  exact ⟨terminates _ _ _ _ _ _ ((verified ..).mpr ready.1) bodyModel,
         terminates _ _ _ _ _ _ ((verified ..).mpr ready.2) proofModel⟩

variable {R S : X → X → Prop}

-- spec: logic.decide.itself logic.decide.fn
abbrev Body (R : X → X → Prop) := (x : X) → ((y : X) → R y x → Bool) → Bool

-- spec: logic.decide.itself logic.decide.fn
def evaluate (order : WellFounded R) (body : Body R) : X → Bool :=
  order.fix (C := fun _ => Bool) body

-- spec: logic.decide.itself logic.decide.fn
theorem unfold_once (order : WellFounded R) (body : Body R) (x : X) :
    evaluate order body x = body x (fun y _ => evaluate order body y) :=
  equation R order (Y := fun _ => Bool) body x

/-- A local proof can rely on the equivalence only at the strictly
smaller applications of the proof, including uses in opened bodies. -/
-- spec: logic.decide.itself logic.decide.decider
def StepProof (S : X → X → Prop) (claim : X → Prop) (body : Body R) (d : X → Bool) :=
  ∀ x, (∀ y, S y x → (d y = true ↔ claim y)) →
    (body x (fun y _ => d y) = true ↔ claim x)

-- spec: logic.decide.itself logic.decide.decider
theorem law (tasks : WellFounded R) (proofs : WellFounded S) (claim : X → Prop)
    (body : Body R) (step : StepProof S claim body (evaluate tasks body)) (x : X) :
    evaluate tasks body x = true ↔ claim x := by
  induction x using proofs.induction with
  | h x ih => rw [unfold_once]; exact step x ih

-- spec: logic.decide.itself logic.decide.decider
def decision (tasks : WellFounded R) (proofs : WellFounded S) (claim : X → Prop)
    (body : Body R) (step : StepProof S claim body (evaluate tasks body)) (x : X) :
    Decision (claim x) := ⟨_,law tasks proofs claim body step x⟩

-- spec: logic.decide.itself gen.std.decidable-eq
theorem equality {A : Type} {rb rp : A × A → A × A → Prop}
    (tasks : WellFounded rb) (proofs : WellFounded rp) (body : Body rb)
    (step : StepProof rp (fun p => p.1 = p.2) body (evaluate tasks body)) :
    DecidableMember.Law (fun a b => evaluate tasks body (a,b)) :=
  fun a b => law tasks proofs (fun p => p.1 = p.2) body step (a,b)

-- spec: logic.decide.itself logic.decide.fn
theorem generated (f : Owner) (m : Meaning X) (tasks : WellFounded R)
    (proofs : WellFounded S) (body : Body R)
    (step : ∀ x, CanCall f (m.facts x) →
      (∀ y, S y x → CanCall f (m.facts y) →
        (evaluate tasks body y = true ↔ m.claim f.name y)) →
      (body x (fun y _ => evaluate tasks body y) = true ↔ m.claim f.name x))
    (eq : ∀ x, CanCall f (m.facts x) →
      m.value (.generated f.name) x = evaluate tasks body x) :
    Correct m (project f (.generated f.name) []) := by
  intro x ok
  change m.value (.generated f.name) x = true ↔ m.claim f.name x
  rw [eq x ⟨ok.1,ok.2.1⟩]
  induction x using proofs.induction with
  | h x ih =>
    rw [unfold_once]
    exact step x ⟨ok.1,ok.2.1⟩ fun y smaller hy =>
      ih y smaller ⟨hy.1,hy.2,by simp [Has,project]⟩

end Reference.Validity.DecisionEquation
