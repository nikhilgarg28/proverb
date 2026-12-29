import Reference.Validity.DecisionEquation
import Reference.Validity.NestedCases
import Reference.Validity.InductionCases

/-! Check both fixtures of logic.decide.itself. The same recursive
application supplies the boolean result and the induction hypothesis
for all_even. Give actual projection models for both checks. -/
namespace Reference.Validity.SelfCases
open DecisionRecursion DecisionEquation DecisionUses StructuralCalls Smaller CallTree
open NestedCases (listHead tail chain)

-- spec: logic.decide.itself
def color : Setup (fun (x : Bool × Bool) (i : Fin 2) => if i = 0 then x.1 else x.2)
    (fun _ x y => y = x) (fun _ _ _ => False) :=
  ⟨.identity 0,fun _ => .data ⟨0,[]⟩,.inferred,.inferred⟩

-- spec: logic.decide.itself
def same : Uses 2 := .decision (.identity 0) ⟨0,fun i => .matched i []⟩

-- spec: logic.decide.itself
theorem circular_same : prepare color ⟨same,.empty⟩ = .error .P0326 := rfl

-- spec: logic.decide.itself
theorem hidden_same : prepare color ⟨.opened (.opened same),.empty⟩ = .error .P0326 := rfl

-- spec: logic.decide.itself
theorem circular_proof : prepare color ⟨.empty,.opened same⟩ = .error .P0326 := rfl

-- spec: logic.decide.itself
theorem external : prepare color ⟨.dependency (.predicate 0),.empty⟩ =
    .ok ⟨⟨.body,[],none⟩,⟨.proof,[],none⟩⟩ := rfl

-- spec: logic.decide.itself
inductive Run : Nat → List Nat → List Nat → Prop where
  | cons : Run 1 (x :: xs) xs

-- spec: logic.decide.itself
def allEven : Setup (fun (x : List Nat) (_ : Fin 1) => x) Run Run :=
  ⟨.predicate 1,fun _ => .data listHead,.inferred,.inferred⟩

-- spec: logic.decide.itself
def onTail : Call 1 := ⟨1,fun i => .matched i [tail]⟩

-- spec: logic.decide.itself
def uses : Uses 1 :=
  .join (.decision (.predicate 0) ⟨0,fun _ => .computed⟩)
    (.decision (.predicate 1) onTail)

-- spec: logic.decide.itself
def plan : DecisionEquation.Pair 1 :=
  ⟨⟨.body,[onTail],some (.positions [0])⟩,⟨.proof,[onTail],some (.positions [0])⟩⟩

-- spec: logic.decide.itself logic.decide.fn
theorem recursive : prepare allEven ⟨uses,.opened uses⟩ = .ok plan := rfl

-- spec: logic.decide.itself
theorem dependency : prepare allEven ⟨uses,.join uses (.dependency (.predicate 1))⟩ =
    .error .P0326 := rfl

-- spec: logic.decide.itself
theorem projection (role : Role) :
    Projects (header allEven.parameters role) [onTail] Run (fun x _ => chain x) := by
  intro c mem xs ys next i j path h
  have : c = onTail := by simpa using mem
  subst c
  simp only [onTail,Argument.matched.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  cases next
  apply Trace.next _ Trace.here
  intro _
  exact Child.select (has := fun _ => True) (child := fun _ _ => chain _) () True.intro

-- spec: logic.decide.itself logic.fn.total
theorem foundation :
    WellFounded (Next plan.body.calls Run) ∧ WellFounded (Next plan.proof.calls Run) := by
  have both := separate allEven _ plan recursive
    (fun _ => ⟨_,projection .body⟩) (fun _ => ⟨_,projection .proof⟩)
  exact ⟨both.1.2.2,both.2.2.2⟩

-- spec: logic.decide.itself logic.decide.fn
def body : Body (Next [onTail] Run)
  | [],_ => true
  | x :: xs,recur => decide (x % 2 = 0) && recur xs ⟨onTail,.head _,Run.cons⟩

-- spec: logic.decide.itself logic.decide.fn
def claim (xs : List Nat) := ∀ x ∈ xs, x % 2 = 0

-- spec: logic.decide.itself logic.decide.fn
theorem step : StepProof (Next [onTail] Run) claim body (evaluate foundation.1 body) := by
  intro xs ih
  cases xs with
  | nil => simp [body,claim]
  | cons x xs =>
    have tailLaw := ih xs ⟨onTail,.head _,Run.cons⟩
    simp only [body,Bool.and_eq_true,decide_eq_true_eq,tailLaw]
    simp [claim]

-- spec: logic.decide.itself logic.decide.fn logic.decide.decider
theorem all_even (xs : List Nat) :
    evaluate foundation.1 body xs = true ↔ ∀ x ∈ xs, x % 2 = 0 :=
  law foundation.1 foundation.2 claim body step xs

-- spec: logic.decide.itself logic.fn.total
theorem by_measure :
    verify (.predicate 4) InductionCases.lemma3.parameters .body
      (.declared (InductionCases.natural 0) (InductionCases.count 0))
      (.opened (.decision (.predicate 4) (InductionCases.recurse .computed))) =
      .ok ⟨.body,[InductionCases.recurse .computed],some .measure⟩ := rfl

-- spec: logic.decide.itself logic.fn.total.prop
theorem proof_only :
    let call := InductionCases.recurse (.matched 2 [InductionCases.viaPart])
    let ps := InductionCases.lemma3.parameters
    let method : RecursiveCall.Method InductionCases.args InductionCases.edge := .inferred
    schedule ps .body method [call] = .error .P0326 ∧
      schedule ps .proof method [call] = .ok ⟨.proof,[call],some (.positions [2])⟩ :=
  ⟨rfl,rfl⟩

end Reference.Validity.SelfCases
