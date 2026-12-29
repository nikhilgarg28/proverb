import Reference.Validity.DecisionOpening
import Reference.Validity.GeneratedList
import Reference.Validity.NamedCases

/-! Strategy examples. A closed application supplies no equation.
The negative examples give countermodels to the available local facts.
They do not refute a recursively defined mathematical predicate. -/
namespace Reference.Validity.OpeningCases
open DecisionOpening GeneratedBody GeneratedCases DecisionHeader

-- spec: logic.decide.known logic.decide.fn
def simple : Application :=
  ⟨publish owner,4,.direct,resolve (premises owner),[],.numeric 0 .nat (.equality .identity) []⟩

-- spec: logic.decide.fn
def evenSource : Source 1 where
  owner := owner
  arity := rfl
  parameters _ := .other
  arguments _ _ := .computed
  resolve := resolve
  body := simple.body
  binding := by
    intro q mem found
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨_,bad,_⟩ := found
    contradiction

-- spec: logic.decide.fn
def evenModel : GeneratedRun.Model evenSource below where
  facts _ := premises owner
  claim n := n % 2 = 0
  body n := n % 2 = 0
  opens _ _ := Iff.rfl
  operands n _ _ := number _ _ _ (n % 2) 0

-- spec: logic.decide.fn
def directMethod : {method : RecursiveCall.Method arg below //
    GeneratedRun.Projection evenSource Unit method} :=
  ⟨ordinary,fun _ => ⟨fun _ _ => NestedCases.chain [],fun _ mem => nomatch mem⟩⟩

-- spec: logic.decide.fn logic.decide.known
theorem simple_fn :
    GeneratedRun.generate evenModel directMethod = .ok
      (⟨publish owner,ordinary,⟨.body,[],none⟩,⟨simple.body,[.primitive]⟩⟩,
       fun n _ => decide (n % 2 = 0)) := by
  apply (GeneratedRun.generated ..).mpr
  exact ⟨(GeneratedPlan.checked ..).mp rfl,fun _ _ => decide_eq_true_iff⟩

-- spec: logic.decide.known logic.decide.fn logic.strategy.equation
theorem direct :
    (rewrite simple (.name 7)).expansion = some ⟨simple.body,[.primitive]⟩ ∧
    (rewrite simple (.written 7 4)).expansion = some ⟨simple.body,[.primitive]⟩ ∧
    (rewrite simple (.written 7 5)).expansion = none ∧
    (rewrite simple (.name 8)).expansion = none := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.decide.known logic.decide.fn
theorem even (n : Nat) (h : decide (n % 2 = 0) = false) :
    (rewrite simple (.name 7)).expansion = some ⟨simple.body,[.primitive]⟩ ∧
    (if decide (4 % 2 = 0) then 4 / 2 else 0) = 2 ∧ n % 2 = 1 :=
  ⟨rfl,rfl,(Nat.mod_two_eq_zero_or_one n).resolve_left (of_decide_eq_false h)⟩

-- spec: logic.decide.known logic.decide.fn
theorem closed :
    (rewrite simple .closed).expansion = none ∧
    ¬ (∀ (P : Nat → Prop) (n : Nat), ¬ P n → n % 2 = 1) := by
  refine ⟨rfl,fun h => ?_⟩
  have bad := h (fun _ => False) 0 id
  contradiction

-- spec: logic.decide.known logic.decide.fn
def recursive : Application :=
  ⟨publish owner,3,.measured,context parity,[],parity.body⟩

-- spec: logic.decide.known logic.decide.fn logic.strategy.steps
theorem one_step :
    (rewrite recursive (.name 7)).expansion =
      some ⟨.branch 0 (.numeric 1 .nat (.equality .identity) []) (self 2),
        [.primitive,.predicate (.generated 7)]⟩ := rfl

-- spec: logic.decide.known logic.decide.fn logic.strategy.steps
theorem two_steps :
    (rewrite recursive (.name 7)).expansion =
      some ⟨recursive.body,[.primitive,.predicate (.generated 7)]⟩ ∧
    ¬ (∀ (P : Nat → Prop) (n : Nat), 3 < n → P (n-4) →
      (if n < 2 then n = 1 else P (n-2))) := by
  refine ⟨rfl,fun h => ?_⟩
  have bad := h (fun n => n = 0) 4 (by decide) rfl
  exact (by decide : ¬ (if 4 < 2 then (4 : Nat) = 1 else (4 : Nat) - 2 = 0)) bad

-- spec: logic.decide.known logic.decide.fn logic.strategy.equation
theorem down (P : Nat → Prop) (n : Nat) (h : 1 < n) (atPrev : P (n-2)) :
    (rewrite recursive (.name 7)).expansion =
      some ⟨recursive.body,[.primitive,.predicate (.generated 7)]⟩ ∧
    (if n < 2 then n = 1 else P (n-2)) := by
  refine ⟨rfl,?_⟩
  rw [ite_eq_right (Nat.not_lt.mpr h)]
  exact atPrev

-- spec: logic.decide.known logic.decide.fn
def matched (known : Bool) : Application :=
  let s := GeneratedList.predicate
  ⟨publish owner,8,mode SelfCases.plan.body known,context s,[],s.body⟩

-- spec: logic.decide.known logic.decide.fn logic.strategy.equation
theorem structural :
    (rewrite (matched false) (.name 7)).expansion = none ∧
    (rewrite (matched true) (.name 7)).expansion =
      some ⟨GeneratedList.predicate.body,
        [.primitive,.predicate (.generated 4),.predicate (.generated 7)]⟩ := ⟨rfl,rfl⟩

-- spec: logic.decide.known logic.decide.fn
theorem generic :
    let s := GeneratedCases.generic [3] .free true
    let application := Application.mk (publish s.owner) 9 .direct (context s) [] s.body
    (rewrite application (.name 7)).expansion = some ⟨s.body,[.same 3]⟩ := rfl

-- spec: logic.decide.known logic.decide.fn.proof
def stated (f : DecisionForm.Form) : Application :=
  ⟨NamedCases.published.signature,4,.direct,simple.resolve,[],f⟩

-- spec: logic.decide.known logic.decide.fn.proof
theorem stated_method :
    (rewrite (stated simple.body) (.name 4)).expansion = some ⟨simple.body,[.primitive]⟩ ∧
    (rewrite (stated simple.body) (.name 0)).expansion = none ∧
    (rewrite (stated (.excluded 0 .other)) (.name 4)).expansion = none := ⟨rfl,rfl,rfl⟩

-- spec: logic.decide.known logic.decide.fn.proof
theorem stated_equation (n : Nat) :
    ∃ ok : DecisionInput.Checked simple.resolve [] simple.body,
      NamedCases.evenWorld.value (.stated 0) n =
        (DecisionRun.run (number simple.resolve [] 0 (n % 2) 0) ok).result := by
  apply DecisionOpening.law NamedCases.evenWorld (stated simple.body)
    NamedCases.published.correct n (.stated 0) rfl (n % 2 = 0)
    (number simple.resolve [] 0 (n % 2) 0) _ (.name 4) ⟨simple.body,[.primitive]⟩ rfl
  change n % 2 < 1 ↔ n % 2 = 0
  exact Nat.lt_one_iff

-- spec: logic.decide.known logic.decide.fn
theorem singleton {A : Type} (entry : DecidableMember.Entry A) (x : A) :
    let s := GeneratedCases.generic [3] .free true
    let a : Application := ⟨publish s.owner,9,.direct,context s,[],s.body⟩
    (rewrite a (.name 7)).expansion = some ⟨s.body,[.same 3]⟩ ∧
      (DecidableLibrary.list entry).same [x] [x] = true :=
  ⟨generic,((DecidableLibrary.list entry).decides [x] [x]).mpr rfl⟩

-- spec: logic.decide.known
theorem no_search :
    (rewrite simple .closed).expansion = none ∧
    ¬ (∀ (d : Nat → Bool) (n : Nat), n % 2 = 0 → (if d n then 1 else 0) = 1) := by
  refine ⟨rfl,fun h => ?_⟩
  have bad := h (fun _ => false) 0 rfl
  contradiction

end Reference.Validity.OpeningCases
