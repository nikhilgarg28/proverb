import Reference.Validity.GeneratedGuards
import Reference.Validity.SelfCases

/-! Structural recursion on a list. A call of even on the head is
external. The call of all_even on the tail is the recursive one. -/
namespace Reference.Validity.GeneratedList
open GeneratedBody GeneratedPlan GeneratedRun GeneratedCases DecisionHeader DecisionCall
open DecisionForm DecisionInput DecisionAtom RecursiveCall

-- spec: logic.decide.fn
def even : Owner := {owner with name := 4}

-- spec: logic.decide.fn
def external : Meaning Nat :=
  ⟨fun _ => premises owner,fun _ n => n % 2 = 0,fun _ n => decide (n % 2 = 0)⟩

-- spec: logic.decide.fn
def predicate : Source 1 where
  owner := owner
  arity := rfl
  parameters _ := .data NestedCases.listHead
  arguments _ := SelfCases.onTail.argument
  resolve := resolve
  body := .alternatives (.arm 3 (.boolean 4))
    (.arm 5 (.binary .and 0 (.call 0 (some (publish even))) (self 1)))
  binding := by
    intro q mem found
    obtain ⟨sig,eq,key⟩ := found
    simp [requests,self] at mem
    rcases mem with rfl|rfl|rfl
    · contradiction
    · cases eq; contradiction
    · rfl

-- spec: logic.decide.fn logic.decide.itself
theorem tail : calls predicate = [SelfCases.onTail] := rfl

-- spec: logic.decide.fn logic.decide.itself
def invocation : Model predicate SelfCases.Run where
  facts _ := premises owner
  claim := SelfCases.claim
  body
    | [] => true = true
    | x :: xs => x % 2 = 0 ∧ ∀ _ : x % 2 = 0, SelfCases.claim xs
  opens xs _ := by
    cases xs with
    | nil => simp [SelfCases.claim]
    | cons x xs =>
      simp only [SelfCases.claim,List.mem_cons,or_imp,forall_and,forall_eq]
      exact ⟨fun h => ⟨h.1,fun _ => h.2⟩,fun h => ⟨h.1,h.2 h.1⟩⟩
  operands
    | [],_,_ => .left (.arm (.boolean true))
    | x :: xs,_,smaller =>
      .right (.arm (.and
        (.call external (publish even) x rfl (fun _ _ => decide_eq_true_iff))
        (fun _ => SelfCases.claim xs)
        (fun _ => recur smaller 1 _ (.tail _ (.tail _ (.head _))) xs
          SelfCases.Run.cons (admissible _))))

-- spec: logic.decide.fn
def arg (xs : List Nat) (_ : Fin 1) := xs

-- spec: logic.decide.fn logic.fn.total
def structural : {method : Method arg SelfCases.Run // Projection predicate Unit method} :=
  ⟨.inferred,fun _ => ⟨fun x _ => NestedCases.chain x,SelfCases.projection .body⟩⟩

-- spec: logic.decide.fn logic.decide.itself
theorem all_even :
    ∃ out, generate invocation structural = .ok out ∧
      out.1.program.decisions = [.primitive,.predicate (.generated 4),.predicate (.generated 7)] ∧
      ∀ xs a, out.2 xs a = DecisionEquation.evaluate SelfCases.foundation.1 SelfCases.body xs := by
  have yes : ∃ out, generate invocation structural = .ok out ∧
      out.1.program.decisions = [.primitive,.predicate (.generated 4),.predicate (.generated 7)] :=
    ⟨_,rfl,rfl⟩
  obtain ⟨out,ok,methods⟩ := yes
  exact ⟨out,ok,methods,fun xs a => Bool.eq_iff_iff.mpr
    ((((generated ..).mp ok).2 xs a).trans (SelfCases.all_even xs).symm)⟩

end Reference.Validity.GeneratedList
