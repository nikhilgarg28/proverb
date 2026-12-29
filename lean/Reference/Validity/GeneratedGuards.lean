import Reference.Validity.GeneratedCases

/-! Recursion under short-circuit operands. The first decision needs
the proof from its left to supply the decrease. The final bad example
has a reachable call with the very same arguments. -/
namespace Reference.Validity.GeneratedGuards
open GeneratedBody GeneratedPlan GeneratedRun GeneratedCases DecisionHeader DecisionForm
open DecisionInput DecisionAtom RecursiveCall CallMeasure

-- spec: logic.decide.fn logic.facts.flow
def guarded : Source 1 where
  owner := owner
  arity := rfl
  parameters _ := .other
  arguments _ _ := .computed
  resolve := resolve
  body := .binary .and 0 (.numeric 0 .nat .lt []) (self 1)
  binding := by
    intro q mem found
    simp [requests,self] at mem
    rcases mem with rfl|rfl
    · obtain ⟨_,bad,_⟩ := found; contradiction
    · rfl

-- spec: logic.decide.fn logic.facts.flow
def guardedModel : Model guarded below where
  facts _ := premises owner
  claim _ := False
  body n := 0 < n ∧ ∀ _ : 0 < n, False
  opens _ _ := ⟨False.elim,fun h => h.2 h.1⟩
  operands n _ smaller :=
    .and (.transport (.numbers .nat 0 n .lt []) ((UseCases.one ..).trans Int.ofNat_lt))
      (fun _ => False)
      (fun pos => recur smaller 1 _ (.tail _ (.head _)) (n-1)
        (Nat.sub_lt pos (by decide)) (admissible _))

-- spec: logic.decide.fn logic.facts.flow logic.decide.itself
theorem decreasing :
    ∃ out, generate guardedModel (sourceMeasure guarded) = .ok out ∧
      ∀ n h, out.2 n h = false := by
  have yes : ∃ out, generate guardedModel (sourceMeasure guarded) = .ok out := ⟨_,rfl⟩
  obtain ⟨out,ok⟩ := yes
  exact ⟨out,ok,fun n h => Bool.eq_false_iff.mpr
    (fun trueAt => (((generated ..).mp ok).2 n h).mp trueAt)⟩

-- spec: logic.decide.fn
inductive Example where
  | small | even | both

-- spec: logic.decide.fn
def rightBody : Example → Form
  | .small => .binary .and 0 (.numeric 0 .nat .le []) (self 1)
  | .even => .binary .or 0 (.numeric 0 .nat (.equality .identity) []) (.neg (self 1))
  | .both => .binary .and 1 (self 1) (.binary .and 0 (.numeric 0 .nat .le []) (self 2))

-- spec: logic.decide.fn
def right (ex : Example) : Source 1 where
  owner := owner
  arity := rfl
  parameters _ := .other
  arguments _ _ := .computed
  resolve := resolve
  body := .branch 4 (.bits 5 .identity) (rightBody ex)
  binding := by
    intro q mem found
    obtain ⟨sig,code,_⟩ := found
    cases ex <;> simp [requests,rightBody,self] at mem
    all_goals
      rcases mem with rfl | rfl | rfl | rfl <;> first | rfl | contradiction

-- spec: logic.decide.fn
def expected (ex : Example) : Output arg below :=
  let call (site : Nat) : StructuralCalls.Call 1 := ⟨site,fun _ => .computed⟩
  let d := Selection.predicate (.generated owner.name)
  let (sites,steps) := match ex with
    | .small | .even => ([call 1],[.primitive,.primitive,d])
    | .both => ([call 1,call 2],[.primitive,d,.primitive,d])
  ⟨publish owner,counted,⟨.body,sites,some .measure⟩,⟨(right ex).body,steps⟩⟩

-- spec: logic.decide.fn logic.facts.flow
theorem branches (ex : Example) : check counted (right ex) = .ok (expected ex) := by
  cases ex <;> rfl

-- spec: logic.decide.fn logic.fn.total
def stuck (i n k : Nat) := i = 1 ∧ 0 < n ∧ n ≤ 9 ∧ k = n

-- spec: logic.decide.fn logic.fn.total
def same : Method arg stuck := .declared measure
  ⟨fun _ => .missing,fun _ => .missing⟩

-- spec: logic.decide.fn logic.fn.total
theorem no_drop : ¬ Drops measure arg stuck 1 := by
  intro decrease
  exact Int.lt_irrefl _ (decrease 1 1 ⟨rfl,by decide,by decide,rfl⟩)

-- spec: logic.decide.fn logic.fn.total
theorem stationary : check same (right .small) = .error .P0312 := rfl

end Reference.Validity.GeneratedGuards
