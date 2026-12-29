import Reference.Validity.LoopExitGives
import Reference.Validity.LoopExitCases

/-! Loop proof entries are checked before the join, so the reason
each exit proves a disjunction can differ. Each example both checks the
exits and looks up the postcondition in the resulting table. -/
namespace Reference.Validity.LoopExitPromises
open LoopExitGuard LoopExitCases LoopExitGives JoinFactExamples JoinFactMerge

-- spec: logic.facts.loop-exit ops.loop.gives
def br (facts : List Signed) : Site := ⟨⟨.broken,[]⟩,facts⟩
-- spec: logic.facts.loop-exit ops.loop.gives
def nextPass : Site := ⟨⟨.back,[]⟩,[]⟩

-- spec: logic.facts.loop-exit ops.loop.gives
def test (q : Guard) (xs : List Site) : Except Unit Unit := do
  let ys ← LoopExitGives.run q xs
  JoinFactWhile.lookup anyScope (tree q) ys

-- spec: logic.facts.loop-exit ops.loop.gives logic.facts.exits
theorem composed (q : Guard) (xs : List Site) (u : Unit) :
    test q xs = .ok u ↔
      Justified q xs ∧ ∃ s ∈ xs, Arrives s.edge.exit := by
  cases u
  change (LoopExitGives.run q xs >>= fun ys => JoinFactWhile.lookup anyScope (tree q) ys)
    = .ok () ↔ _
  rw [bind_ok]
  have vis : JoinFactFresh.Visible anyScope.scope (tree q) := fun _ _ => rfl
  have joint (ys) (h : LoopExitGives.run q xs = .ok ys) :
      JoinFactWhile.lookup anyScope (tree q) ys = .ok () ↔
        ∃ s ∈ xs, Arrives s.edge.exit := by
    rw [JoinFactWhile.found,← LoopExitGives.common q anyScope xs ys h vis,
      (JoinFactWhile.stage ..).accepts]
    rfl
  constructor
  · rintro ⟨ys,h,hit⟩
    exact ⟨((ran ..).mp h).1,(joint _ h).mp hit⟩
  · rintro ⟨ok,live⟩
    have h := (ran q xs _).mpr ⟨ok,(issued ..).mp rfl⟩
    exact ⟨_,h,(joint _ h).mpr live⟩

-- spec: logic.facts.loop-exit ops.loop.gives
theorem compound :
    test nested [nextPass,br [(false,c),(true,a),(false,b)],br [(false,c),(false,a)]] =
      .ok () := rfl

-- spec: logic.facts.loop-exit ops.loop.gives
theorem bound :
    test sideBound [br [(false,a)],br [(true,a),(false,below)],nextPass] = .ok () := rfl

-- spec: logic.facts.loop-exit ops.loop.gives
theorem positive :
    test disj [br [(true,a)],br [(false,a),(true,b)],nextPass] = .ok () := rfl

-- spec: logic.facts.loop-exit ops.loop.gives
theorem negative :
    test pair [nextPass,nextPass,br [(false,a),(false,b)]] = .ok () := rfl

-- spec: logic.facts.loop-exit ops.loop.gives
theorem asymmetric :
    test side [br [(false,a)],br [(true,a),(false,b)],nextPass] = .ok () := rfl

-- spec: logic.facts.loop-exit ops.loop.gives
theorem unmet :
    test side [br [(false,a)],br [(true,a)],nextPass] = .error () := rfl

-- spec: logic.facts.loop-exit ops.loop.gives
theorem unreachable :
    LoopExitGives.run side [nextPass] = .ok [nextPass.edge] ∧
    test side [nextPass] = .error () := ⟨rfl,rfl⟩

end Reference.Validity.LoopExitPromises
