import Reference.Validity.ByCases

/-! At the dispatch boundary, observe the precise goal, facts and
allowed names passed to search, with no assumption that search is
complete. Prove the logical obligations in the accepted cases directly.
The choice of search algorithm belongs to logic.strategy.search. -/
namespace Reference.Validity.BySearch
open StrategyTerm StrategyGoal ByLookup ByArgument StrategyEvent DueUse
open StrategyCases (x y call)
open ByCases (lib)
open DueCases (context increment)

-- spec: logic.prove.strategy logic.strategy.steps
theorem invocation (library : Library Nat Nat) (pos : Position)
    (g : Goal) (names : List Nat) :
    let c := {context .body with names := names}
    (ByDispatch.stage library (fun _ => none) c g).check (.name pos .search) =
      (applyAt c ⟨g,.strategy (fun due _ => finish .search due (library.search due []))⟩).mapError
        Sum.inr := by
  dsimp only
  rw [ByDispatch.search library _ _ _ pos rfl]
  cases pos <;>
    simp only [ByDispatch.stage,Stage.thenDo,ByLookup.stage,Stage.ofDecision,resolve,
      choose,ite_true,eq_self,and_self,Except.mapError,ByDispatch.obligation]
  all_goals split <;> simp_all

-- spec: logic.prove.strategy
theorem proof_cases (p q r : Prop) (h : p ∨ q) (left : p → r) (right : q → r)
    (f : Nat → Nat) (identity : ∀ n, f n = n) (a : Nat) :
    r ∧ f (f a) = a := ⟨h.elim left right,(identity _).trans (identity a)⟩

-- spec: logic.prove.strategy logic.strategy.steps
def requested : Goal :=
  let flag := StrategyCases.z
  let either := call 24 flag (call 15 x y)
  let implies := Tree.pair (.bind none) flag (call 15 x (.leaf (.number 7)))
  ⟨increment.proposition,[⟨2,implies⟩,⟨1,either⟩]⟩

-- spec: logic.prove.strategy logic.strategy.steps
theorem operation (a b : Nat) (p : Prop) (h : p ∨ a < b) (small : p → a < 7)
    (width : b < 2^32) : a + 1 < 2^32 ∧
    (ByDispatch.stage lib (fun _ => none) (context .body) requested).check
      (.name .operation .search) =
    (ByDispatch.stage lib (fun _ => none) (context .body) requested).check
      (.expression ⟨.operation,.closure true true,.logical [.goal] .optionProof
        (fun g _ => finish .search g (lib.search g []))⟩) := by
  refine ⟨?_,ByDispatch.search _ _ _ _ _ rfl⟩
  cases h with
  | inl hp => exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (small hp)) (by decide)
  | inr lt => exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt lt) width

-- spec: logic.prove.strategy
def unopened : Goal := ⟨call 4 x (.pair .call (.leaf (.name (.fn 25))) x),[]⟩

-- spec: logic.prove.strategy logic.strategy.steps
theorem closed :
    let c := {context .body with names := [25]}
    let named := {lib with search := fun _ ns =>
      (⟨0,0⟩,if ns == [25] then some 8 else none)}
    (ByDispatch.stage named (fun _ => none) c unopened).check (.name .prove .search) =
      .error (.inr (.interrupted (.atStrategy 7 (.noProof unopened)))) ∧
    (named.search unopened [25]).2 = some 8 := ⟨rfl,rfl⟩

end Reference.Validity.BySearch
