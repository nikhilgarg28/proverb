import Reference.Validity.StrategySpecialize

/-! The newest fact in fact-at-a-value. The fixture reader covers
numerals at Nat. Each number is tested at the universal's own domain. -/
namespace Reference.Validity.SpecializeCases
open StrategyTerm StrategyGoal StrategySpecialize

-- spec: logic.strategy.steps
def nat : Source := .leaf (.name (.type 0))
-- spec: logic.strategy.steps
def num (n : Int) : Source := .leaf (.number n)
-- spec: logic.strategy.steps
def ref (i : Nat) : Source := .leaf (.ref i)
-- spec: logic.strategy.steps
def zeroAt (x : Source) : Source := .pair .same (.pair .call (ref 1) x) (num 0)

-- spec: logic.strategy.steps
def numbers : Reader where
  read d t := match t with
    | .leaf (.free (.number n)) => if d = nat ∧ 0 ≤ n then some (num n) else none
    | _ => none
  typed d t a := ∃ n : Int, t = .leaf (.free (.number n)) ∧ d = nat ∧ 0 ≤ n ∧ a = num n
  checked d t a := by
    cases t with
    | leaf l =>
      cases l with
      | free x =>
        cases x with
        | number n =>
          by_cases h : d = nat ∧ 0 ≤ n
          · simp [h.1,h.2,eq_comm]
          · simp [h]
            exact fun hd hn => False.elim (h ⟨hd,hn⟩)
        | _ => simp
      | bound => simp
    | _ => simp

-- spec: logic.strategy.steps
def all : Fact := ⟨2,.pair (.bind (some 3)) nat (zeroAt (ref 3))⟩

-- spec: logic.strategy.steps
def three : Term := .leaf (.free (.number 3))

-- spec: logic.strategy.steps logic.strategy.goal
def useNewest (g : Goal) : Option Goal := do
  let f ← g.facts.head?
  let newFact ← specialize numbers 4 f three
  return StrategyFacts.add g newFact

-- spec: logic.strategy.steps logic.strategy.goal logic.prop.forall
theorem applied (older : List Fact) :
    useNewest (present ⟨zeroAt (num 3),older ++ [all]⟩) =
      some ⟨zeroAt (num 3),⟨4,zeroAt (num 3)⟩ :: all :: older.reverse⟩ := by
  simp only [present,List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append]
  rfl

-- spec: logic.strategy.steps logic.strategy.goal
theorem no_instance :
    useNewest ⟨zeroAt (num 3),[]⟩ = none ∧
    useNewest ⟨zeroAt (num 3),[⟨5,.pair (.bind none) nat (zeroAt (ref 3))⟩,all]⟩ = none ∧
    specialize numbers 4 all (.leaf (.free (.number (-1)))) = none ∧
    specialize numbers 4 all (.leaf (.bound 0)) = none ∧
    specialize numbers 4 ⟨2,zeroAt (ref 3)⟩ three = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.strategy.steps logic.strategy.term
theorem nested :
    let inside := fun (a : Source) => Tree.pair (.bind (some 6)) nat
      (.pair (.bind none) (zeroAt a) (.pair .same (ref 6) a))
    let f : Fact := ⟨2,.pair (.bind (some 3)) nat (inside (ref 3))⟩
    specialize numbers 4 f three = some ⟨4,inside (num 3)⟩ ∧
    (specialize numbers 4 f three).map says = some (.pair (.bind ()) (describe [] nat)
      (.pair (.bind ()) (describe [] (zeroAt (num 3))) (.pair .same (.leaf (.bound 1)) three))) :=
    ⟨rfl,rfl⟩

-- spec: logic.strategy.steps logic.strategy.term
theorem capture :
    ¬ SpecializeTerm.Fresh 3 (ref 6) [] (.pair (.bind (some 6)) nat (ref 3)) := by
  intro h
  have eq := (h.2 rfl).2
  change Tree.leaf (B := Unit) (Visible.bound 0) = .leaf (.free (.ref 6)) at eq
  contradiction

end Reference.Validity.SpecializeCases
