import Reference.Validity.StrategyAccess
import Reference.Validity.TermArms

namespace Reference.Validity.TermCases
open StrategyGoal StrategyTerm

-- spec: logic.strategy.term logic.strategy.goal
def chooseStep (g : Goal) : Nat :=
  match want g with
  | .pair .both .. => 0
  | .pair (.bind _) .. => 1
  | _ => 2

-- spec: logic.strategy.term logic.strategy.goal
theorem by_form (p q : Source) (facts : List Fact) :
    chooseStep (present ⟨.pair .both p q,facts⟩) = 0 ∧
    chooseStep (present ⟨.pair (.bind none) p q,facts⟩) = 1 ∧
    chooseStep (present ⟨.pair .same p q,facts⟩) = 2 := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.term logic.strategy.goal
theorem on_left (c a b rhs : Source) (facts : List Fact) :
    want (present ⟨.pair .same (.fork .ifThen c a b) rhs,facts⟩) =
      .pair .same (.fork .ifThen (describe [] c) (describe [] a) (describe [] b))
        (describe [] rhs) := rfl

-- spec: logic.strategy.term logic.strategy.goal
theorem at_three (h : Nat) (older : List Fact) :
    let f := Tree.leaf (B := Option Nat) (.ref 1)
    let zero := Tree.leaf (B := Option Nat) (.number 0)
    let domain := Tree.leaf (B := Option Nat) (.name (.type 0))
    let p := Tree.pair (A := Leaf) (.bind (some 2)) domain
      (.pair .same (.pair .call f (.leaf (.ref 2))) zero)
    let g := present ⟨.pair .same (.pair .call f (.leaf (.number 3))) zero,
      older ++ [⟨h,p⟩]⟩
    g.facts.head?.map says = some (.pair (.bind ()) (describe [] domain)
      (.pair .same (.pair .call (describe [] f) (.leaf (.bound 0))) (describe [] zero))) ∧
    want g = .pair .same (.pair .call (describe [] f) (.leaf (.free (.number 3))))
      (describe [] zero) := by
  dsimp only
  constructor
  · simp only [present,List.reverse_append,List.reverse_singleton,List.cons_append,
      List.nil_append,List.head?_cons]; rfl
  · rfl

-- spec: logic.strategy.term
theorem nested : describe [] (.pair (.bind (some 7)) (.leaf (.name (.type 0)))
    (.pair (.bind none) (.leaf (.ref 7)) (.pair .same (.leaf (.ref 7)) (.leaf (.ref 8))))) =
    .pair (.bind ()) (.leaf (.free (.name (.type 0))))
      (.pair (.bind ()) (.leaf (.bound 0))
        (.pair .same (.leaf (.bound 1)) (.leaf (.free (.ref 8))))) := rfl

-- spec: logic.strategy.term
theorem unequal (x y : Nat) (different : x ≠ y) (interpret : Nat → Nat)
    (equal : interpret x = interpret y) :
    interpret x = interpret y ∧
    same (describe [] (.leaf (.ref x))) (describe [] (.leaf (.ref y))) = false := by
  exact ⟨equal,by simp [same,describe,expose,index,different]⟩

-- spec: logic.strategy.term
theorem equivalent (p q : Prop) :
    (p ∧ q ↔ q ∧ p) ∧
    same (describe [] (.pair .both (.leaf (.ref 0)) (.leaf (.ref 1))))
      (describe [] (.pair .both (.leaf (.ref 1)) (.leaf (.ref 0)))) = false :=
  ⟨and_comm,rfl⟩

-- spec: logic.strategy.goal
def kernel : StrategyAccess.Kernel Nat Nat :=
  ⟨fun _ code => if code = 0 then none else some code,
    fun g e => decide (g.proposition = .leaf (.ref e))⟩

-- spec: logic.strategy.goal
theorem check_goal :
    let run := fun i answer => StrategyAccess.admit (n := 0) kernel
      ⟨.leaf (.ref i),[]⟩ (.proveBy answer)
    run 1 none = .error .noProof ∧ run 1 (some 0) = .error .invalidProof ∧
    run 1 (some 1) = .ok (.proof 1) ∧ run 2 (some 1) = .error .invalidProof :=
  ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.TermCases
