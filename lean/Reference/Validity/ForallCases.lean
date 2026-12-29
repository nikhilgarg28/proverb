import Reference.Validity.ForallProof
import Reference.Validity.SpecializeModel
import Reference.Validity.SplitCases

/-! Obligations at the resolved boundary. Premise evidence in the
example context is either found by a hole or named by key 8. -/
namespace Reference.Validity.ForallCases
open StrategyGoal StrategyTerm StrategyParts ForallIntro ForallUse ForallProof
open SpecializeCases (ref nat num numbers three)

-- spec: logic.prop.forall
def lt (x y : Source) : Source := .pair .call (.pair .call (.leaf (.name (.fn 4))) x) y
-- spec: logic.prop.forall
def n := ref 0
-- spec: logic.prop.forall
def next := Tree.pair .call (.leaf (Leaf.name (.fn 5))) n
-- spec: logic.prop.forall
def below : Source := .pair (.bind (some 1)) nat
  (.pair (.bind none) (lt (ref 1) n) (lt (ref 1) next))

-- spec: logic.prop.forall
def given (known : Bool) : Site :=
  ⟨numbers,fun pre h => known && decide (pre = lt (num 3) n) && (h == none || h == some 8)⟩

-- spec: logic.prop.forall logic.strategy.steps
theorem closure (older : List Fact) :
    prepare (SplitCases.site 7) ⟨⟨below,older⟩,[]⟩ [⟨1,none⟩,⟨8,none⟩] =
      some ⟨⟨lt (ref 1) next,⟨8,lt (ref 1) n⟩ :: older⟩,[(1,nat)]⟩ ∧
    prepare (SplitCases.site 7) ⟨⟨below,older⟩,[]⟩
      [⟨1,some (.data nat)⟩,⟨8,some (.proof (lt (ref 1) n))⟩] =
      some ⟨⟨lt (ref 1) next,⟨8,lt (ref 1) n⟩ :: older⟩,[(1,nat)]⟩ := ⟨rfl,rfl⟩

-- spec: logic.prop.forall
theorem mismatched :
    prepare (SplitCases.site 7) ⟨⟨below,[]⟩,[]⟩
      [⟨1,some (.data (.leaf (.name (.type 1))))⟩] = none ∧
    prepare (SplitCases.site 7) ⟨⟨below,[]⟩,[]⟩ [⟨1,none⟩,⟨8,none⟩,⟨9,none⟩] = none := ⟨rfl,rfl⟩

-- spec: logic.prop.forall
theorem returned :
    applyArgs (given true) below [.value three,.evidence none] = some (lt (num 3) next) ∧
    applyArgs (given true) below [.value three,.evidence (some 8)] = some (lt (num 3) next) ∧
    applyArgs (given true) below [.value three] =
      some (.pair (.bind none) (lt (num 3) n) (lt (num 3) next)) ∧
    applyArgs (given true) below [] = some below := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.prop.forall
theorem no_premise :
    applyArgs (given false) below [.value three,.evidence none] = none ∧
    applyArgs (given true) below [.value three,.evidence (some 9)] = none ∧
    applyArgs (given true) below [.evidence (some 8)] = none ∧
    applyArgs (given true) below [.value three,.value three] = none := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.prop.forall
theorem implicit_use (s : Site) (predicate arg : Source) :
    let all := Tree.pair (.bind (some 1)) nat (.pair .call predicate (ref 1))
    check s all ⟨[],.pair .call predicate arg⟩ = false ∧ check s all ⟨[],all⟩ = true := by
  simp [check,applyArgs]

-- spec: logic.prop.forall
theorem first (xs : Nat → Nat) (len : Nat)
    (all : ∀ i, i < len → xs i < 10) (nonempty : len > 0) : xs 0 < 10 :=
  all 0 nonempty

-- spec: logic.prop.forall
theorem arithmetic (i n : Nat) : (i < n → i < n + 1) ∧ ¬ (∀ j, j ≤ n → j < n) :=
  ⟨fun h => Nat.lt_succ_of_lt h,fun bad => Nat.lt_irrefl _ (bad n (Nat.le_refl _))⟩

-- spec: logic.prop.forall
theorem generic {A : Type} (x : A) (p : A → Prop) (all : ∀ y, p y)
    (trans : ∀ a b c : A, a = b → b = c → a = c) :
    p x ∧ x = x := ⟨all x,trans x x x rfl rfl⟩

-- spec: logic.prop.forall
theorem different :
    ¬ (∀ x y : Nat, x = y) ∧ ¬ (∀ x : Nat, x = 0) :=
  ⟨fun h => Nat.noConfusion (h 0 1),fun h => Nat.noConfusion (h 1)⟩

-- spec: logic.prop.forall
theorem body_obligation (p : Source) (facts : List Fact) :
    let claimed := Tree.pair .call p (.pair .call (.leaf (.name (.fn 5))) (ref 1))
    let goal := Tree.pair (.bind (some 1)) nat claimed
    prepare (SplitCases.site 7) ⟨⟨goal,facts⟩,[]⟩ [⟨1,none⟩] =
      some ⟨⟨claimed,facts⟩,[(1,nat)]⟩ ∧
    check (given true) (.pair .call p (ref 1)) ⟨[],claimed⟩ = false := by
  dsimp only
  exact ⟨rfl,by simp [check,applyArgs,ref]⟩

-- spec: logic.prop.forall logic.strategy.steps
theorem proof_domain (s : Site) (d p : Source) (h : Option Nat) :
    applyArgs s (.pair (.bind (some 1)) d p) [.evidence h] = none ∧
    applyArgs s (.pair (.bind none) d p) [.evidence h] =
      (if s.premise d h then some p else none) := by
  simp [applyArgs]

end Reference.Validity.ForallCases
