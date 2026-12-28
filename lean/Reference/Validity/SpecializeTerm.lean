import Reference.Validity.StrategySwap

/-! Compare a named substitution in resolved syntax with removing
the outermost binder in the strategy's public description. The
new value is in the calling context. Inner binders, including
implications, count in its distance to the removed binder. -/
namespace Reference.Validity.SpecializeTerm
open StrategyTerm StrategySwap

-- spec: logic.strategy.steps logic.strategy.term
def fill (arg : Term) (depth : Nat) : Term → Term
  | .leaf (.bound i) => if i = depth then arg else .leaf (.bound i)
  | .leaf (.free a) => .leaf (.free a)
  | .pair (.bind b) a p => .pair (.bind b) (fill arg depth a) (fill arg (depth+1) p)
  | .pair .call f a => .pair .call (fill arg depth f) (fill arg depth a)
  | .pair .same a b => .pair .same (fill arg depth a) (fill arg depth b)
  | .pair .both a b => .pair .both (fill arg depth a) (fill arg depth b)
  | .fork k c a b => .fork k (fill arg depth c) (fill arg depth a) (fill arg depth b)

-- spec: logic.strategy.steps logic.strategy.term
theorem inside (s : Scope) (x i : Nat) (h : index x s = some i) (extra : Scope) :
    index x (s ++ extra) = some i ∧ i < s.length := by
  obtain ⟨pre,post,rfl,fresh,rfl⟩ := (distance ..).mp h
  refine ⟨(distance ..).mpr ⟨pre,post ++ extra,by simp,fresh,rfl⟩,?_⟩
  simp

-- spec: logic.strategy.steps logic.strategy.term
theorem other (s : Scope) (i x : Nat) (ne : x ≠ i) (arg : Term) :
    fill arg s.length (.leaf (expose (s ++ [some i]) (.ref x))) =
      .leaf (expose s (.ref x)) := by
  cases h : index x s with
  | none =>
    have no : index x (s ++ [some i]) = none := by
      simp [free_iff,(free_iff ..).mp h,ne]
    simp [expose,h,no,fill]
  | some j =>
    obtain ⟨same,lt⟩ := inside _ _ _ h [some i]
    simp [expose,same,h,fill,Nat.ne_of_lt lt]

-- spec: logic.strategy.steps logic.strategy.term
def Fresh (i : Nat) (a : Source) (s : Scope) : Source → Prop
  | .leaf (.ref x) => x = i → some i ∉ s ∧ describe s a = describe [] a
  | .leaf _ => True
  | .pair (.bind b) x y => Fresh i a s x ∧ Fresh i a (b :: s) y
  | .pair _ x y => Fresh i a s x ∧ Fresh i a s y
  | .fork _ x y z => Fresh i a s x ∧ Fresh i a s y ∧ Fresh i a s z

-- spec: logic.strategy.steps logic.prop.forall
def applyAt (i : Nat) (arg body : Source) :=
  replace ⟨.leaf (.ref i),arg⟩ body

-- spec: logic.strategy.steps logic.strategy.term logic.prop.forall
theorem opened (i : Nat) (arg body : Source) (s : Scope) (ok : Fresh i arg s body) :
    describe s (applyAt i arg body) =
      fill (describe [] arg) s.length (describe (s ++ [some i]) body) := by
  unfold applyAt
  induction body generalizing s with
  | leaf l =>
    cases l with
    | ref x =>
      by_cases eq : x = i
      · subst x
        obtain ⟨fresh,same⟩ := ok rfl
        have hit : index i (s ++ [some i]) = some s.length :=
          (distance ..).mpr ⟨s,[],rfl,fresh,rfl⟩
        simp [replace,describe,expose,hit,fill,same]
      · simp only [replace,Tree.leaf.injEq,Leaf.ref.injEq,ite_eq_right eq,describe]
        exact (other s i x eq _).symm
    | _ => simp [describe,expose,replace,fill]
  | pair op x y l r =>
    cases op <;> simp only [Fresh] at ok <;>
      simp [replace,describe,fill,l _ ok.1,r _ ok.2]
  | fork k x y z c l r =>
    simp [replace,describe,fill,c _ ok.1,l _ ok.2.1,r _ ok.2.2]

end Reference.Validity.SpecializeTerm
