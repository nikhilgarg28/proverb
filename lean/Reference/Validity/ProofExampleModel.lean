import Reference.Validity.ProofUse
import Reference.Validity.SignatureExamples

/-! An inhabited interpretation for the block and library rules.
Two aliases denote the third function. A fourth function stays
distinct. A call at another captured variable also stays distinct. -/
namespace Reference.Validity.ProofExampleModel
open EquationPattern EquationValue ProofUse ProofBlock
open SignatureCases (member)
open SignatureExamples (atMember)
open EquationCases (x y)
open WrittenEquality (Pair)

-- spec: logic.unfold.scope logic.eq.use
def norm : Expr → Expr
  | .leaf (.name 10) | .leaf (.name 11) => .leaf (.name 12)
  | .leaf k => .leaf k
  | .app a b => .app (norm a) (norm b)

-- spec: logic.unfold.scope logic.eq.use
def model : Model where
  equal a b := norm a = norm b
  laws := ⟨fun _ => rfl,Eq.symm,Eq.trans,fun h k => by simp only [norm,h,k]⟩
  holds p := ∃ a, norm p = same a a
  identity := by
    intro a b
    change (∃ t, same (norm a) (norm b) = same t t) ↔ norm a = norm b
    simp [exact_pair,eq_comm]
  respects := by
    intro a b eq h
    rw [← eq]
    exact h

-- spec: logic.unfold.scope
def call (n : Nat) (a : Expr) := Expr.app (.leaf (.name n)) a

-- spec: logic.unfold.scope
def alias (n : Nat) : Pair :=
  let body := atMember n ⟨1,1,.direct,.app (.leaf (.name (n+1))) (.slot 0)⟩
  ⟨.body (.plain (call n x)),.body (.opening body (.plain (call n x)))⟩

-- spec: logic.unfold.scope logic.eq.use
def chain := Term.bind (.equation (alias 10))
  (.bind (.equation (alias 11)) (.call (.trans (call 10 x) (call 11 x) (call 12 x)) [1,0]))

-- spec: logic.unfold.scope logic.eq.use
theorem interpreted : Supplies model member (requests chain) := by
  intro p mem out good
  have decided := (WrittenCheck.accepted ..).mpr good
  change p ∈ [alias 10,alias 11] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  all_goals
    have eq := Except.ok.inj decided
    subst out
    intro r h
    cases List.mem_singleton.mp h
    rfl

-- spec: logic.unfold.scope logic.eq.use
theorem composed :
    run member .sealed [] chain = .ok (same (call 10 x) (call 12 x)) ∧
    model.holds (same (call 10 x) (call 12 x)) ∧
    ¬ model.holds (same (call 10 x) (call 13 x)) ∧
    ¬ model.holds (same (call 10 x) (call 12 y)) := by
  have yes : run member .sealed [] chain = .ok (same (call 10 x) (call 12 x)) := rfl
  refine ⟨yes,ProofUse.sound model member [] chain interpreted _
    ((accepted ..).mp yes) (by simp),?_,?_⟩
  all_goals rw [model.identity]; exact fun h => by cases h

end Reference.Validity.ProofExampleModel
