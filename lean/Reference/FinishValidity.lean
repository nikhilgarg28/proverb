import Reference.Finish

namespace Reference.Shared.CoreStage
open Proverb.CoreSpec

/-- A proposed Core body must check under the fragment's declarations and
the function signature. The candidate is independent of the runner,
including its choices of fresh names and proof terms. -/
def Valid [DecidableEq T] (K : Logic T L) (w : World) (h : Header)
    (body : Stmt T L) : Prop :=
  FnChecks K (declarations K w) (h.sig K) body

end Reference.Shared.CoreStage

namespace Reference.Shared.TypingStage

/-- The represented fixed-width integer type agrees with every fixing
use. Only the default is allowed when the uses place no constraint. -/
def LiteralValid (fixed : List Ty) (chosen : Ty) : Prop :=
  match chosen with
  | .int _ _ false =>
    (fixed = [] ∧ chosen = IntegerTyping.defaultInt) ∨
    (fixed ≠ [] ∧ ∀ t ∈ fixed, t = chosen)
  | _ => False

theorem literalCheckAgrees (fixed : List Ty) (chosen : Ty) :
    IntegerTyping.validType chosen fixed = true ↔ LiteralValid fixed chosen := by
  cases chosen
  case int bits signed pointer =>
    cases pointer <;> simp [IntegerTyping.validType, LiteralValid, List.all_eq_true]
  all_goals simp [IntegerTyping.validType, LiteralValid]

theorem findsValidLiteral {p : String} {fixed : List Ty} {chosen : Ty}
    (accepted : ((IntegerTyping.findType p fixed).run allRules Work.done).result = .accept chosen) :
    LiteralValid fixed chosen := by
  let candidate := fixed.head?.getD IntegerTyping.defaultInt
  by_cases pass : IntegerTyping.validType candidate fixed = true
  · have same : candidate = chosen := by
      simpa [IntegerTyping.findType, candidate, pass, Build.act, Work.result, Work.replay, allRules]
        using accepted
    rw [← same]
    exact (literalCheckAgrees _ _).mp pass
  · simp [IntegerTyping.findType, candidate, pass, Build.blocked, Work.result, Work.replay] at accepted

end Reference.Shared.TypingStage
