import Reference.Finish

namespace Reference.Shared.CoreStage
open Proverb.CoreSpec

/-- A proposed Core body must check under the fragment's declarations and
the function signature. The candidate is independent of the runner,
including its choices of fresh names and proof terms. -/
def Valid [Connectives L] [DecidableEq T] (K : Logic T L) (w : World) (h : Header)
    (body : Stmt T L) : Prop :=
  FnChecks K (declarations K w) (h.sig K) body

end Reference.Shared.CoreStage

namespace Reference.Shared.TypingStage

/-- The represented fixed-width integer type agrees with every fixing
use. Only the default is allowed when the uses place no constraint. -/
def LiteralValid (fixed : List Ty) (chosen : Ty) : Prop :=
  match chosen with
  | .int _ _ true => chosen = Ty.word ∧ fixed ≠ [] ∧ ∀ t ∈ fixed, t = chosen
  | .int _ _ false =>
    (fixed = [] ∧ chosen = IntegerTyping.defaultInt) ∨
    (fixed ≠ [] ∧ ∀ t ∈ fixed, t = chosen)
  | _ => False

theorem literalCheckAgrees (fixed : List Ty) (chosen : Ty) :
    IntegerTyping.validType chosen fixed = true ↔ LiteralValid fixed chosen := by
  cases chosen
  case int bits signed pointer =>
    cases pointer <;> simp [IntegerTyping.validType, LiteralValid, List.all_eq_true, and_assoc]
  all_goals simp [IntegerTyping.validType, LiteralValid]

end Reference.Shared.TypingStage


namespace Reference.Shared
open Proverb.CoreSpec

namespace CoreStage

theorem constantReturn [Connectives L] [DecidableEq T] (K : Logic T L) (laws : LogicLaws K)
    (w : World) (result : Ty) (constant : Const) (ok : ConstOk constant (result.core : CTy T L)) :
    Valid K w {params := [], result} (.ret (.const constant) []) := by
  refine ⟨⟨sizedHeader K w _, (fun h => nomatch h)⟩, ?_⟩
  refine ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩
  apply Checks.ret
  · rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · intro _ h; cases h
  · exact OperandOk.const ok
  · exact laws.conv_refl _ result
  · exact ListedWhole.nil
  · intro _ h; cases h
  · intro _ h; cases h
  · exact fun h => nomatch h
  · rfl
  · exact JumpArgsOk.nil
  · intro _ h; cases h

theorem literalRange (n : Int) (width : Nat) (signed : Bool)
    (fitsWidth : fits n width signed = true) :
    ConstOk (.int n width signed false) (Ty.int width signed false).core (Tm := T) (LT := L) := by
  cases signed
  · simp [fits] at fitsWidth
    exact .unsigned fitsWidth.1 fitsWidth.2
  · simp [fits] at fitsWidth
    exact .signed fitsWidth.1 fitsWidth.2.1 fitsWidth.2.2

/-- Agreement for the direct integer return. The range premise is the
registered literal check and conversion uses the logic-only law. -/
theorem integerReturn [Connectives L] [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    (n : Int) (width : Nat) (signed : Bool) (fitsWidth : fits n width signed = true) :
    Valid K w {params := [], result := .int width signed false}
      (.ret (.const (.int n width signed false)) []) :=
  constantReturn K laws w _ _ (literalRange n width signed fitsWidth)

end CoreStage

end Reference.Shared
