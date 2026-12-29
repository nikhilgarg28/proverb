import Reference.Validity.ReplaceForm
import Reference.Validity.ReplaceWitness

/-! Requiring := on the destination itself cannot be implemented by
just emitting that instruction for a whole local or plain field.
This does not prescribe a way to discharge the vacancy premise. -/
namespace Reference.Validity.ReplaceEmpty
open Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm] (K : Logic Tm LT) (D : Decls Tm LT)
  (sig : FnSig Tm LT) (J : Joins Tm LT)

-- spec: core.check.assign core.syntax.none core.check.replace
theorem vacant {s : State Tm LT} {p : Place Tm LT}
    {r : RVal Tm LT} {rest : Stmt Tm LT} (h : Checks K D sig J s (.assign p r rest)) :
    ∃ q T, PlaceOk K D s p q T .moved := by
  cases h with
  | assign h _ _ _ _ _ _ => exact ⟨_,_,h⟩
  | assignTerm p m _ _ _ _ _ _ _ _ => exact ⟨_,_,.openField p m⟩

-- spec: core.check.assign core.syntax.none core.check.replace
theorem occupied (x : Tm) (r : RVal Tm LT) (rest : Stmt Tm LT) :
    ¬ Checks K D sig J (ReplaceWitness.localState x) (.assign (.loc "flag") r rest) := by
  intro ok
  obtain ⟨_,_,place⟩ := vacant K D sig J ok
  cases place with
  | loc lookup => simp [ReplaceWitness.localState,State.lookup] at lookup

-- spec: core.check.assign core.syntax.none core.check.replace elab.table
def pair (x y : Tm) : State Tm LT :=
  {locals := [("pair",⟨.named "Pair" [] [] [],.owned,
    .opened [("x",.int 32 false false,.whole x),("y",.int 32 false false,.whole y)] false⟩)]}

-- spec: core.check.assign core.syntax.none core.check.replace elab.table
theorem field (x y : Tm) (r : RVal Tm LT) (rest : Stmt Tm LT) :
    ¬ Checks K D sig J (pair x y) (.assign (.field (.loc "pair") "x") r rest) := by
  intro ok
  obtain ⟨_,_,place⟩ := vacant K D sig J ok
  cases place with
  | openField parent child =>
    cases parent with
    | loc lookup =>
      simp [pair,State.lookup] at lookup
      rcases lookup with ⟨rfl,rfl,rfl,rfl⟩
      cases child

-- spec: core.check.assign core.check.replace elab.table
theorem divergence (x y : Tm) (r : RVal Tm LT) (rest : Stmt Tm LT) :
    ReplaceForm.choose .initializedRow .fields .plain = .ok .exchange ∧
    ReplaceForm.choose .pathRule .fields .plain = .ok .requireVacancy ∧
    ¬ Checks K D sig J (pair x y) (.assign (.field (.loc "pair") "x") r rest) :=
  ⟨rfl,rfl,field K D sig J x y r rest⟩

end Reference.Validity.ReplaceEmpty
