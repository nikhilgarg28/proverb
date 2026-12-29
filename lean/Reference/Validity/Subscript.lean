import Reference.Validity.Apart
import Reference.Validity.Read

/-! The Core checker for an indexed place after the parent and unsigned
operands have declarative derivations. Hole-free bounds evidence is
checked against the actual kernel in the caller's logical context. -/
namespace Reference.Validity.Subscript
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

variable (P : Program) (S : State KTm KTy) (g : Gen KTm KTy)
local notation "K" => logic P
local notation "D" => decls P
local notation "O" => oracle P

variable {p : Place KTm KTy} {rp : RPlace KTm} {T U : Ty} {t n pr : KTm}
    {o : Operand KTm KTy} {w : Nat} {z : Bool} {i : KTm}

/-- Core bounds use strict inequality for an element and two non-strict
inequalities for a half-open range. This identifies their exact kernel
propositions before checking the supplied proof. -/
-- spec: core.check.element ops.by.prop
theorem goals (a b length : KTm) :
    (K).inBounds a length = .ty (natLt a length) ∧
    (K).rangeIn a b length = .ty (andProp (natLe a b) (natLe b length)) := ⟨rfl, rfl⟩

-- spec: core.check.element core.syntax.places
private theorem parent (ctx : Read.Context D O) (path : Projection.Path p)
    (base : PlaceOk K D S p rp T (.whole t)) :
    (place K D O S p).run g = .ok ((rp, T, .whole t), g) :=
  ((Projection.resolves K D O ctx.toContext path S g).1 ..).mpr ⟨base, rfl⟩

-- spec: core.check.element core.syntax.places
private theorem bound (ctx : Read.Context D O) (dom : Read.Domain (D).usize o)
    (value : OperandOk K D S o (.int w false z) i S) :
    (operand K D O S o).run g = .ok ((.int w false z, i, S), g) :=
  observed_ok.mp (((Read.single K ctx (Parameter.kernel P) dom S g).1 ..).mpr ⟨value, rfl⟩)

-- spec: core.check.element core.syntax.places
theorem element (ctx : Read.Context D O) (path : Projection.Path p)
    (base : PlaceOk K D S p rp T (.whole t)) (seq : (K).elems T t = some (U, n))
    (dom : Read.Domain (D).usize o) (stay : o.isMove = false)
    (value : OperandOk K D S o (.int w false z) i S) (clean : pr.holes = []) :
    let idx := (K).indexModel w i
    ((place K D O S (.elem p o pr)).run g).mapError CoreError.rule =
      if (O).hasType S.logic pr ((K).inBounds idx n) then
        .ok ((rp.push (.elem idx), U, .whole ((K).elem T t idx pr)), g)
      else .error "core.check.element" := by
  dsimp only
  rw [place, StateT.run_bind, parent P S g ctx path base]
  simp only [Bind.bind, Except.bind, seq, stay, Bool.not_false, need, ↓reduceIte,
    StateT.bind, StateT.run]
  rw [show (liftM (pure () : Chk Unit) : M KTm KTy Unit) g = .ok ((), g) from rfl]
  dsimp only
  rw [show operand K D O S o g = _ from bound P S g ctx dom value]
  simp only [unsignedWidth, StateT.bind, Bind.bind, Except.bind]
  rw [show termHere K O S pr _ g = _ from Apart.explicit P S g clean _]
  cases h : (O).hasType S.logic pr ((K).inBounds ((K).indexModel w i) n) <;> simp [h] <;> rfl

-- spec: core.check.element core.syntax.places
theorem range (ctx : Read.Context D O) (path : Projection.Path p)
    (base : PlaceOk K D S p rp T (.whole t)) (seq : (K).elems T t = some (U, n))
    {o₁ o₂ : Operand KTm KTy} {lo hi : KTm}
    (dom₁ : Read.Domain (D).usize o₁) (dom₂ : Read.Domain (D).usize o₂)
    (stay₁ : o₁.isMove = false) (stay₂ : o₂.isMove = false)
    (left : OperandOk K D S o₁ (.int w false z) lo S)
    (right : OperandOk K D S o₂ (.int w false z) hi S)
    (same : ((CTy.int w false z : Ty) == .int w false z) = true) (clean : pr.holes = []) :
    let a := (K).indexModel w lo
    let b := (K).indexModel w hi
    ((place K D O S (.range p o₁ o₂ pr)).run g).mapError CoreError.rule =
      if w ≤ (D).usize ∧ (O).hasType S.logic pr ((K).rangeIn a b n) = true then
        .ok ((rp.push (.range a b), .slice U, .whole ((K).range T t a b ((K).indexFits w hi))), g)
      else .error "core.check.element" := by
  dsimp only
  rw [place, StateT.run_bind, parent P S g ctx path base]
  have passed : (liftM (pure () : Chk Unit) : M KTm KTy Unit) g = .ok ((), g) := rfl
  simp only [Bind.bind, Except.bind, seq, stay₁, stay₂, Bool.not_false, Bool.and_self,
    need, ↓reduceIte, StateT.bind, StateT.run, passed]
  rw [show operand K D O S o₁ g = _ from bound P S g ctx dom₁ left]
  dsimp only
  rw [show operand K D O S o₂ g = _ from bound P S g ctx dom₂ right]
  simp only [unsignedWidth, same, ↓reduceIte, StateT.bind, Bind.bind, Except.bind, passed]
  by_cases fits : w ≤ (D).usize
  · simp only [fits, decide_true, ↓reduceIte, passed, true_and]
    rw [show termHere K O S pr _ g = _ from Apart.explicit P S g clean _]
    cases h : (O).hasType S.logic pr ((K).rangeIn ((K).indexModel w lo) ((K).indexModel w hi) n) <;>
      simp [h] <;> rfl
  · simp only [fits, false_and, ↓reduceIte, decide_false]
    rfl

end Reference.Validity.Subscript
