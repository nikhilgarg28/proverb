import Reference.Validity.Primitive

/-! Unicode scalars, their actual Core snapshot predicate and the
two inverse primitives. The proofs concern the meaning of the predicate
and the shape of the generated terms, before kernel proof checking. -/
namespace Reference.Validity.Character
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Run
open Reference.Validity.Formula

-- spec: text.char types.logical.snapshot core.syntax.types
def Scalar (n : Nat) : Prop := n ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ n ∧ n ≤ 0xDFFF)

variable {σ : Env} {a : String} {n : Nat} {t : KTm}

-- spec: text.char types.logical.snapshot core.syntax.types
theorem scalar (h : N σ t n) : Denotes σ (scalarProp t) (Scalar n) := by
  rw [show Scalar n = (n ≤ 0x10FFFF ∧ (n ≤ 0xD7FF ∨ 0xE000 ≤ n)) by
    apply propext; unfold Scalar; omega]
  exact .and (.le h .lit) (.or (.le h .lit) (.le .lit h))

/-- Interpret the predicate at a number by opening its single binder.
This checks the actual domain, universe arguments and range of the pair. -/
-- spec: types.logical.snapshot core.syntax.types
def Contains (ty : KTm) (n : Nat) : Prop :=
  ∃ pred, ty = .app (.app (.const "PSigma" [1, 0]) (.const "Nat" []))
      (.lam (.const "Nat" []) pred) ∧
    Holds (fun _ => none) (some (pred.mapFree (fun i d =>
      if i = 0 ∧ d = 0 then .nat n else .bound (i + d)) 0))

-- spec: text.char types.logical.snapshot core.syntax.types
theorem snapshot (n : Nat) : Contains charTy n ↔ Scalar n := by
  have fact := holds_iff (scalar (σ := fun _ => none) (n := n) .lit)
  constructor
  · rintro ⟨pred, eq, h⟩
    have same : scalarProp (.bound 0) = pred := by
      change KTm.app _ (.lam _ (scalarProp (.bound 0))) = KTm.app _ (.lam _ pred) at eq
      exact (KTm.lam.inj (KTm.app.inj eq).2).2
    subst pred
    exact fact.mp h
  · exact fun h => ⟨scalarProp (.bound 0), rfl, fact.mpr h⟩

-- spec: text.char core.syntax.types
theorem constant {Tm LT : Type} :
    ConstOk (Tm := Tm) (LT := LT) (.char n) .char ↔ Scalar n := by
  unfold Scalar
  constructor
  · intro ok
    cases ok
    omega
  · intro ok
    exact .char (by omega)

-- spec: core.syntax.types types.logical.snapshot
theorem constant_snapshot (P : Program) (n : Nat) :
    (logic P).const (.char n) = charSnap (.nat n) (scalarProof n) ∧
    constCells (.char n) = [.char n] := ⟨rfl, rfl⟩

-- spec: text.char core.check.prim
theorem from_bound (ha : σ a = some (.unsigned 32 n)) :
    Holds σ (primBound .charFrom [(a, .int 32 false false)] .char) ↔ Scalar n :=
  holds_iff (scalar (read_nat ha))

-- spec: core.check.prim types.logical.snapshot
theorem from_snapshot (a pf : String) :
    primValue .charFrom [] [(a, .int 32 false false)] .char [pf] =
      some (charSnap (intModel 32 false a) (.var pf)) := rfl

-- spec: core.check.prim types.logical.snapshot
theorem code_snapshot (a : String) :
    ∃ proof, primValue .charCode [] [(a, .char)] (.int 32 false false) [] =
      some (apps (c "PSigma.mk" [1, 0]) [c "Nat", c "u32.fits",
        apps (c "PSigma.fst" [1, 0]) [c "Nat", charRange, .var a], proof]) :=
  ⟨_, rfl⟩

-- spec: text.char core.check.prim
theorem roundtrip (ha : σ a = some (.unsigned 32 n))
    (ok : Holds σ (primBound .charFrom [(a, .int 32 false false)] .char)) (heap : Heap) :
    Contains charTy n ∧ Integer.InRange false 32 n ∧
    prim .charFrom .char [.int 32 false false] [[.int n]] heap = .ok ([.char n], heap) ∧
    prim .charCode (.int 32 false false) [.char] [[.char n]] heap = .ok ([.int n], heap) := by
  have fit := (from_bound ha).mp ok
  refine ⟨(snapshot n).mpr fit, ?_, rfl, Integer.char_code _ _⟩
  simp only [Integer.InRange, Bool.false_eq_true, ↓reduceIte]
  unfold Scalar at fit
  omega

end Reference.Validity.Character
