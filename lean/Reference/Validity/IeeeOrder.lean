import Reference.Validity.LogicalComparison

/-! Comparison of encoded IEEE values. The non-sign bits of a non-NaN
encoding are its magnitude in increasing order, including infinity.
The sign remains present on zero. The signed rank below is an ordering
key, not the numerical value of the float. -/
namespace Reference.Validity.IeeeOrder
open Reference.Validity.Equivalence EquivalenceLibrary LogicalComparison OrderRelation

-- spec: types.float.model gen.std.logical
abbrev Value := Option (Bool × Nat)

-- spec: types.float.model gen.std.logical
def rank : Value → Int
  | none => 0
  | some (neg,m) => if neg then -(m : Int) else (m : Int)

-- spec: types.float.model gen.std.logical logic.eq.equiv
def eq (x y : Value) : Prop := x ≠ none ∧ y ≠ none ∧ rank x = rank y

-- spec: types.float.model gen.std.logical logic.eq.equiv
def le (x y : Value) : Prop := x ≠ none ∧ y ≠ none ∧ rank x ≤ rank y

-- spec: types.float.model gen.std.logical logic.eq.equiv
theorem weak : Weak eq le where
  symm _ _ h := ⟨h.2.1,h.1,h.2.2.symm⟩
  trans _ _ _ h k := ⟨h.1,k.2.1,h.2.2.trans k.2.2⟩
  transitive _ _ _ h k := ⟨h.1,k.2.1,Int.le_trans h.2.2 k.2.2⟩
  tie x y := by
    simp only [le,eq]
    grind

-- spec: types.float.model gen.std.logical
theorem partial_only : ¬ EquivLaws eq ∧ ¬ ModelOrder.Total eq le :=
  ⟨fun h => (h.refl none).1 rfl,fun h => (h.reflexive none).1 rfl⟩

-- spec: types.float.model logic.eq.equiv
theorem zeros :
    let x : Value := some (false,0)
    let y : Value := some (true,0)
    x ≠ y ∧ eq x y ∧ le x y ∧ le y x := by
  simp [eq,le,rank]

-- spec: types.float.model
abbrev Bits (p : Precision) := Fin (2^p.width)

-- spec: types.float.model
def decode (p : Precision) (x : Bits p) : Value :=
  let sign := 2^(p.width-1)
  let m := x.val % sign
  if m ≤ sign - 2^p.fraction then some (decide (sign ≤ x.val),m) else none

-- spec: types.float.model
theorem nan (p : Precision) (x : Bits p) :
    decode p x = none ↔ 2^(p.width-1) - 2^p.fraction < x.val % 2^(p.width-1) := by
  simp [decode]

-- spec: types.float.model
theorem magnitude (s x : Nat) (hx : x < 2*s) :
    x % s = if s ≤ x then x - s else x := by
  split
  · rename_i h
    rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

-- spec: types.float.model
theorem signed (s x y : Nat) (hx : x < 2*s) (hy : y < 2*s) :
    rank (some (decide (s ≤ x),x % s)) = rank (some (decide (s ≤ y),y % s)) ↔
      x = y ∨ (x % s = 0 ∧ y % s = 0) := by
  rw [magnitude s x hx,magnitude s y hy]
  by_cases a : s ≤ x <;> by_cases b : s ≤ y <;> simp [rank,a,b] <;> omega

-- spec: types.float.model gen.std.logical gen.std.exact-equiv
theorem bits (p : Precision) (x y : Bits p) :
    eq (decode p x) (decode p y) ↔ (ieee p).rel x y := by
  let s := 2^(p.width-1)
  have bound : 2^p.width = 2*s := by cases p <;> rfl
  have hx : x.val < 2*s := bound ▸ x.isLt
  have hy : y.val < 2*s := bound ▸ y.isLt
  have same : x = y ↔ x.val = y.val := Fin.ext_iff
  by_cases a : x.val % s ≤ s - 2^p.fraction <;>
    by_cases b : y.val % s ≤ s - 2^p.fraction <;>
    simp [decode,eq,ieee,← show s = 2^(p.width-1) from rfl,a,b,signed s _ _ hx hy,same]

-- spec: types.float.model logic.eq.equiv gen.std.logical
def truth (op : Op) (x y : Value) : Prop :=
  ∃ t, resolve (.order weak) x y op = .ok t ∧ holds t

-- spec: types.float.model logic.eq.equiv gen.std.logical
theorem operators (x y : Value) :
    (truth .equiv x y ↔ eq x y) ∧ (truth .different x y ↔ ¬ eq x y) ∧
    (truth .le x y ↔ le x y) ∧ (truth .ge x y ↔ le y x) ∧
    (truth .lt x y ↔ x ≠ none ∧ y ≠ none ∧ rank x < rank y) ∧
    (truth .gt x y ↔ x ≠ none ∧ y ≠ none ∧ rank y < rank x) := by
  simp [truth,resolve,Evidence.equality,Evidence.ordering,holds,eq,le]
  grind

-- spec: types.float.model logic.eq.equiv
theorem unordered (x : Value) :
    ¬ truth .equiv none x ∧ ¬ truth .le none x ∧ ¬ truth .lt none x ∧
    ¬ truth .ge none x ∧ ¬ truth .gt none x ∧ truth .different none none := by
  simp [truth,resolve,Evidence.equality,Evidence.ordering,holds,le,eq]

-- spec: types.float.model logic.eq.equiv
theorem identified (x y : Value) (a : ¬ truth .equiv x x) (b : ¬ truth .equiv y y) :
    x = y := by
  rw [(operators ..).1] at a b
  simp [eq] at a b
  exact a.trans b.symm

-- spec: types.float.model logic.eq.equiv
theorem signed_zeros :
    let neg := decode .binary64 0x8000000000000000
    let pos := decode .binary64 0
    truth .equiv neg pos ∧ ¬ holds (.identity neg pos) := by
  intro neg pos
  rw [(operators ..).1]
  exact ⟨weak.symm _ _ zeros.2.1,fun h => zeros.1 (Eq.symm h)⟩

-- spec: types.float.model gen.std.logical
theorem encoded {A : Type} (p : Precision) (encode : A → Bits p) :
    Weak (fun a b => (ieee p).rel (encode a) (encode b))
      (fun a b => le (decode p (encode a)) (decode p (encode b))) :=
  pull_weak (fun x => decode p (encode x)) weak (fun _ _ => (bits ..).symm)

end Reference.Validity.IeeeOrder
