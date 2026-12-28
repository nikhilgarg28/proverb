import Reference.Validity.RestRelease

/-! Public type judgments for the concrete cuts. The unrestricted instance represents an arbitrary already typed value. There is no Copy or Discard premise. -/
namespace Reference.Validity.RestTypes
open RestFrame RestLaw

variable {V : Type}

-- spec: fn.accessor.restore
def test (p : List V → Bool) (xs : List V) : Except Unit Unit :=
  if p xs then .ok () else .error ()

-- spec: fn.accessor.restore
theorem tested (p : List V → Bool) (xs : List V) (u : Unit) :
    test p xs = .ok u ↔ p xs = true := by
  cases u; simp [test]

-- spec: fn.accessor.restore
def require (p : List V → Bool) : Types V :=
  Stage.ofDecision (test p) (fun xs _ => p xs = true) (tested p)

-- spec: fn.accessor.restore
def any (V : Type) : Types V := require (fun _ => true)

-- spec: fn.accessor.restore
theorem unrestricted (c : Cut V) (xs : Store V) :
    Allowed (any V) c xs ↔ Fits c.parts xs :=
  ⟨And.left,fun h => ⟨h,rfl⟩⟩

-- spec: fn.accessor.restore
def mutablePart (a : Address) (v : V) : Part V := ⟨a,some .exclusive,v⟩

-- spec: fn.accessor.restore
def savedPart (a : Address) (v : V) : Part V := ⟨a,none,v⟩

-- spec: fn.accessor.restore
def sharedPart (a : Address) (v : V) : Part V := ⟨a,some .shared,v⟩

-- spec: fn.accessor.restore
theorem mutable_eq {v : V} (h : Fits (mutablePart a v :: ps) xs) :
    ∃ y ys, xs = (a,y) :: ys ∧ Fits ps ys := by
  cases h with
  | fixed no => exact (no rfl).elim
  | write _ f => exact ⟨_,_,rfl,f⟩

-- spec: fn.accessor.restore
theorem retained_eq {v : V} (h : Fits (savedPart a v :: ps) xs) :
    ∃ ys, xs = (a,v) :: ys ∧ Fits ps ys := by
  cases h with
  | fixed _ f => exact ⟨_,rfl,f⟩
  | write x => cases x

-- spec: fn.accessor.restore
theorem shared_eq {v : V} (h : Fits (sharedPart a v :: ps) xs) :
    ∃ ys, xs = (a,v) :: ys ∧ Fits ps ys := by
  cases h with
  | fixed _ f => exact ⟨_,rfl,f⟩
  | write x => cases x

-- spec: fn.accessor.restore
theorem two {x y : V} (h : Fits [mutablePart a x,mutablePart b y] xs) :
    ∃ u v, xs = [(a,u),(b,v)] := by
  obtain ⟨_,_,rfl,f⟩ := mutable_eq h
  obtain ⟨_,_,rfl,done⟩ := mutable_eq f
  cases done
  exact ⟨_,_,rfl⟩

end Reference.Validity.RestTypes
