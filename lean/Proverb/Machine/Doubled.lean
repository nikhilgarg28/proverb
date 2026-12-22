/-
Constructive halves for an exclusive stake. The two components are
claims about the same memory. Both books must hold of the same view.
No decider for a cell's ghost fields, or for stakes, is needed.

The two sides are private bookkeeping for a HALF grant. A full grant
carries both. Only an exclusive stake may rely on the argument in
`whole` to recover both sides from two grants with equal slots.
This is an alternative to the rational model's classical slot comparison.
-/
import Proverb.Machine.Corp

namespace Proverb.Machine.Doubled

open Charter
variable {R : Type _} [Charter R] {Vs : Values} {F : Family} {t : Nat}

local instance pair : Charter (Bool → R) where
  join x y := fun b => join (x b) (y b)
  valid x := ∀ b, valid (x b)
  empty := fun _ => empty
  comm x y := funext fun b => comm (x b) (y b)
  assoc x y z := funext fun b => assoc (x b) (y b) (z b)
  unit x := funext fun b => unit (x b)
  valid_part x y h b := valid_part (x b) (y b) (h b)
  valid_empty _ := valid_empty

def family (F : Family) : Family where
  S t := Bool → F.S t
  ch _ := pair

def both (x : R) : Bool → R := fun _ => x
def half (x : R) (side : Bool) : Bool → R := fun i => if i = side then x else empty

def lift (C : Corp Vs F t) : Corp Vs (family F) t where
  books v x := ∀ b, C.books v (x b)
  born a n al := both (C.born a n al)
  books_empty _ := C.books_empty
  books_valid v x h b := C.books_valid v (x b) (h b)
  books_drop v x y h b := C.books_drop v (x b) (y b) (h b)
  born_ok v x i n al h e b := C.born_ok v (x b) i n al (h b) e
  retire_ok v x i n al h b := C.retire_ok v (x b) i n al (h b)
  born_live v x i n al h := C.born_live v (x false) i n al (h false)

theorem halves (x : R) (b : Bool) :
    join (half x b) (half x (!b)) = both x := by
  funext i
  change join (half x b i) (half x (!b) i) = x
  cases i <;> cases b <;> simp [half, unit_left, unit]

/-- A framed read can use the original rule on the selected side. -/
theorem read (C : Corp Vs F t) (v : View Vs) (x : F.S t)
    (b : Bool) (rest : Bool → F.S t)
    (h : (lift C).books v (join (half x b) rest)) :
    C.books v (join x (rest b)) := by
  have e : half x b b = x := by simp [half]
  exact e ▸ (show C.books v (join (half x b b) (rest b)) from h b)

/-- Recombination uses validity, not an assumption that callers passed
    complementary sides. -/
theorem whole (x : R) (b c : Bool) (excl : ¬ valid (join x x))
    (h : valid (join (half x b) (half x c))) :
    join (half x b) (half x c) = both x := by
  by_cases e : b = c
  · subst c
    have k : valid (join (half x b b) (half x b b)) := h b
    simp [half] at k
    exact False.elim (excl k)
  · have : c = !b := by cases b <;> cases c <;> simp_all
    rw [this, halves]

/-- The actual exchange needs only the equality of the slots (so both
    stakes are x). Validity follows inside the exchange, without exposing
    a validity oracle to the caller. -/
theorem recombine (C : Corp Vs F t) (v : View Vs) (x : F.S t)
    (b c : Bool) (excl : ¬ valid (join x x)) (rest : Bool → F.S t)
    (h : (lift C).books v (join (join (half x b) (half x c)) rest)) :
    (lift C).books v (join (both x) rest) := by
  have hv := (lift C).books_valid v _ h
  have eq := whole x b c excl (valid_part _ rest hv)
  exact Eq.mp (congrArg (fun z : Bool → F.S t => (lift C).books v (join z rest)) eq) h

/-- A single memory transition must preserve both books. The same
    frame-preserving rule applies separately to each side. -/
theorem update (C : Corp Vs F t) (v w : View Vs) (x y : F.S t)
    (step : ∀ r, C.books v (join x r) → C.books w (join y r))
    (rest : Bool → F.S t) (h : (lift C).books v (join (both x) rest)) :
    (lift C).books w (join (both y) rest) := fun b => step (rest b) (h b)

end Proverb.Machine.Doubled
