import Proverb.Ledger
import Reference.Validity.Stage

/-! Separate the four combination laws from the fifth obligation.
Agreement with the all-assets invariant forces the fifth even before
a single share is issued. This proof works without a decision procedure
for validity. -/
namespace Reference.Validity.StakeEmpty
open Proverb Proverb.Charter

variable {R : Type}

-- spec: perm.charter perm.charter.empty
structure Algebra (R : Type) where
  join : R → R → R
  valid : R → Prop
  empty : R
  comm : ∀ a b, join a b = join b a
  assoc : ∀ a b c, join (join a b) c = join a (join b c)
  unit : ∀ a, join a empty = a
  part : ∀ a b, valid (join a b) → valid a

variable (alg : Algebra R)

-- spec: perm.charter perm.charter.empty
abbrev complete (proof : alg.valid alg.empty) : Charter R :=
  ⟨alg.join,alg.valid,alg.empty,alg.comm,alg.assoc,alg.unit,alg.part,proof⟩

-- spec: perm.charter perm.charter.empty
def forget (c : Charter R) : Algebra R :=
  ⟨c.join,c.valid,c.empty,c.comm,c.assoc,c.unit,c.valid_part⟩

-- spec: perm.charter perm.charter.empty
theorem extends_iff : (∃ c : Charter R, forget c = alg) ↔ alg.valid alg.empty := by
  constructor
  · rintro ⟨c,rfl⟩; exact c.valid_empty
  · exact fun h => ⟨complete alg h,rfl⟩

-- spec: perm.charter perm.charter.empty
theorem unique (c d : Charter R) (eq : forget c = forget d) : c = d := by
  cases c; cases d; cases eq; rfl

-- spec: perm.charter.empty
theorem inhabited : alg.valid alg.empty ↔ ∃ v, alg.valid v := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨v,h⟩
    apply alg.part _ v
    rw [alg.comm,alg.unit]
    exact h

-- spec: perm.charter.empty perm.invariant
def nullary (p : Prop) : Algebra Unit where
  join := fun _ _ => ()
  valid := fun _ => p
  empty := ()
  comm := fun _ _ => rfl
  assoc := fun _ _ _ => rfl
  unit := fun _ => rfl
  part := fun _ _ h => h

-- spec: perm.charter.empty perm.invariant
theorem trivial_charter :
    ∃ c : Charter Unit, forget c = nullary True ∧ @Inv Unit c (fun _ => []) :=
  ⟨complete _ (show (nullary True).valid () from trivial),rfl,fun _ => trivial⟩

-- spec: perm.charter.empty perm.invariant
theorem impossible : ¬ ∃ c : Charter Unit, forget c = nullary False :=
  fun h => (extends_iff _).mp h

variable [Charter R]

-- spec: perm.charter.empty perm.invariant
theorem base : Inv (fun _ => ([] : List R)) := inv_initial

-- spec: perm.charter.empty perm.invariant
theorem every_asset (l : Ledger R) (validLedger : Inv l) (k : Nat) :
    valid (sum (l k)) ∧ (l k = [] → sum (l k) = (empty : R)) :=
  ⟨validLedger k,fun gone => by rw [gone]; rfl⟩

-- spec: perm.charter.empty
theorem identity (v : R) : join v empty = v ∧ join empty v = v :=
  ⟨unit _,(comm ..).trans (unit _)⟩

-- spec: perm.charter.empty perm.invariant
theorem neutral (xs ys : List R) :
    sum (xs ++ empty :: ys) = sum (xs ++ ys) := by
  induction xs with
  | nil => exact (identity (sum ys)).2
  | cons a _ ih => exact congrArg (join a) ih

-- spec: perm.charter.empty perm.invariant
theorem singleton (v : R) : valid (sum [v]) ↔ valid v := by
  simp [sum,unit]

-- spec: perm.charter.empty perm.invariant
theorem proper_part (xs ys : List R) :
    valid (sum (xs ++ ys)) → valid (sum xs) := by
  have eq : sum (xs ++ ys) = join (sum xs) (sum ys) := by
    induction xs with
    | nil => exact (identity _).2.symm
    | cons x xs ih => rw [List.cons_append,sum,ih,sum,assoc]
  rw [eq]
  exact valid_part _ _

end Reference.Validity.StakeEmpty
