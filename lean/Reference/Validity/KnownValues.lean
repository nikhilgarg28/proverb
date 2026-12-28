import Reference.Validity.KnownIdentity
import Reference.Validity.DeriveDecisionCases
import Reference.Validity.DecidableCases

/-! Relate evaluation of comparisons to typed implementations. A
component without a reduction can occur in a query, but the full
evaluation theorem needs reductions for every compared component. -/
namespace Reference.Validity.KnownValues
open KnownIdentity DerivedRelation DecidableMember DecidableLibrary
open DecidableDerive (same)

variable {ι : Type} {A : ι → Type} {root c : Shape ι}

-- spec: logic.decide.known gen.derive.decidable-eq
def query (field : ∀ i, A i → A i → Query) :
    {shape : Shape ι} → Value A root shape → Value A root shape → Query
  | _,.unit,.unit => .empty
  | _,.field (i := i) x,.field y => field i x y
  | _,.pair l r,.pair a b => .pair (query field l a) (query field r b)
  | _,.left x,.left y => .constructor .derived 0 0 0 (query field x y)
  | _,.right x,.right y => .constructor .derived 0 1 1 (query field x y)
  | _,.left _,.right _ => .constructor .derived 0 0 1 .empty
  | _,.right _,.left _ => .constructor .derived 0 1 0 .empty
  | _,.roll x,.roll y => query field x y

-- spec: logic.decide.known gen.derive.decidable-eq
theorem derived (field : ∀ i, A i → A i → Query) (methods : ∀ i, Entry (A i))
    (known : ∀ i x y, reduce (field i x y) = .bit ((methods i).same x y))
    (x y : Value A root c) : reduce (query field x y) = .bit (same methods x y) := by
  induction x with
  | unit => cases y; rfl
  | field => cases y; exact known _ _ _
  | pair _ _ l r =>
    cases y with
    | pair a b => rw [query,reduce,l a,r b]; rfl
  | left _ ih => cases y <;> first | rfl | exact ih _
  | right _ ih => cases y <;> first | rfl | exact ih _
  | roll _ ih => cases y; exact ih _

-- spec: logic.decide.known gen.std.decidable-eq
def listQuery : List Nat → List Nat → Query
  | [],[] => .constructor .library 0 0 0 .empty
  | [],_ :: _ => .constructor .library 0 0 1 .empty
  | _ :: _,[] => .constructor .library 0 1 0 .empty
  | x :: xs,y :: ys =>
    .constructor .library 0 1 1 (.pair (.number x y) (listQuery xs ys))

-- spec: logic.decide.known gen.std.decidable-eq
theorem lists (xs ys : List Nat) :
    reduce (listQuery xs ys) = .bit ((list natural).same xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have agree : decide ((x : Int) = y) = natural.same x y :=
        Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans
          (Int.ofNat_inj.trans (natural.decides x y).symm))
      change combine (.bit (decide ((x : Int) = y))) (reduce (listQuery xs ys)) = _
      rw [ih ys,agree]
      rfl

-- spec: logic.decide.known
theorem colors :
    reduce (.constructor .derived 0 0 0 .empty) = .bit true ∧
    reduce (listQuery [1] [2]) = .bit false := ⟨rfl,rfl⟩

-- spec: logic.decide.known gen.std.decidable-eq
theorem tuples :
    reduce (.constructor .library 0 0 0
      (.pair (.number 1 1) (.pair (.boolean true true) (.number 2 2)))) = .bit true ∧
    reduce (.constructor .library 0 0 0 (.pair (.number 1 1) (.number 2 3))) = .bit false :=
  ⟨rfl,rfl⟩

-- spec: logic.decide.known
theorem written (l r key : Nat) (fields : Query) :
    reduce (.constructor .written key l r fields) = .call key := rfl

-- spec: logic.decide.known
theorem opaque_field (key : Nat) :
    reduce (.constructor .derived 0 1 1
      (.pair (.number 7 7) (.constructor .written key 0 1 .empty))) =
      .pair (.bit true) (.call key) ∧
    reduce (.constructor .derived 0 1 0 (.unknown key)) = .bit false := ⟨rfl,rfl⟩

-- spec: logic.decide.known gen.std.decidable-eq
theorem unequal : reduce (.constructor .library 0 0 0
    (.pair (.number 1 1) (.number 2 3))) ≠ .bit true := by
  rw [tuples.2]
  intro h; cases h

end Reference.Validity.KnownValues
