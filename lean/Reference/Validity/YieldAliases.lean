import Reference.Validity.YieldExamples

/-! The return-site variants use one underlying parent and
fresh names for the active loans. Mode weakening in the result
never weakens an existing reservation. -/
namespace Reference.Validity.YieldAliases
open YieldExamples YieldReturn YieldColumns YieldBind
open YieldBase

-- spec: fn.accessor.one core.check.accessor-def
def pair (x y : SepPath.Place) := [Piece.place x,.place y]

-- spec: fn.accessor.one core.check.accessor-def
def both : Layout := [some .exclusive,some .exclusive]

-- spec: fn.accessor.one core.check.accessor-def
def reads : Layout := [some .shared,some .shared]

-- spec: fn.accessor.one core.check.accessor-def
def made (x y : SepPath.Place) : View := ⟨[(.exclusive,x),(.exclusive,y)],[]⟩

-- spec: fn.accessor.one core.check.accessor-def
def first := atName 1

-- spec: fn.accessor.one core.check.accessor-def
def second := atName 2

-- spec: fn.accessor.one core.check.accessor-def
def child (name i : Nat) : SepPath.Place := ⟨name,[.field i]⟩

-- spec: fn.accessor.one core.check.accessor-def
def heldA := reserve parent 1 .exclusive a

-- spec: fn.accessor.one core.check.accessor-def values.place.tuple
theorem split : (stage parent both).check (pair a b) = .ok (made a b) := by rfl

-- spec: fn.accessor.one core.check.accessor-def values.place.tuple
theorem same : (stage parent both).check (pair a a) = .error (.inr ()) := by rfl

-- spec: fn.accessor.one core.check.accessor-def core.check.hold values.alias.exclusive
theorem two_names :
    (stage (reserve parent 1 .exclusive ⟨0,[.field 0,.field 0]⟩) both).check
      (pair first b) = .ok (made first b) ∧
    (stage (reserve (reserve parent 1 .exclusive ⟨0,[.field 0,.field 0]⟩)
      2 .exclusive ⟨0,[.field 0,.field 1]⟩) both).check
      (pair second first) = .ok (made second first) ∧
    (stage heldA both).check (pair (child 1 0) (child 1 1)) =
      .ok (made (child 1 0) (child 1 1)) := by exact ⟨rfl,rfl,rfl⟩

-- spec: fn.accessor.one core.check.accessor-def core.check.hold values.alias.exclusive
theorem shared_pair :
    (stage (reserve shared 1 .shared a) reads).check (pair first a) =
      .ok ⟨[(.shared,first),(.shared,a)],[]⟩ := by rfl

-- spec: fn.accessor.one core.check.accessor-def core.check.hold values.alias.exclusive
theorem bypass :
    (stage heldA both).check (pair (child 1 0) ⟨0,[.field 0,.field 1]⟩) =
      .error (.inr ()) := by rfl

-- spec: fn.accessor.one core.check.accessor-def core.check.hold values.alias.exclusive
theorem alias_parent :
    (stage heldA both).check (pair first a) = .error (.inr ()) := by rfl

-- spec: fn.accessor.one core.check.accessor-def core.check.hold values.alias.exclusive
theorem downgraded :
    (stage heldA reads).check (pair first a) = .error (.inr ()) := by rfl

-- spec: fn.accessor.one core.check.accessor-def core.check.hold values.alias.exclusive
theorem shared_write :
    (stage (reserve parent 1 .shared a) [some .shared,some .exclusive]).check
      (pair first a) = .error (.inr ()) := by rfl

-- spec: fn.accessor.one core.check.accessor-def
def fresh : Nat → Option Loan
  | 1 | 2 => some .exclusive
  | _ => none

-- spec: fn.accessor.one core.check.accessor-def
def inner (s : Scope) := invoke s fresh [(.exclusive,atName 0)]

-- spec: fn.accessor.one core.check.accessor-def core.check.hold core.check.accessor
theorem call_parent :
    (stage (inner parent) both).check (pair first a) = .error (.inr ()) := by rfl

-- spec: fn.accessor.one core.check.accessor-def core.check.accessor.pass fn.accessor.origin
theorem forward :
    (stage (inner parent) both).check (pair first second) =
      .ok (made first second) := by rfl

-- spec: fn.accessor.one core.check.accessor-def core.check.accessor.pass fn.accessor.origin
theorem forwarded_local :
    (stage (inner (scope (.local 0))) both).check (pair first second) =
      .error (.inl (.inr ())) := by rfl

-- spec: fn.accessor.one core.check.accessor-def
theorem wrong_shape :
    (stage parent both).check [.place a,.value 2] = .error (.inl (.inl (.inl ()))) ∧
    (stage parent both).check [.place a] = .error (.inl (.inl (.inl ()))) :=
  ⟨rfl,rfl⟩

-- spec: fn.accessor.one core.check.accessor-def
theorem adjacency :
    (stage parent both).check
      (pair ⟨0,[.range 0 2]⟩ ⟨0,[.range 2 4]⟩) =
      .ok (made ⟨0,[.range 0 2]⟩ ⟨0,[.range 2 4]⟩) := by rfl

end Reference.Validity.YieldAliases
