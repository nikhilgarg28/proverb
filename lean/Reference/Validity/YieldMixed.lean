import Reference.Validity.YieldAliases

/-! Cases from RFC 0135 at the result-shape, ownership and loan
boundaries. In particular the RFC explicitly changes the old
logical-beside-place rejection to an acceptance. -/
namespace Reference.Validity.YieldMixed
open YieldBase YieldColumns YieldExamples YieldReturn
open YieldAliases

-- spec: fn.accessor.one fn.accessor.mixed
def ticket : List Piece := [.place a,.value 7]

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
theorem mixed :
    (stage parent [some .exclusive,none]).check ticket =
      .ok ⟨[(.exclusive,a)],[7]⟩ ∧
    (YieldConsumer.stage (· ≠ 7) ticket).check (.bind 2 (some .exclusive)) =
      .ok (.bindings [.alias .exclusive a,.owned 7]) :=
  ⟨rfl,rfl⟩

-- spec: fn.accessor.one fn.accessor.mixed
def taken : Scope := {parent with rights := ⟨[0],fun _ => [0]⟩}

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed core.check.return
theorem from_parent :
    (stage taken [some .exclusive,none]).check ticket = .error (.inl (.inl (.inr ()))) ∧
    (YieldNames.resolve taken.names [some .exclusive,none]).check ticket =
      .ok ⟨[(.exclusive,a)],[7]⟩ :=
  ⟨rfl,rfl⟩

-- spec: fn.accessor.one fn.accessor.mixed
theorem logical :
    (stage shared [none,some .shared]).check [.value 0,.place a] =
      .ok ⟨[(.shared,a)],[0]⟩ := by rfl

-- spec: fn.accessor.one fn.accessor.mixed
theorem proof :
    (stage shared [some .shared,none]).check [.place a,.value 1] =
      .ok ⟨[(.shared,a)],[1]⟩ ∧
    (YieldConsumer.stage (· ≠ 7) [.place a,.value 1]).check (.bind 2 none) =
      .ok (.bindings [.read a,.owned 1]) :=
  ⟨rfl,rfl⟩

-- spec: fn.accessor.one fn.accessor.mixed
theorem gives :
    (stage shared reads).check (pair a b) =
      .ok ⟨[(.shared,a),(.shared,b)],[]⟩ := by rfl

-- spec: fn.accessor.one fn.accessor.mixed
theorem whole :
    (YieldConsumer.stage (· ≠ 7) [.place a,.value 1]).check .keepWhole =
      .error () := by rfl

-- spec: fn.accessor.one fn.accessor.mixed
theorem lost :
    (YieldConsumer.stage (· ≠ 7) ticket).check (.project 0) = .error () := by rfl

-- spec: fn.accessor.one fn.accessor.mixed
theorem selected :
    (YieldConsumer.stage (· ≠ 7) [.place a,.value 1]).check (.project 0) =
      .ok (.selected (.place a) [1]) := by rfl

-- spec: fn.accessor.one core.check.accessor-def core.check.hold values.alias.exclusive
theorem parent_blocked :
    (stage (YieldBind.reserve parent 1 .exclusive (atName 0)) [some .exclusive]).check
      [.place a] = .error (.inr ()) := by rfl

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem order :
    (YieldOrder.schedule parent both [.apart,.origin]).check (pair a b) = .ok (made a b) ∧
    (YieldOrder.schedule (scope (.local 0)) both [.apart,.origin]).check (pair a a) =
      .error (.inr .apart) ∧
    (YieldOrder.schedule (scope (.local 0)) both [.origin,.apart]).check (pair a a) =
      .error (.inr .origin) := by exact ⟨rfl,rfl,rfl⟩

end Reference.Validity.YieldMixed
