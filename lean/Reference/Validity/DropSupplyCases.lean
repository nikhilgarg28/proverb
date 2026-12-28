import Reference.Validity.DropMethodCases

/-! A supplied drop on a pair, a variant and two records. Identity 2
denotes Malloc here and 3 the arena. The second field of Table needs
the latter even after ownership of its first field has been returned. -/
namespace Reference.Validity.DropSupplyCases
open DropSupply DropExamples ScopeEnd DropAgreement DropStatus

-- spec: values.drop.contract values.drop.call
def allocator : Contract := ⟨[],[2],true⟩

-- spec: values.drop.contract values.drop.call
def table : Contract := ⟨[],[3],true⟩

-- spec: values.drop.contract values.drop.call
def provider (c : Contract) : Nat → Provider := fun _ => .concrete c

-- spec: values.drop.contract values.drop.call
theorem supplied (v n : Nat) :
    let pair : DropFields.Receiver Nat := .opened (fun _ => v) [.moved,.whole .plain n]
    let name : DropFields.Receiver Nat := .opened (fun _ => v) [.moved,.whole .own n]
    DropPayload.transfer ⟨.supplied,none,0,[],[(.own,v)]⟩ =
      .ok ⟨.matched,[.whole .own v]⟩ ∧
    run invoke (fun _ => allocator) (provider allocator) pair [] = .ok [] ∧
    run invoke (fun _ => allocator) (provider allocator) name [2] = .ok [2] ∧
    WrittenEnd.finish invoke [2] n [] (some allocator) .letGo =
      .ok (.called ⟨.written allocator,n,.moved,[2]⟩) := by
  refine ⟨rfl,?_,?_,rfl⟩
  · rw [ran]
    refine ⟨[.plain n],(DropFields.ordered ..).mp ((FieldCleanup.planned ..).mp ?_),.erase .done⟩
    simp [DropFields.body,FieldCleanup.plan,free,FieldVisits.gather]
  · rw [ran]
    refine ⟨[.own n],(DropFields.ordered ..).mp ((FieldCleanup.planned ..).mp ?_),
      .written rfl .done⟩
    simp [DropFields.body,FieldCleanup.plan,free,FieldVisits.gather]

-- spec: values.drop.contract values.drop.call
theorem missing_arena (v n : Nat) :
    let r : DropFields.Receiver Nat := .opened (fun _ => v) [.moved,.whole .own n]
    ¬ ∃ s, run invoke (fun _ => table) (provider table) r [2] = .ok s := by
  dsimp only
  rintro ⟨s,ok⟩
  obtain ⟨xs,plan,seq⟩ := (ran ..).mp ok
  rw [← DropFields.ordered,← FieldCleanup.planned] at plan
  simp [DropFields.body,FieldCleanup.plan,free,FieldVisits.gather] at plan
  subst xs
  cases seq with
  | written h =>
    have fail : CoreDrop.execute invoke [2] (.concrete .written (some table))
        (.whole .own n) = .error () := rfl
    rw [fail] at h
    cases h

-- spec: values.drop.contract values.drop.call values.drop.derive
theorem exactly_two (v a b : Nat) :
    let fields := [(Duty.own,a),(.own,b)]
    let r := DropFields.Receiver.intact v fields
    let ownType := fun _ : Nat => allocator
    let body := stage invoke ownType (provider allocator) r
    let enter : CoreDrop.Invoke Nat (List Nat) := fun _ _ => body
    CoreDrop.execute enter [2] (.concrete .derived (some allocator)) (.whole .supplied v) =
      .ok ⟨.supplied allocator,v,.moved,[2]⟩ ∧
    ∀ xs, DropFields.Ordered r xs → xs = [.own a,.own b] := by
  dsimp only
  constructor
  · apply (whole ..).mpr
    refine ⟨[.own a,.own b],(DropFields.ordered ..).mp ((FieldCleanup.planned ..).mp ?_),
      .written rfl (.written rfl .done)⟩
    simp [DropFields.body,DropFields.fields,FieldCleanup.plan,free,FieldVisits.gather]
  · intro xs ok
    rw [← DropFields.ordered,← FieldCleanup.planned] at ok
    simpa [DropFields.body,DropFields.fields,FieldCleanup.plan,free,FieldVisits.gather,eq_comm]
      using ok

-- spec: values.drop.contract values.drop.param
theorem vector (v : Nat) (allocatorArg : Option Contract) :
    let ps : List DropHeader.Parameter := [⟨⟨true,.unitResult⟩,[]⟩,⟨⟨true,.unrestricted⟩,[]⟩]
    let method := DropInstance.select ps allocator [none,allocatorArg]
    method = none ∧ WrittenEnd.finish invoke [] v [v] method .takeApart = .ok (.apart [v] []) ∧
      DropInstance.select ps allocator [some CoreDrop.empty,allocatorArg] = some allocator :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.DropSupplyCases
