import Reference.Validity.DropMember
import Reference.Validity.DropCases

/-! Class projections of the parameter and associated member fixtures.
A ticket has no dictionary. A plain number has the default dictionary.
The older allocator fixtures also illustrate boundaries that have
changed since their diagnostics were chosen. -/
namespace Reference.Validity.MemberCases
open DropExamples DropMember DropUse DropStatus

-- spec: types.param.discard gen.assoc.discard
def marked : DropBound.Bound := ⟨true,.unrestricted⟩

-- spec: types.param.discard gen.assoc.discard
def plain : DropBound.Bound := ⟨false,.unrestricted⟩

-- spec: gen.assoc.discard
def key : Decl := ⟨[],true,plain⟩

-- spec: gen.assoc.discard
def item : Decl := ⟨[],false,marked⟩

-- spec: gen.assoc.discard
def other : Decl := ⟨[],false,plain⟩

-- spec: gen.assoc.discard
def ticket : Output := ⟨false,none⟩

-- spec: gen.assoc.discard
def number : Output := ⟨true,some CoreDrop.empty⟩

-- spec: gen.assoc.discard
theorem copied :
    (DropMember.stage number).check key = .ok number ∧
    number.copy = true ∧ classify number.method = .discard ∧
    (DropMember.stage ⟨false,some CoreDrop.empty⟩).check key = .error (.inr ()) :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: gen.assoc.discard
theorem family :
    (DropMember.stage number).check key = .ok number ∧
    (DropMember.stage ticket).check item = .ok ticket ∧
    (DropMember.stage ⟨false,some CoreDrop.empty⟩).check other =
      .ok ⟨false,some CoreDrop.empty⟩ ∧
    declare {item with needCopy := true} = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: gen.assoc.discard
theorem mint (id : Nat) :
    (DropMember.stage ticket).check item = .ok ticket ∧
    (pipeline invoke [] id 1 item.bound (.transfer (.call 0))).check none =
      .ok (.sent (.call 0) id []) ∧
    LinearHome.destruct EmptyTicket.visible (.whole (EmptyTicket.ticket id)) =
      .ok (.opened ⟨none,[]⟩) := ⟨rfl,rfl,rfl⟩

-- spec: gen.assoc.discard
theorem slot {T : Type} (ctx : T) :
    inContext ticket (item,ctx) = .ok (ticket,ctx) ∧
    inContext ticket (other,ctx) = .error (.inr ()) ∧
    declare {item with binders := [.logical 1]} =
      .ok {item with binders := [.logical 1]} ∧
    declare {item with binders := [.typeArg 1]} = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: gen.assoc.discard
theorem undeclared :
    (DropMember.stage ticket).check other = .error (.inr ()) ∧
    (DropMember.stage ⟨false,some arena⟩).check other = .error (.inr ()) :=
  ⟨rfl,rfl⟩

-- spec: gen.assoc.discard types.param.discard
theorem abandon (id : Nat) (a : Option Contract) (site : Site) :
    ¬ ∃ out, (pipeline invoke [] id 1 marked (.lose site)).check a = .ok out := by
  rintro ⟨o,h⟩
  obtain ⟨_,e,_⟩ := (must_transfer ..).mp h
  cases e

-- spec: types.param.discard
theorem pop (id : Nat) :
    (pipeline invoke [] id 1 marked (.transfer .result)).check none =
      .ok (.sent .result id []) ∧
    (pipeline invoke [] id 1 marked (.transfer (.call 0))).check none =
      .ok (.sent (.call 0) id []) ∧
    LinearHome.destruct EmptyTicket.visible (.whole (EmptyTicket.ticket id)) =
      .ok (.opened ⟨none,[]⟩) := ⟨rfl,rfl,rfl⟩

-- spec: types.param.discard
theorem clear (id : Nat) (a : Option Contract) :
    (∃ o, (pipeline invoke [] id 1 plain (.lose .exit)).check a = .ok o) ↔
      classify a = .discard := by
  unfold plain
  rw [default_call]
  exact ⟨And.left,fun h => ⟨h,[],⟨by simp [covers,CoreDrop.empty],rfl⟩⟩⟩

-- spec: types.param.discard
theorem maybe (id : Nat) :
    DropBound.admit plain none = .error () ∧
    DropBound.admit marked none = .ok none ∧
    FieldCleanup.plan (.opened .linear none (fun _ => id) [.whole .linear id]) = none :=
  ⟨rfl,rfl,(DropGeneric.nested_result id 1 none .linear (by decide) [] [] _).2⟩

-- spec: types.param.discard values.drop.param
theorem vector (id : Nat) (allocator : Option Contract) :
    DropBound.admit plain none = .error () ∧
    DropBound.admit plain (some arena) = .error () ∧
    DropBound.admit plain (some CoreDrop.empty) = .ok (some CoreDrop.empty) ∧
    DropBound.admit marked none = .ok none ∧
    DropInstance.select [DropCases.unitParam,DropCases.relaxed] arena [none,allocator] = none ∧
    WrittenEnd.finish invoke [2] id [id] none .letGo = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: gen.assoc.discard types.param.discard values.drop.param
theorem conditional (id : Nat) :
    let b : DropBound.Bound := ⟨true,.method⟩
    let out : Output := ⟨false,some arena⟩
    (DropMember.stage out).check {item with bound := b} = .ok out ∧
    (pipeline invoke [2] id 1 b (.lose .overwrite)).check out.method =
      .ok (.ended .overwrite ⟨.dictionary 1 arena,id,.moved,[2]⟩) ∧
    (pipeline invoke [] id 1 b (.lose .overwrite)).check out.method = .error (.inr ()) :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.MemberCases
