import Reference.Validity.BundleAgreement
import Reference.Validity.BundleCases
import Reference.Validity.RestConnect

/-! One parent for a split, a split returned through another split, and a mixed result. The third slot of a complete frame can be a retained field. The owned ticket has no slot in that frame. -/
namespace Reference.Validity.BundleGroups
open BundleCall BundleExtent BundleLower RestFrame RestChecks RestTypes
open YieldExamples (a b atName)
open RestCases (pair two update)

-- spec: values.alias.tuple elab.accessor-extent
def aliasSite : Site := ⟨3,[2,1],some 0⟩

-- spec: values.alias.tuple elab.accessor-extent
def parent (ps : List (Part Nat)) : RestAccess.Held Nat :=
  ⟨any Nat,free ps,safe _ _,[(.exclusive,atName 0)],[]⟩

-- spec: values.alias.tuple elab.accessor-extent
def split : Group Nat :=
  ⟨5,parent (pairParts 0 0),.empty,trivial,fun _ => update 10 20,[],[],fun _ => ⟨id,id,id⟩⟩

-- spec: values.alias.tuple elab.accessor-extent
def parts := YieldAliases.pair a b

-- spec: values.place.tuple values.alias.tuple elab.accessor-extent
theorem tuple :
    (BundlePattern.stage 5 .exclusive 2).check parts =
      .ok [.alias 5 .exclusive a,.alias 5 .exclusive b] ∧
    (BundleCall.stage split (.block 0)).check [.usePart 0,.other] = .ok (.live split) ∧
    (BundleCall.stage split (.block 0)).check [.usePart 0,.usePart 1,.endOf (.block 0)] =
      .ok (.ended (pair 10 20) [] []) := ⟨rfl,rfl,rfl⟩

-- spec: values.place.tuple values.alias.tuple elab.accessor-extent
theorem overlap :
    (RestDefinition.stage
      ⟨YieldExamples.parent,YieldAliases.both,whereAt,any Nat,two 0 0⟩
        (.isTrue (safe _ _))).check (YieldAliases.pair a a) =
      .error (.inl (.inr ())) := RestConnect.overlap _

-- spec: values.alias.tuple elab.accessor-extent
def outer : Group Nat :=
  ⟨6,parent [mutablePart (addr 0) 0,mutablePart (addr 1) 0,mutablePart (addr 2) 0,
    mutablePart (addr 3) 0],RestCases.nested 1 2,⟨trivial,safe _ _⟩,
    fun xs => match xs with
    | [[_,(_,v)]] => update 3 v ++ [(addr 2,some 0),(addr 3,some 4)]
    | _ => [],[],[],fun _ => ⟨id,id,id⟩⟩

-- spec: values.alias.tuple elab.accessor-extent
theorem nested :
    (BundleCall.stage outer (.block 0)).check [.endOf (.block 1),.usePart 0,.endOf (.block 0)] =
      .ok (.ended (pair 3 2 ++ [(addr 2,0),(addr 3,4)]) [] []) := rfl

-- spec: values.alias.tuple elab.accessor-extent
theorem nested_blocked :
    ¬RestAccess.CanUse id (RestAccess.live RestAccess.inner) ⟨⟨0,[.field 0,.field 0]⟩,.write⟩ ∧
    (BundleCall.stage outer (.block 0)).check [.usePart 1,.endOf (.block 1)] =
      .ok (.live outer) := ⟨RestAccess.nested.1,rfl⟩

-- spec: values.alias.tuple elab.accessor-extent
def single : Group Nat :=
  ⟨5,parent [mutablePart (addr 0) 0,savedPart (addr 1) 0],.empty,trivial,
    fun _ => [(addr 0,some 1)],[],[],fun _ => ⟨id,id,id⟩⟩

-- spec: values.alias.tuple elab.accessor-extent
def mixed := [YieldColumns.Piece.place a,.value 7]

-- spec: values.alias.tuple elab.accessor-extent
theorem ticket :
    (BundlePattern.stage 5 .exclusive 2).check mixed =
      .ok [.alias 5 .exclusive a,.value 7] ∧
    (BundleLower.stage single aliasSite mixed).check [.usePart 0,.endOf (.block 0)] =
      .ok ⟨[.acquire 5,.own 7,.event (.usePart 0),.release 5,.publish 5,.event (.endOf (.block 0))],
        [7],.ended (pair 1 0) [] []⟩ := ⟨rfl,rfl⟩

-- spec: values.alias.tuple elab.accessor-extent
theorem locked :
    (BundleCall.stage single (.block 0)).check [.usePart 1,.other] = .ok (.live single) ∧
    ¬RestAccess.CanUse id (RestAccess.live single.parent) ⟨a,.write⟩ :=
  ⟨rfl,RestAccess.blocked (p := atName 0) (mode := .exclusive) List.mem_cons_self
    ⟨rfl,[.field 0],.field .whole,.whole⟩ (.inl rfl)⟩

-- spec: elab.accessor-extent
theorem unrelated :
    (BundleCall.stage single (.block 0)).check [.usePart 0,.returning [6]] =
      .ok (.ended (pair 1 0) [] []) ∧
    (BundleCall.stage single (.block 0)).check [.usePart 0,.returning [5]] =
      .ok (.passed single) := ⟨rfl,rfl⟩

-- spec: elab.accessor-extent
theorem temporary :
    (BundleLower.stage single ⟨3,[2,1],none⟩ mixed).check
      [.usePart 0,.endOf (.statement 3),.endOf (.statement 2)] =
      .ok ⟨[.acquire 5,.own 7,.event (.usePart 0),.event (.endOf (.statement 3)),
        .release 5,.publish 5,.event (.endOf (.statement 2))],[7],.ended (pair 1 0) [] []⟩ := rfl

end Reference.Validity.BundleGroups
