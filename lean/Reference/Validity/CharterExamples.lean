import Reference.Validity.CharterAccess
import Reference.Validity.CharterCapture

/-! The generic client records specialize independently in their
carrier, key, optional second tag and payload. The ordinary declaration
has already checked everything outside the charter projection. A stored
runtime word or logical count is kept here to observe the value returned
to a client. -/
namespace Reference.Validity.CharterExamples
open CharterRecord CharterAccess StakeAsset

-- spec: perm.charter
def eligible : Classes := ⟨fun _ => true,fun _ => true⟩

-- spec: perm.charter
def wrap (c key value : Nat) (tag : Option Nat := none) : Record :=
  ⟨⟨c,⟨c,key⟩,0,tag⟩,⟨c,key,0⟩,value⟩

-- spec: perm.charter
theorem formed (c key value : Nat) (tag : Option Nat) :
    CharterRecord.Valid eligible (wrap c key value tag) (wrap c key value tag) :=
  (indices ..).mpr ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

-- spec: perm.charter
theorem made (c key value : Nat) :
    let v := wrap c key value
    pack eligible v = .ok v ∧ pass eligible ⟨.runtime,v.declared,.owned,.owned,v⟩ = .ok none := by
  exact ⟨(packed ..).mpr (formed ..),(passed ..).mpr
    ⟨(by intro h; cases h),rfl,rfl,formed ..,rfl⟩⟩

-- spec: perm.charter
theorem generic :
    let first := wrap 1 5 42
    let second := wrap 2 6 13
    (pack eligible first).map Record.payload = .ok 42 ∧
    (pack eligible second).map Record.payload = .ok 13 := ⟨rfl,rfl⟩

-- spec: perm.charter
theorem absent : pack ⟨fun _ => true,fun _ => false⟩ (wrap 1 5 42) = .error () := rfl

-- spec: perm.charter
theorem different_carrier :
    pack eligible { wrap 1 5 42 with declared := ⟨1,⟨2,5⟩,0,none⟩ } = .error () := rfl

-- spec: perm.charter
theorem fresh :
    pack eligible { wrap 1 5 42 with owned := ⟨1,6,0⟩ } = .error () ∧
    pack eligible { wrap 1 5 42 with declared := ⟨1,⟨1,6⟩,0,none⟩ } = .error () := ⟨rfl,rfl⟩

-- spec: perm.charter
theorem packet (key tag : Nat) :
    let v := wrap 1 key 0 (some tag)
    pass eligible ⟨.erased,v.declared,.shared,.shared,v⟩ = .ok (some v) ∧
    pass eligible ⟨.erased,v.declared,.owned,.owned,v⟩ = .ok none :=
  reborrow eligible _ (formed ..)

-- spec: perm.charter
theorem peer :
    let v := wrap 1 1 0 (some 2)
    let peer := wrap 1 3 0 (some 2)
    pass eligible ⟨.erased,v.declared,.shared,.shared,peer⟩ = .error () ∧
    pass eligible ⟨.erased,v.declared,.owned,.owned,peer⟩ = .error () := ⟨rfl,rfl⟩

-- spec: perm.charter
theorem snapshot (v : Record) (h : CharterRecord.Valid eligible v v) :
    (pass eligible ⟨.erased,v.declared,.shared,.shared,v⟩).map
      (fun w => w.map Record.payload) = .ok (some v.payload) := by
  rw [(reborrow _ v h).1]; rfl

-- spec: perm.charter
theorem owner (v : Record) :
    (CharterAccess.stage eligible).check
      ⟨.erased,{v.declared with asset := ⟨v.declared.asset.carrier,v.declared.asset.name+1⟩},
        .owned,.owned,v⟩ = .error () :=
  wrong_owner _ v _ _ (.inl (fun h => Nat.succ_ne_self _ (congrArg Asset.name h)))

end Reference.Validity.CharterExamples
