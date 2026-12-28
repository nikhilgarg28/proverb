import Reference.Validity.ContractTrial

/-! The unit and empty-tuple cases. Each successful call has an exact
list of typed operands. Errors distinguish arity, operand and frame checks. -/
namespace Reference.Validity.UnitCases
open ContractTrial ContractList ContractRequest ContractFrame UnitOperand PermissionType

local macro "make_operands" : tactic =>
  `(tactic| (simp only [make,send,req,actual,route,unit,PermissionParts.parts,UnitOperand.prepare,
    PermissionNotation.code] <;> rfl))

-- spec: fn.contract.unit
def full := [(name 0,req .take),(name 1,req .read),(name 2,req .write),(name 3,req .write)]

-- spec: fn.contract.unit
def val : Actual := .permission (.value unit 8)

-- spec: fn.contract.unit
theorem implicit_call :
    verify full (.named []) = .ok
      ⟨[.ready (.unit unit),temp 1 .shared,temp 2 .exclusive,temp 3 .exclusive],(),[]⟩ := by
  rw [result _ _ [(req .take,none),(req .read,none),(req .write,none),(req .write,none)]
    [.ready (.unit unit),temp 1 .shared,temp 2 .exclusive,temp 3 .exclusive] rfl (by make_operands)]
  rfl

-- spec: fn.contract.unit
theorem positional :
    verify full (.positional [val,actual .shared 4,actual .exclusive 5,actual .exclusive 6]) =
      .ok ⟨[.ready (.supplied unit 8),external .shared 4,external .exclusive 5,
        external .exclusive 6],(),[]⟩ := by
  rw [result _ _ [(req .take,some val),(req .read,some (actual .shared 4)),
    (req .write,some (actual .exclusive 5)),(req .write,some (actual .exclusive 6))]
    [.ready (.supplied unit 8),external .shared 4,external .exclusive 5,
      external .exclusive 6] rfl (by unfold val; make_operands)]
  rfl

-- spec: fn.contract.unit fn.contract.explicit.named
theorem sparse :
    verify full (.named [(3,actual .exclusive 9),(0,val)]) =
      .ok ⟨[.ready (.supplied unit 8),temp 1 .shared,temp 2 .exclusive,external .exclusive 9],(),[]⟩ := by
  rw [result _ _ [(req .take,some val),(req .read,none),(req .write,none),
    (req .write,some (actual .exclusive 9))]
    [.ready (.supplied unit 8),temp 1 .shared,temp 2 .exclusive,external .exclusive 9]
    rfl (by unfold val; make_operands)]
  rfl

-- spec: fn.contract.unit fn.contract.explicit.named
theorem duplicate :
    verify full (.named [(3,actual .exclusive 9),(3,actual .exclusive 9)]) =
      .error (.inl ()) := bad_arguments _ _ rfl

-- spec: fn.contract.unit fn.contract.explicit.named
theorem unknown :
    verify full (.named [(8,actual .exclusive 9)]) = .error (.inl ()) := bad_arguments _ _ rfl

-- spec: fn.contract.unit fn.contract.explicit.named fn.contract.modes
theorem overlap :
    verify full (.named [(3,actual .exclusive 9),(2,actual .exclusive 9)]) =
      .error (.inr (.inr ())) := by
  rw [result _ _ [(req .take,none),(req .read,none),(req .write,some (actual .exclusive 9)),
    (req .write,some (actual .exclusive 9))]
    [.ready (.unit unit),temp 1 .shared,external .exclusive 9,external .exclusive 9]
    rfl (by make_operands)]
  rfl

-- spec: fn.contract.unit fn.contract.modes
theorem alias :
    verify [(name 0,req .write),(name 1,req .write)]
      (.positional [actual .exclusive 5,actual .exclusive 5]) = .error (.inr (.inr ())) := by
  rw [result _ _ [(req .write,some (actual .exclusive 5)),(req .write,some (actual .exclusive 5))]
    [external .exclusive 5,external .exclusive 5] rfl (by make_operands)]
  rfl

-- spec: fn.contract.unit
theorem missing :
    verify [(name 0,req .read),(name 1,.permission ⟨scalar,.read⟩)]
      (.positional [.permission (.place scalar .shared 4)]) =
      .error (.inl ()) := bad_arguments _ _ rfl

-- spec: fn.contract.unit fn.contract.discharge
theorem requirement :
    verify [(name 0,req .read),(name 1,req .write),(.exposed none,.proposition 0)] (.named []) =
      .ok ⟨[temp 0 .shared,temp 1 .exclusive,.proof 0 none],(),[]⟩ := by
  rw [result _ _ [(req .read,none),(req .write,none),(.proposition 0,none)]
    [temp 0 .shared,temp 1 .exclusive,.proof 0 none] rfl (by make_operands)]
  rfl

-- spec: fn.contract.unit fn.contract.discharge
theorem unsatisfied :
    verify [(name 0,req .read),(name 1,req .write),(.exposed none,.proposition 1)] (.named []) =
      .error (.inr (.inr ())) := by
  rw [result _ _ [(req .read,none),(req .write,none),(.proposition 1,none)]
    [temp 0 .shared,temp 1 .exclusive,.proof 1 none] rfl (by make_operands)]
  rfl

-- spec: perm.tuple.parts fn.contract.unit
theorem nested :
    let pair : Ty := .tuple [unit,unit]
    let n : Need := ⟨pair,.write⟩
    UnitOperand.check 0 n none = .ok (.borrow pair .exclusive (.localSlot 0 ())) ∧
    UnitOperand.check 0 n (some .group) = .ok (.borrow pair .exclusive (.localSlot 0 ())) ∧
    UnitOperand.check 0 n (some (.place unit .exclusive 0)) = .error () := by
  simp only [UnitOperand.check,List.map_cons,List.map_nil,unit,PermissionParts.parts,UnitOperand.prepare,PermissionNotation.code]
  exact ⟨rfl,rfl,rfl⟩

end Reference.Validity.UnitCases
