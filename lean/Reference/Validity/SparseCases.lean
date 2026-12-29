import Reference.Validity.ContractTrial

/-! Sparse input and output lists, concrete trait calls, and instruction
interfaces. The proof-only cases concern the handoff to proof checking. -/
namespace Reference.Validity.SparseCases
open ContractTrial ContractList ContractRequest ContractFrame ContractColumns ContractOutputs
open UnitOperand PermissionPlan

-- spec: fn.contract.explicit.named fn.contract.explicit
def readSlot : Kind := .permission ⟨scalar,.read⟩

-- spec: fn.contract.explicit.named fn.contract.explicit
def tick : Signature Kind := [(name 0,readSlot),(name 1,.permission write)]

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge
theorem tick_call :
    verify tick (.named [(1,.permission edit)]) = .ok
      ⟨[.permission ⟨scalar,.read⟩ none,.permission write (some edit)],(),[⟨1,.read⟩,⟨2,.write⟩]⟩ := by
  rw [result _ _ [(readSlot,none),(.permission write,some (.permission edit))]
    [.permission ⟨scalar,.read⟩ none,.permission write (some edit)]
    rfl (by simp only [make,send,readSlot,write,scalar,route,PermissionParts.parts]; rfl)]
  suffices h : ContractFrame.check ctx
      [.permission ⟨scalar,.read⟩ none,.permission write (some edit)] =
      .ok ⟨[.permission ⟨scalar,.read⟩ none,.permission write (some edit)],(),[⟨1,.read⟩,⟨2,.write⟩]⟩ by
    rw [h]; rfl
  rw [ContractFrame.checked]
  refine ⟨rfl,(permitted ..).mp rfl,(goals.accepts [] ()).mp rfl,?_⟩
  change ContractPlan.Valid ordinary ([],[(⟨scalar,.read⟩,none),(write,some edit)])
    [⟨1,.read⟩,⟨2,.write⟩]
  refine ⟨_,.next .automatic (.next (.explicit (u := ⟨2,.write⟩) ⟨rfl,rfl⟩) .done),
    (permitted ..).mp rfl,.implicitArg (x := PermissionPlanCases.item 1) ?_ (.written .done)⟩
  apply PermissionChoice.Chooses.named
  · intro y m
    change y ∈ [PermissionPlanCases.item 2,PermissionPlanCases.item 1] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> intro h <;> cases h.1
  · apply PermissionChoice.First.later (by intro h; cases h.2)
    exact .now ⟨(PermissionType.resolved ..).mpr .rigid |>.symm,rfl⟩

-- spec: fn.contract.explicit.named fn.contract.explicit
def results : Signature Output := [(name 0,.permission 7 scalar),(name 1,.permission 8 scalar)]

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem kept :
    (ContractOutputs.pipeline results .direct []).check (.named [(1,12)]) =
      .ok [(.permission 8 scalar,some 12),(.permission 7 scalar,none)] := rfl

-- spec: fn.contract.explicit.named fn.contract.explicit fn.contract.find.choice
theorem later :
    let env : List Local := [(.permission 8 scalar,some 12),(.permission 7 scalar,none)]
    let s : PermissionChoice.Scope := ⟨env.filterMap candidate,fun _ => true⟩
    PermissionChoice.search s scalar = .ok ⟨7,false,scalar⟩ := by
  rw [PermissionChoice.selected]
  exact .unnamed (.later (fun h => by cases h.1) (.now ⟨rfl,rfl,rfl⟩))

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem mixed :
    (ContractOutputs.pipeline [(name 0,.fact 8),(name 1,.permission 2 scalar)] .direct []).check
      (.named [(1,4)]) = .ok [(.permission 2 scalar,some 4),(.fact 8,none)] ∧
    Known [(.permission 2 scalar,some 4),(.fact 8,none)] 8 :=
  ⟨rfl,none,by simp⟩

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem missing_input : verify tick (.named [(9,.permission edit)]) = .error (.inl ()) :=
  bad_arguments _ _ rfl

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem repeated_input :
    verify tick (.named [(1,.permission edit),(1,.permission edit)]) = .error (.inl ()) :=
  bad_arguments _ _ rfl

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem missing_output :
    (ContractOutputs.pipeline results .direct []).check (.named [(9,8)]) = .error (.inl ()) := rfl

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem repeated_output :
    (ContractOutputs.pipeline results .direct []).check (.named [(1,8),(1,9)]) = .error (.inl ()) := rfl

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem concrete :
    let target := Dispatch.member [some 8,some 9]
    ContractColumns.bind tick target (.named [(1,2)]) = .ok [(readSlot,none),(.permission write,some 2)] ∧
    ContractColumns.bind tick target (.named [(9,2)]) = .error () := ⟨rfl,rfl⟩

-- spec: fn.contract.explicit.named fn.contract.explicit asm.instr.needs
theorem registers :
    let d : Signature Kind := [(.fixed,readSlot),(.fixed,.permission write),(.fixed,readSlot)]
    ContractColumns.bind d .direct (.positional [1,2]) = .error () ∧
    ContractColumns.bind d .direct (.positional ([] : List Nat)) =
      .ok [(readSlot,none),(.permission write,none),(readSlot,none)] := ⟨rfl,rfl⟩

-- spec: fn.contract.explicit.named fn.contract.explicit asm.instr.needs
theorem flags :
    let d : Signature Kind := [(.fixed,readSlot),(name 3,.proposition 4),(.fixed,readSlot)]
    ContractColumns.bind d .direct (.positional [7]) =
      .ok [(readSlot,none),(.proposition 4,some 7),(readSlot,none)] := rfl

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem instruction_fact :
    (ContractOutputs.pipeline [(.exposed none,.fact 4)] .direct []).check (.positional [5]) =
      .ok [(.fact 4,some 5)] := rfl

end Reference.Validity.SparseCases
