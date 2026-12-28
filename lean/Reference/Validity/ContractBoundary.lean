import Reference.Validity.UnitCases
import Reference.Validity.SparseCases

/-! The empty-contract and ordinary-argument fixtures constrain what
may happen before a call. A preceding proof or expression judgment stays
observable even when the contract contributes no runtime data. -/
namespace Reference.Validity.ContractBoundary
open ContractList ContractColumns ContractTrial UnitOperand ContractRequest ContractCall

-- spec: fn.contract.unit
theorem three :
    verify [(name 0,req .read),(name 1,req .write),(name 2,req .write)] (.named []) =
      .ok ⟨[temp 0 .shared,temp 1 .exclusive,temp 2 .exclusive],(),[]⟩ := by
  rw [result _ _ [(req .read,none),(req .write,none),(req .write,none)]
    [temp 0 .shared,temp 1 .exclusive,temp 2 .exclusive] rfl
    (by simp only [make,send,req,route,unit,PermissionParts.parts]; rfl)]
  rfl

-- spec: fn.contract.unit
theorem marker :
    verify [(.exposed none,req .read)] (.positional [actual .shared 0]) =
      .ok ⟨[external .shared 0],(),[]⟩ := by
  rw [result _ _ [(req .read,some (actual .shared 0))] [external .shared 0] rfl
    (by simp only [make,send,req,route,unit,PermissionParts.parts,actual,
        UnitOperand.prepare,PermissionNotation.code]; rfl)]
  rfl

-- spec: fn.contract.unit
theorem wrong_mode :
    UnitOperand.check 0 ⟨unit,.read⟩ (some (.value unit 0)) = .error () := by
  simp only [UnitOperand.check,UnitOperand.prepare,unit,PermissionParts.parts]
  rfl

-- spec: fn.contract.unit
theorem bad_before_erasure :
    (through ctx .written UnitCases.full .direct erase).check
      (.named [(2,actual .exclusive 9),(3,actual .exclusive 9)]) =
        .error (.inl (.inr (.inr ()))) := by
  apply prior_error
  change verify _ _ = _
  rw [result _ _ [(req .take,none),(req .read,none),(req .write,some (actual .exclusive 9)),
    (req .write,some (actual .exclusive 9))]
    [.ready (.unit unit),temp 1 .shared,external .exclusive 9,external .exclusive 9]
    rfl (by simp only [make,send,req,route,unit,PermissionParts.parts,actual,
      UnitOperand.prepare,PermissionNotation.code]; rfl)]
  rfl

-- spec: fn.contract.unit
theorem generated_call :
    (through ctx .generated UnitCases.full .direct erase).check (.named []) = .ok () := by
  apply (before_erasure ..).mpr
  exact ⟨_,(called ctx .written _ .direct _ _).mp UnitCases.implicit_call⟩

-- spec: fn.contract.unit fn.contract.explicit.named
theorem prior_check (before : Stage I (Args Actual) E) (x : I) (d : Signature Kind)
    (h : before.check x = .error e) :
    (before.thenDo (through ctx .written d .direct erase)).check x = .error (.inl e) := by
  simp only [Stage.thenDo,h]

-- spec: fn.contract.unit fn.contract.explicit.named
theorem ordinary (before : Stage I (Args Actual) E) (x : I)
    (h : before.check x = .ok (.named [])) :
    (before.thenDo (through ctx .written [] .direct erase)).check x = .ok () := by
  simp only [Stage.thenDo,h]; rfl

-- spec: fn.contract.unit fn.contract.discharge
theorem proof_error :
    (through ctx .generated [(name 0,req .read),(name 1,req .write),(.exposed none,.proposition 1)]
      .direct erase).check (.named []) = .error (.inl (.inr (.inr ()))) :=
  prior_error _ _ _ _ _ _ UnitCases.unsatisfied

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem pair_named :
    (ContractOutputs.pipeline SparseCases.results .direct []).check (.named [(1,12)]) =
      .ok [(.permission 8 scalar,some 12),(.permission 7 scalar,none)] ∧
    verify SparseCases.tick (.named [(1,.permission edit)]) = .ok
      ⟨[.permission ⟨scalar,.read⟩ none,.permission write (some edit)],(),[⟨1,.read⟩,⟨2,.write⟩]⟩ :=
  ⟨SparseCases.kept,SparseCases.tick_call⟩

end Reference.Validity.ContractBoundary
