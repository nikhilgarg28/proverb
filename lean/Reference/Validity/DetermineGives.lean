import Reference.Validity.DetermineCases
import Reference.Validity.DetermineScope
import Reference.Validity.ContractScopeCases

/-! Free slot occurrences of dependent postconditions. Generic values
are provided separately. A result binding of Lifetime supplies a
reference at a later row. Expecting Ref with a given lifetime supplies
no such binding to a generic in the signature. -/
namespace Reference.Validity.DetermineGives
open ContractScopeCases DetermineCases DetermineScope DetermineTree SignatureRows

-- spec: fn.contract.determined.gives fn.contract.scope fn.result.named
theorem logical_result :
    (stage emptyScope noHoles).check
      ⟨⟨[],[],[⟨some 2,.take,.logical,.rigid 9⟩],
        [⟨none,.read,.permission,.app (.rigid 3) (.ref 2)⟩],.rigid 1⟩,
        simple [] [] [.app (.fixed 3) (.ref (.slot 0))]⟩ =
      .ok ⟨⟨[],[⟨.take,.logical,.rigid 9⟩,⟨.read,.permission,.app (.rigid 3) (.ref (.slot 0))⟩],
        .rigid 1⟩,⟨[],[.app (.fixed 3) (.ref (.slot 0))]⟩⟩ := rfl

-- spec: fn.contract.determined.gives fn.contract.scope fn.result.named
theorem earlier :
    (stage emptyScope noHoles).check
      ⟨⟨[value 0],[ticket 1,validState 4 1],[value 2],
        [ticket 6,positive 7 2,validState 8 6,validState 9 1],.ref 1⟩,
        simple [.fixed 0] [.omitted (.fixed 6),.omitted (.ref (.slot 1))]
          [.fixed 6,.ref (.slot 3),.ref (.slot 4),.ref (.slot 1)]⟩ =
      .ok ⟨⟨[num,owned,validAt 1],[num,owned,pos 3,validAt 4,validAt 1],.ref (.slot 1)⟩,
        ⟨[.fixed 6,.ref (.slot 1)],[.fixed 6,.ref (.slot 3),.ref (.slot 4),.ref (.slot 1)]⟩⟩ := rfl

-- spec: fn.contract.determined.gives fn.contract.scope
theorem forward :
    let h : ContractScope.Header := ⟨[],[],[],[validState 2 1,ticket 1],.rigid 1⟩
    (ContractScope.stage emptyScope).check h = .error () ∧
    (stage emptyScope noHoles).check
      ⟨h,simple [] [] [.ref (.slot 1),.fixed 6]⟩ = .error () := ⟨rfl,rfl⟩

-- spec: fn.contract.determined.gives fn.contract.scope
theorem capture :
    (stage emptyScope noHoles).check
      ⟨⟨[],[ticket 1],[],[validState 2 1],.rigid 1⟩,
        simple [] [.omitted (.fixed 6)] [.ref (.slot 1)]⟩ = .error () := rfl

/- The Header case ties h.len to n by a proof in needs.
   Instantiate a and n to expose the dependent output range. -/
-- spec: fn.contract.determined.gives fn.contract.scope fn.contract.determined
theorem header :
    (stage emptyScope noHoles).check
      ⟨⟨[value 0],[positive 4 0,ticket 1,validState 5 1],[],[ticket 6],.rigid 1⟩,
        { simple [.fixed 0]
            [.omitted (.app (.ref (.slot 0)) (.generic (.logical 0))),
             .omitted (.app (.fixed 6) (.generic (.logical 0))),
             .omitted (.app (.ref (.slot 2)) (.generic (.logical 1)))]
            [.app (.app (.fixed 8) (.generic (.logical 0))) (.generic (.logical 1))] with
          written := fun | .logical 0 => some 7 | .logical 1 => some 8 | _ => none }⟩ =
      .ok ⟨⟨[num,pos 0,owned,validAt 2],[owned],.rigid 1⟩,
        ⟨[.app (.ref (.slot 0)) (.generic (.logical 0,7)),
          .app (.fixed 6) (.generic (.logical 0,7)),
          .app (.ref (.slot 2)) (.generic (.logical 1,8))],
          [.app (.app (.fixed 8) (.generic (.logical 0,7))) (.generic (.logical 1,8))]⟩⟩ := rfl

-- spec: fn.contract.determined fn.contract.determined.gives
theorem absent : (DetermineSignature.stage noHoles).check
    (simple [] [] [alive (.logical 0)]) = .error () := rfl

-- spec: fn.contract.determined fn.contract.determined.gives
theorem expected (k : Nat) :
    DeterminePlan.run noHoles lookup
      ⟨simple [] [] [.hidden (.operator 2) (.app (.generic (.logical 0)) (.generic (.logical 0)))],
       some (.app (.app (.fixed 4) (.generic k)) (.fixed 32)),single,[]⟩ =
        .error (.inl ()) := rfl

end Reference.Validity.DetermineGives
