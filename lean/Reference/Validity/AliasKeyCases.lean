import Reference.Validity.AliasEscape

/-! Key formation through the naming boundary, including repeated, interleaved and distinct periods. The order is semantic even when two keys have the same logical type. -/
namespace Reference.Validity.AliasKeyCases
open AliasKeys AliasBinder

-- spec: ops.using.period.key ops.using.key
theorem mixed :
    (pipeline (.tuple [1,2])).check [.during 3,.scope,.duringMut 3] =
      .ok ⟨[.period 3,.own 1],[(.period 3,1),(.own 1,2)]⟩ := rfl

-- spec: ops.using.period.key ops.using.key
theorem three :
    (pipeline (.single 8)).check [.during 3,.duringMut 3,.during 3] =
      .ok ⟨[.period 3],[(.period 3,8)]⟩ := rfl

-- spec: ops.using.period.key ops.using.key
theorem extra :
    (pipeline (.tuple [1,2])).check [.during 3,.during 3] = .error (.inr ()) ∧
    (pipeline (.tuple [1,2])).check [.during 3,.duringMut 3] = .error (.inr ()) :=
  ⟨rfl,rfl⟩

-- spec: ops.using.period.key ops.using.key
theorem separate :
    (pipeline (.tuple [1,2])).check [.scope,.scopeMut] =
      .ok ⟨[.own 0,.own 1],[(.own 0,1),(.own 1,2)]⟩ ∧
    (pipeline (.tuple [1,2])).check [.duringMut 8,.during 3,.during 8] =
      .ok ⟨[.period 8,.period 3],[(.period 8,1),(.period 3,2)]⟩ := ⟨rfl,rfl⟩

-- spec: ops.using.key
theorem hidden :
    (pipeline .omitted).check [.scope,.scope] = .ok ⟨[.own 0,.own 1],[]⟩ ∧
    (pipeline .annotated).check [.scope] = .error (.inr ()) ∧
    (pipeline .bounded).check [.scope] = .error (.inr ()) ∧
    (pipeline .refutable).check [.scope] = .error (.inr ()) :=
  ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.AliasKeyCases
