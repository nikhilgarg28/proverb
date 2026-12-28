import Reference.Validity.ContractVisibility
import Reference.Validity.TupleSyntaxCases

/-! At the binding stage, a free reference in an explicit return
operand must be provided by ordinary body lookup. Codes 0 to 3
denote n, h, r and g in the name-binding litmus programs. -/
namespace Reference.Validity.ContractScopeCases
open SignatureRefs SignatureRows ContractScope TupleSyntaxCases
open VersionRead (Tree)

-- spec: fn.result.named fn.contract.scope
def emptyScope := start fun _ => none

-- spec: fn.result.named fn.contract.scope
def value (n : Nat) : Row := ⟨some n,u32⟩

-- spec: fn.contract.scope
def positive (label arg : Nat) : Row := ⟨some label,.take,.proof,.app (.rigid 5) (.ref arg)⟩

-- spec: fn.contract.scope
def exampleOf (proofName : Nat) : Header :=
  ⟨[value 0],[positive 1 0],[value 2],[positive 3 2],.app (.ref 0) (.ref proofName)⟩

-- spec: fn.contract.scope fn.result.named
def num : Slot := ⟨.take,.runtime,.rigid 0⟩

-- spec: fn.contract.scope
def pos (i : Nat) : Slot := ⟨.take,.proof,.app (.rigid 5) (.ref (.slot i))⟩

-- spec: fn.contract.scope fn.result.named
theorem incoming : (ContractScope.stage emptyScope).check (exampleOf 1) =
    .ok ⟨[num,pos 0],[num,pos 2],.app (.ref (.slot 0)) (.ref (.slot 1))⟩ := rfl

-- spec: fn.contract.scope
theorem outgoing : (ContractScope.stage emptyScope).check (exampleOf 3) = .error () := rfl

-- spec: fn.contract.scope fn.result.named
theorem result_in_body :
    (ContractScope.stage emptyScope).check ⟨[value 0],[],[value 2],[],.ref 2⟩ = .error () := rfl

-- spec: fn.contract.scope
theorem own :
    (ContractScope.stage emptyScope).check { exampleOf 1 with needs := [positive 1 1] } = .error () ∧
    (ContractScope.stage emptyScope).check { exampleOf 1 with gives := [positive 3 3] } = .error () :=
  ⟨rfl,rfl⟩

-- spec: fn.contract.scope
def ticket (n : Nat) : Row := ⟨some n,.take,.permission,.rigid 6⟩

-- spec: fn.contract.scope
def owned : Slot := ⟨.take,.permission,.rigid 6⟩

-- spec: fn.contract.scope
def validState (n p : Nat) : Row := ⟨some n,.take,.proof,.app (.rigid 7) (.ref p)⟩

-- spec: fn.contract.scope
def validAt (i : Nat) : Slot := ⟨.take,.proof,.app (.rigid 7) (.ref (.slot i))⟩

-- spec: fn.contract.scope fn.result.named fn.contract.sugar
theorem both_lists :
    (ContractScope.stage emptyScope).check
      ⟨[value 0],[ticket 1,validState 4 1],[value 2,positive 5 2],
        [ticket 6,positive 7 2,validState 8 6,validState 9 1],.ref 1⟩ =
      .ok ⟨[num,owned,validAt 1],[num,pos 3,owned,pos 3,validAt 5,validAt 1],.ref (.slot 1)⟩ := rfl

-- spec: syntax.type.tuple.dependent fn.result.named
theorem single :
    (TupleBoundary.pipeline .resultList emptyScope 0).check ⟨[(.named 2,some u32)],false⟩ =
      .ok ⟨[num],extend emptyScope (some 2) 0⟩ := rfl

-- spec: syntax.type.tuple.dependent fn.result.named
theorem several :
    (TupleBoundary.pipeline .resultList emptyScope 0).check
      ⟨[(.named 2,some u32),(.named 3,some u32)],false⟩ =
      .ok ⟨[num,num],extend (extend emptyScope (some 2) 0) (some 3) 1⟩ := rfl

-- spec: fn.contract.scope fn.result.named
theorem outer_body :
    (ContractScope.stage (start some)).check ⟨[],[],[value 2],[],.ref 2⟩ =
      .ok ⟨[],[num],.ref (.outer 2)⟩ := rfl

end Reference.Validity.ContractScopeCases
