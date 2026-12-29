import Reference.Validity.SealDestruct

/-! Projections of the Ticket package and the obsolete permission
declaration. A mixed record separates permission identity from state and
public field access from moving a field. -/
namespace Reference.Validity.SealCases
open OpeningAccess SealLayout SealBoundary SealOrigin

-- spec: perm.struct
def owner : Home := ⟨0,[0]⟩
-- spec: perm.struct
def user : Home := ⟨0,[]⟩
-- spec: perm.struct
def child : Home := ⟨0,[0,1]⟩

-- spec: perm.struct
def unitSeal : Field := ⟨.seal,.within owner,true⟩

-- spec: perm.struct
def ticket : Schema := ⟨owner,[unitSeal],false⟩

-- spec: perm.struct
def mixed : Schema := ⟨owner,[⟨.data,.everywhere,false⟩,⟨.state,.within owner,false⟩],true⟩

-- spec: perm.struct
theorem sealed_ticket : Sealed ticket := (sealed_iff ticket).mp rfl

-- spec: perm.struct
theorem sealed_mixed : Sealed mixed := (sealed_iff mixed).mp rfl

-- spec: perm.struct
theorem issue :
    SealLayout.check ⟨.ordinary,ticket⟩ = .ok ticket ∧
    (pipeline ticket).check ⟨⟨owner,0,true⟩,.build⟩ = .ok .build ∧
    (pipeline ticket).check ⟨⟨user,0,true⟩,.call 3⟩ = .ok (.call 3) ∧
    trace ticket ⟨owner,3⟩ [⟨⟨owner,3⟩,⟨user,4⟩,.result⟩] = .ok ⟨user,4⟩ ∧
    (pipeline ticket).check ⟨⟨owner,0,true⟩,.destruct⟩ = .ok .destruct :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: perm.struct
theorem outside :
    (pipeline ticket).check ⟨⟨user,0,true⟩,.build⟩ = .error (.inl ()) ∧
    (core ticket).check ⟨user,.build⟩ = .error () ∧
    (core ticket).check ⟨user,.destruct⟩ = .error () := ⟨rfl,rfl,rfl⟩

-- spec: perm.struct
theorem legacy : SealLayout.check ⟨.legacyPerm,mixed⟩ = .error () := rfl

-- spec: perm.struct
theorem improper :
    SealLayout.check ⟨.ordinary,⟨owner,[],true⟩⟩ = .error () ∧
    SealLayout.check ⟨.ordinary,⟨owner,[⟨.seal,.everywhere,true⟩],false⟩⟩ = .error () ∧
    SealLayout.check ⟨.ordinary,⟨owner,[⟨.seal,.within owner,false⟩],false⟩⟩ = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: perm.struct mod.vis.default
theorem descendant :
    (pipeline ticket).check ⟨⟨child,7,false⟩,.destruct⟩ = .ok .destruct := rfl

-- spec: perm.struct mod.vis.fields
theorem public_read :
    SealField.selectField mixed .everywhere ⟨⟨user,1,true⟩,0,.read,true⟩ = .ok (.read 0) ∧
    SealField.selectField mixed .everywhere ⟨⟨user,1,true⟩,0,.move,true⟩ = .error () ∧
    SealField.selectField mixed .everywhere ⟨⟨user,1,true⟩,1,.read,true⟩ = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: perm.struct
theorem changed :
    SealValue.view mixed ⟨[2],[4,5]⟩ = .ok ⟨[2],[5],false⟩ ∧
    SealValue.view mixed ⟨[2],[4,6]⟩ = .ok ⟨[2],[6],false⟩ ∧
    SealValue.view ticket ⟨[],[0]⟩ = .ok ⟨[],[],true⟩ := ⟨rfl,rfl,rfl⟩

end Reference.Validity.SealCases
