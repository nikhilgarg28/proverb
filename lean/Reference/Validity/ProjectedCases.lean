import Reference.Validity.LawCases

/-! The projected law examples. Dictionary numbers denote distinct
resolved sources, not underlying types. The table contains different
edges for a supertrait, an associated type's bound, and a proof
parameter of a constructed implementation. A missing edge is observable. -/
namespace Reference.Validity.ProjectedCases
open WitnessRoute WitnessBinding LawTarget LawReference LawGraph LawReview
open LawCases (arg fixed job ordinary)

-- spec: core.check.generic-logic core.check.evidence
def table : Table
  | 0,.associated 1 0 => some 1
  | 0,.associated 2 0 => some 2
  | 1,.parent 0 => some 2
  | 3,.requirement 0 => some 2
  | 4,.parent 0 => some 5
  | 5,.parent 1 => some 2
  | _,_ => none

-- spec: core.check.generic-logic
def context : Context :=
  ⟨table,fun b _ => if b = 2 then .implementation (some (job 0 2)) none
    else if b = 3 then .implementation (some (job 2 3)) none
    else if b = 6 then .implementation (some (job 3 6)) none
    else .parameter⟩

-- spec: core.check.generic-logic
def helper (fromId : Nat) (steps : List Hop) : Plan :=
  ⟨context,[job 0 2,job 1 fromId,job 3 6],fun
    | 0 => [.helper 1 [fixed fromId]]
    | 1 => [.member ⟨.argument 0,steps⟩ 0]
    | _ => []⟩

-- spec: core.check.generic-logic
theorem circular :
    review ordinary (helper 2 []) = .ok false ∧
    review ordinary (helper 6 []) = .ok true := ⟨rfl,rfl⟩

-- spec: core.check.generic-logic core.check.evidence
theorem parent :
    review ordinary (helper 1 [.parent 0]) = .ok false ∧
    review ordinary (helper 4 [.parent 0,.parent 1]) = .ok false ∧
    review ordinary (helper 1 [.parent 1]) = .error () := ⟨rfl,rfl,rfl⟩

-- spec: core.check.generic-logic core.check.evidence
theorem associated :
    review ordinary (helper 0 [.associated 2 0]) = .ok false ∧
    review ordinary (helper 0 [.associated 1 0,.parent 0]) = .ok false ∧
    review ordinary (helper 0 [.associated 2 1]) = .error () := ⟨rfl,rfl,rfl⟩

-- spec: core.check.generic-logic
theorem projected :
    let p : Plan := ⟨context,[job 0 2,job 4 0],fun
      | 0 => [.member (fixed 7) 0]
      | _ => [.member ⟨.argument 0,[.associated 1 0,.parent 0]⟩ 0]⟩
    let wrap := {context with member := fun d m =>
      if d = 7 then .implementation (some (job 4 0)) none else context.member d m}
    review ordinary {p with context := wrap} = .ok false ∧
    build {p with context := wrap} = .ok [⟨0,1,.opening⟩,⟨1,0,.opening⟩] := ⟨rfl,rfl⟩

-- spec: core.check.generic-logic
theorem option_law :
    let p : Plan := ⟨context,[job 0 2,job 1 2,job 2 3],fun
      | 0 => [.helper 1 [arg]]
      | 1 => [.member (fixed 3) 0]
      | _ => [.member ⟨.argument 0,[.requirement 0]⟩ 0]⟩
    review ordinary p = .ok false ∧
    build p = .ok [⟨0,1,.call⟩,⟨1,2,.opening⟩,⟨2,0,.opening⟩] := ⟨rfl,rfl⟩

-- spec: core.check.generic-logic core.check.evidence
theorem slots :
    let r : Route := ⟨.argument 1,[.associated 1 0]⟩
    let args := [r,arg,r]
    instantiate table [6,0] args = some [1,6,1] ∧
    substitute args ⟨.argument 2,[.parent 0]⟩ =
      some ⟨.argument 1,[.associated 1 0,.parent 0]⟩ ∧
    instantiate table [6] args = none := ⟨rfl,rfl,rfl⟩

-- spec: core.check.generic-logic
theorem separate_uses :
    let p : Plan := ⟨context,[job 0 2,job 1 6,job 1 2,job 3 6],fun
      | 0 => [.helper 1 [fixed 6]]
      | 1 => [.member arg 0]
      | _ => []⟩
    review ordinary p = .ok true ∧
    build p = .ok [⟨0,1,.call⟩,⟨1,3,.opening⟩,⟨2,0,.opening⟩] := ⟨rfl,rfl⟩

end Reference.Validity.ProjectedCases
