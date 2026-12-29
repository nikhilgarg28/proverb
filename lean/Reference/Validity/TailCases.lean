import Reference.Validity.TailFact
import Reference.Validity.JoinFactExamples

/-! Resolved calls in the RFC 0135 block and branch examples. The
outer result is 9. A checked local equality in the second block
supplies the value 3 for the hidden local. -/
namespace Reference.Validity.TailCases
open TailEntry TailPipeline TailBind TailCompare TailBody JoinFactExamples

-- spec: fn.contract.tail fn.contract.tail.branches
def ticket : Entry := ⟨(.other,0),⟨.owned,.rigid 42⟩,none⟩

-- spec: fn.contract.tail fn.contract.tail.branches
def same (i : Nat) (t : Ty) : Entry :=
  ⟨(.proof,0),⟨.owned,.app (.app (.rigid 5) (.ref (.value i))) t⟩,none⟩

-- spec: fn.contract.tail fn.contract.tail.branches
def bound (i : Nat) (t : Ty) : Entry :=
  ⟨(.proof,1),⟨.owned,.app (.app (.rigid 6) (.ref (.value i))) t⟩,none⟩

-- spec: fn.contract.tail fn.contract.tail.branches
def var (n : Nat) : Ty := .ref (.read (place n))

-- spec: fn.contract.tail fn.contract.tail.branches
def labels : Names := fun _ => none

-- spec: fn.contract.tail fn.contract.tail.branches
def block (n : Nat) (es : List Entry) : Block := ⟨n,n+10,{}, {},es⟩

-- spec: fn.contract.tail fn.contract.tail.branches
def arm (n : Nat) (es : List Entry) := branch ⟨.branch,[]⟩ (block n es)

-- spec: fn.contract.tail fn.contract.tail.branches
def one := finish 9 labels (.positional [7])

-- spec: fn.contract.tail fn.contract.tail.branches
def boundAs (e : Entry) := Except.ok (ε := Unit) (some [Use.localEntry e (some 7)])

-- spec: fn.contract.tail
theorem last_call :
    hand labels (.named []) (block 1 [ticket]) = .ok [.localEntry ticket none] ∧
    FieldCleanup.plan (residue (fun _ => .linear) (ticket,.pass)) = some [] := ⟨rfl,by simp only [residue,FieldCleanup.plan]⟩

-- spec: fn.contract.tail fn.contract.tail.branches
theorem granted :
    one [arm 1 [ticket],arm 2 [ticket]] = boundAs ticket := rfl

-- spec: fn.contract.tail
theorem statement :
    hand labels (.named []) (block 1 (chain [.statement] [ticket])) = .ok [] ∧
    FieldCleanup.plan (residue (fun _ => .linear) (ticket,.stay)) = none := ⟨rfl,by simp only [residue,FieldCleanup.plan]⟩

-- spec: fn.contract.tail
def borrowed (id : Nat) : Block :=
  {block id [⟨(.other,0),⟨.shared,.rigid 76⟩,some id⟩] with frame.ends := [id]}

-- spec: fn.contract.tail
theorem loan :
    one [branch ⟨.branch,[]⟩ (borrowed 2),branch ⟨.branch,[]⟩ (borrowed 3)] =
      .error () := rfl

-- spec: fn.contract.tail
def localCall := {block 1 [same 1 (var 8)] with frame.locals := [8]}

-- spec: fn.contract.tail
theorem local_hidden : hand labels (.positional [7]) localCall = .error () := rfl

-- spec: fn.contract.tail.branches
theorem named : one [arm 1 [same 1 (var 4)],arm 2 [same 2 (var 4)]] =
    boundAs (same 9 (var 4)) := rfl

-- spec: fn.contract.tail.branches
theorem different_types : one [arm 1 [same 1 (.rigid 3)],arm 2 [same 2 (.rigid 4)]] =
    .error () := rfl

-- spec: fn.contract.tail.branches elab.join
theorem different_permissions : one [arm 1 [ticket],arm 2 []] = .error () := rfl

-- spec: fn.contract.tail.branches
theorem beside :
    one [arm 1 [ticket],arm 2 [same 2 (.rigid 1),ticket]] = boundAs ticket := rfl

-- spec: fn.contract.tail.branches
theorem final_if :
    TailBody.stage.check [⟨[.ifArm,.blockLast],false,1,none⟩,
      ⟨[.ifArm,.blockLast],false,2,some [8]⟩] =
    .ok [.checkReturn 1 none,.checkReturn 2 (some [8])] := rfl

-- spec: fn.contract.tail.branches elab.join
theorem match_return :
    finish 9 labels (.named []) [arm 1 [ticket],branch ⟨.returned,[]⟩ (block 2 [])] =
      .ok (some [.localEntry ticket none]) ∧
    TailBody.decideSite ⟨[.matchArm,.operand],true,0,none⟩ = .ok (.checkReturn 0 none) :=
  ⟨rfl,rfl⟩

-- spec: fn.contract.tail fn.contract.tail.branches
def view (outside : Nat) : Ref → JoinFactFresh.Fact
  | .value _ => name outside
  | .read p => if p = place 8 then .rigid 3 else .ref p
  | _ => .rigid 99

-- spec: fn.contract.tail fn.contract.tail.branches
def knownArm (i : Nat) (es : List Entry) :=
  branch ⟨.branch,es.flatMap (TailFact.tell (view 9))⟩ (block i es)

-- spec: fn.contract.tail fn.contract.tail.branches
def pair := [knownArm 1 [same 1 (var 4)],knownArm 2 [same 2 (var 4),bound 2 (var 4)]]

-- spec: fn.contract.tail fn.contract.tail.branches logic.facts.exits
theorem anonymous :
    finish 9 labels (.named []) pair = .ok (some []) ∧
    one pair = .error () ∧
    availableAt (both 5 (name 9) (name 4)) (pair.map Arm.edge) = .ok () ∧
    availableAt (both 6 (name 9) (name 4)) (pair.map Arm.edge) = .error () ∧
    hand labels (.named []) localCall = .ok [] ∧
    availableAt (both 5 (name 11) (.rigid 3))
      [⟨.branch,localCall.entries.flatMap (TailFact.tell (view 11))⟩] = .ok () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.TailCases
