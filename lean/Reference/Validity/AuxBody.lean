import Reference.Validity.AuxCases

/-! A lock and another During share one key. The pair pays the single key permission once, supplies both Body values and keeps Suspend exclusively until release. In a second program a group permits waiting. The drop tests distinguish the protected region from the suffix after a jump. -/
namespace Reference.Validity.AuxBody
open AuxLookup AuxSignature AuxRights AuxCases
open PeriodExitCases (policy pairBlock first second)
open AuxFlow (Path)

-- spec: ops.using.needs
def secondType : Types := ⟨0,0,0,some 2⟩

-- spec: ops.using.needs
def one : Selection := ⟨.during 5,lock,held.loans⟩
-- spec: ops.using.needs
def two : Selection := ⟨.duringMut 5,secondType,[]⟩

-- spec: ops.using.needs
def firstInput := input (.during 5) lock supplied
-- spec: ops.using.needs
def secondInput := input (.duringMut 5) secondType empty

local macro "deriveSelection" : tactic =>
  `(tactic| (simp only [select,firstInput,secondInput,secondType,input,inspect,stated,env,ty,MergedKind.eligible,
    MergedKind.sized,checkValue,PeriodContract.members,PeriodContract.ordinary,
    PeriodContract.during,AuxCases.lock,positions,demand,BorrowParts.requests,
    BorrowParts.expand,List.map_nil,List.all_nil,Bool.and_self,decide_true,↓reduceIte,bind,Except.bind] <;> rfl))


-- spec: ops.using.needs
theorem lock_ok : select env firstInput = .ok one := by deriveSelection

-- spec: ops.using.needs
theorem other_ok : select env secondInput = .ok two := by deriveSelection

-- spec: ops.using.needs
def post : AuxExit.Store :=
  ⟨fun i => if i = 7 then some (1,.exclusive) else none,fun _ => some 2⟩

-- spec: ops.using.needs
def inside := Use.inside 0 (.lend .exclusive)

-- spec: ops.using.needs
def usePath : Path :=
  ⟨⟨3,pairBlock,[.usePart 0,.returning [],.usePart 1]⟩,
    fun i => if i = 0 then inside else waitUse,[],post⟩

-- spec: ops.using.needs
def run (p : Path) := (AuxBlock.stage env policy).check ⟨[firstInput,secondInput],[p]⟩

local macro "block" : tactic =>
  `(tactic| (simp only [run,AuxBlock.stage,Stage.ofDecision,AuxBlock.elaborate,
    AuxHead.resolve,List.mapM_cons,List.mapM_nil,lock_ok,other_ok] <;> rfl))

-- spec: ops.using.needs elab.hold
theorem success :
    run usePath = .ok ⟨[one,two],AuxPins.build policy [one,two],
      [⟨⟨⟨[.usePart 0],some (.returning []),[.usePart 1]⟩,some PeriodExitCases.result⟩,
        [inside],[two,one]⟩]⟩ := by block

-- spec: ops.using.needs
theorem lock_body :
    AuxRights.loan [one,two] 0 = some (.exclusive,2) ∧
    run {usePath with useAt := fun _ => waitUse} = .error () ∧
    run {usePath with useAt := fun _ => .inside 1 .transfer} = .error () :=
  ⟨rfl,by block,by block⟩

-- spec: ops.using.needs elab.hold
theorem before_release : run {usePath with dropUses := [waitUse]} = .error () := by block

-- spec: ops.using.needs elab.hold
theorem payment :
    run {usePath with after := {post with body := fun i => if i = 0 then some 2 else none}} =
      .error () ∧
    run {usePath with after := {post with body := fun i => if i = 1 then some 2 else none}} =
      .error () := ⟨by block,by block⟩

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
theorem core :
    let x : AuxPins.Operand := (⟨2,.exclusive,[],1⟩,7)
    let before : AuxPins.Code :=
      [(.hold first,[x]),(.hold second,[]),(.start 5,[]),
       (.enter first (.period 5),[x]),(.enter second (.period 5),[])]
    let after : AuxPins.Code :=
      [(.stop 5,[]),(.leave second (.period 5),[]),(.leave first (.period 5),[x]),
       (.release second,[]),(.release first,[x])]
    (AuxPins.stage policy).check [one,two] = .ok (before,after) ∧
    (AuxPins.core policy [one,two]).check (before,after.set 2 (.leave first (.period 5),[])) = .error () ∧
    (AuxPins.core policy [one,two]).check (before,after.dropLast) = .error () :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.AuxBody
