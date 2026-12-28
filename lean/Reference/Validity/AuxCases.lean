import Reference.Validity.AuxBlock
import Reference.Validity.PeriodExitCases

/-! Resolved permission portions of the three waiting examples. Zero denotes unit, one denotes Suspend, two a lock token. There is just one ambient Suspend place, numbered seven. These checks use ordinary permission lookup including modes and the complete block judgment. -/
namespace Reference.Validity.AuxCases
open AuxSignature AuxLookup AuxBlock AuxFlow AuxRights AliasKeys
open PeriodExitCases (drops policy)

-- spec: ops.using.needs
def ty : PermissionType.Definitions
  | 0 => .tuple []
  | n => .atom (.permission n)

-- spec: ops.using.needs
def env : Env := ⟨ty,⟨fun _ => true,fun _ => true⟩⟩

-- spec: ops.using.needs
def supplied : MergedSide.Frame := ⟨⟨[⟨7,true,ty 1⟩],fun _ _ => true⟩,[]⟩

-- spec: ops.using.needs
def empty : MergedSide.Frame := ⟨⟨[],fun _ _ => false⟩,[]⟩

-- spec: ops.using.needs
def input (c : Component) (t : Types) (ctx : MergedSide.Frame) : Input :=
  ⟨c,stated t,expected c t,ctx⟩

-- spec: ops.using.needs
def group : Types := ⟨0,1,0,none⟩
-- spec: ops.using.needs
def quiet : Types := ⟨0,0,1,none⟩
-- spec: ops.using.needs
def lock : Types := ⟨0,0,1,some 2⟩
-- spec: ops.using.needs
def read : Types := ⟨1,0,0,none⟩

-- spec: ops.using.needs
def waitUse := Use.place 7 (.lend .exclusive)

-- spec: ops.using.needs
def path (u : Use) : Path :=
  ⟨⟨0,⟨[.scope],[],fun _ => ⟨some 0,none⟩,drops ⟨[],[]⟩ (fun _ => some 0)⟩,
    [.usePart 0,.endOf (.block 0)]⟩,fun _ => u,[],
    ⟨fun i => if i = 7 then some (1,.exclusive) else none,fun _ => none⟩⟩

-- spec: ops.using.needs
def runBlock (t : Types) (ctx : MergedSide.Frame) (ps : List Path) :=
  (AuxBlock.stage env policy).check ⟨[input .scope t ctx],ps⟩

-- spec: ops.using.needs
def write : Selection := ⟨.scope,group,[⟨⟨1,.exclusive,[],1⟩,7⟩]⟩
-- spec: ops.using.needs
def held : Selection := ⟨.scope,quiet,[⟨⟨2,.exclusive,[],1⟩,7⟩]⟩

-- spec: ops.using.needs
def result (uses : List Use) (o : Selection) : Result :=
  ⟨⟨⟨[.usePart 0],some (.endOf (.block 0)),[]⟩,
    some ⟨[],[(.own 0,.slotAfter 0)],[.leave ⟨0,.scope⟩ (.own 0),.release ⟨0,.scope⟩]⟩⟩,
    uses,[o]⟩

local macro "deriveSelection" : tactic =>
  `(tactic| (simp only [select,input,inspect,stated,env,ty,MergedKind.eligible,
    MergedKind.sized,checkValue,PeriodContract.members,PeriodContract.ordinary,
    PeriodContract.during,group,quiet,read,lock,positions,demand,BorrowParts.requests,
    BorrowParts.expand,List.map_nil,List.all_nil,Bool.and_self,decide_true,↓reduceIte,bind,Except.bind] <;> rfl))

-- spec: ops.using.needs
theorem group_ok : select env (input .scope group supplied) = .ok write := by deriveSelection

-- spec: ops.using.needs
theorem group_no : select env (input .scope group empty) = .error () := by deriveSelection

-- spec: ops.using.needs
theorem quiet_ok : select env (input .scope quiet supplied) = .ok held := by deriveSelection

local macro "checkBlock" : tactic =>
  `(tactic| (simp only [runBlock,AuxBlock.stage,AuxHead.stage,Stage.ofDecision,elaborate,
    AuxHead.resolve,List.mapM_cons,List.mapM_nil,group_ok,group_no,quiet_ok] <;> rfl))

-- spec: ops.using.needs
theorem exit_waits :
    let p := {path waitUse with control := {(path waitUse).control with events := [.endOf (.block 0)]}}
    runBlock group supplied [p] =
      .ok ⟨[write],AuxPins.build policy [write],
        [{result [] write with flow := {(result [] write).flow with
          span := ⟨[],some (.endOf (.block 0)),[]⟩}}]⟩ := by checkBlock

-- spec: ops.using.needs
theorem announced :
    runBlock group supplied [path waitUse] =
      .ok ⟨[write],AuxPins.build policy [write],[result [waitUse] write]⟩ := by checkBlock

-- spec: ops.using.needs
theorem without :
    runBlock group empty [] = .error () ∧
    runBlock group empty [path waitUse] = .error () := ⟨by checkBlock,by checkBlock⟩

-- spec: ops.using.needs
theorem quietly :
    runBlock quiet supplied [path waitUse] = .error () ∧
    (AuxHead.stage env).check [input .scope quiet supplied] = .ok [held] := ⟨by checkBlock,by checkBlock⟩

-- spec: ops.using.needs
theorem transfer :
    runBlock group supplied [path (.place 7 .transfer)] = .error () := by checkBlock

-- spec: ops.using.needs
theorem lost :
    let earlier := {path waitUse with
      control := {(path waitUse).control with events := [.returning []]}
      after := ⟨fun _ => none,fun _ => none⟩}
    runBlock group supplied [path waitUse,earlier] = .error () := by checkBlock

-- spec: ops.using.needs
theorem cannot_downgrade :
    let stale := {path waitUse with after := ⟨fun _ => some (1,.shared),fun _ => none⟩}
    runBlock group supplied [stale] = .error () := by checkBlock

-- spec: ops.using.needs
theorem restate :
    (AuxSignature.stage env .scope).check (stated group,expected .scope quiet) = .error () ∧
    (AuxSignature.stage env .scope).check
      ({stated group with needs := none},expected .scope group) = .error () ∧
    (AuxSignature.stage env (.during 1)).check (stated group,expected (.during 1) group) = .error () := by
  refine ⟨?_,rfl,?_⟩ <;>
    simp only [AuxSignature.stage,Stage.ofDecision,inspect,stated,env,ty,group,MergedKind.eligible] <;> rfl

-- spec: ops.using.needs
theorem separate :
    (AuxHead.stage env).check [input .scope group supplied,input .scope group supplied] =
      .ok [write,write] ∧
    (AuxHead.stage env).check [input .scope group supplied,input .scope quiet supplied] = .error () ∧
    (AuxHead.stage env).check [input .scope quiet supplied,input .scope group supplied] = .error () :=
  ⟨by checkBlock,by checkBlock,by checkBlock⟩

end Reference.Validity.AuxCases
