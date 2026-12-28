import Reference.Validity.AuxTuple
import Reference.Validity.AuxCases

/-! The same physical permission may serve different sides or different calls. The two possible summaries for the mixed case are inputs to the experiment. Neither result picks the associated types of the tuple implementation. -/
namespace Reference.Validity.AuxMixed
open AuxSignature AuxLookup AuxTuple AuxCases

-- spec: ops.using.needs
def unit : PermissionType.Ty := .tuple []
-- spec: ops.using.needs
def journal : PermissionType.Ty := .atom (.permission 1)

-- spec: ops.using.needs
def mix (a b : Types) : Tuple := ⟨demand env a,demand env b,[]⟩

-- spec: ops.using.needs
def reader : Selection := ⟨.scope,AuxCases.read,[⟨⟨0,.shared,[],1⟩,7⟩]⟩

local macro "deriveSelection" : tactic =>
  `(tactic| (simp only [select,input,inspect,stated,env,ty,MergedKind.eligible,
    MergedKind.sized,checkValue,PeriodContract.members,PeriodContract.ordinary,
    PeriodContract.during,AuxCases.read,positions,demand,BorrowParts.requests,
    BorrowParts.expand,List.map_nil,List.all_nil,Bool.and_self,decide_true,↓reduceIte,bind,Except.bind] <;> rfl))


-- spec: ops.using.needs
theorem read_ok : select env (input .scope AuxCases.read supplied) = .ok reader := by deriveSelection

-- spec: ops.using.needs
theorem independent :
    (AuxHead.stage env).check [input .scope AuxCases.read supplied,input .scope group supplied] =
      .ok [reader,write] := by
  simp only [AuxHead.stage,Stage.ofDecision,AuxHead.resolve,List.mapM_cons,List.mapM_nil,read_ok,group_ok]
  rfl

local macro "pair" : tactic =>
  `(tactic| (simp only [AuxTuple.stage,Stage.ofDecision,AuxTuple.resolve,positions,combined,
    AuxTuple.held,components,mix,demand,env,group,quiet,AuxCases.read,ty,unit,journal,
    BorrowParts.requests,BorrowParts.expand,List.map_nil,List.map_cons,Function.comp_apply] <;> rfl))

-- spec: ops.using.needs
theorem merged :
    (AuxTuple.stage (mix group group) (unit,.merged journal journal)).check supplied =
      .ok [⟨⟨1,.exclusive,[.side .left],1⟩,7⟩,⟨⟨1,.exclusive,[.side .right],1⟩,7⟩] := by pair

-- spec: ops.using.needs
theorem simultaneous :
    (AuxTuple.stage (mix quiet quiet) (unit,unit)).check supplied = .error () := by pair

-- spec: ops.using.needs
theorem mixed :
    let t := mix AuxCases.read group
    (AuxTuple.stage t (journal,journal)).check supplied = .error () ∧
    (AuxTuple.stage t (unit,journal)).check supplied = .ok write.loans :=
  ⟨by pair,by pair⟩

-- spec: ops.using.needs
theorem shared_pair :
    (AuxTuple.stage (mix AuxCases.read AuxCases.read) (.tuple [journal,journal],unit)).check supplied =
      .ok [⟨⟨0,.shared,[.slot 0],1⟩,7⟩,⟨⟨0,.shared,[.slot 1],1⟩,7⟩] := by pair

end Reference.Validity.AuxMixed
