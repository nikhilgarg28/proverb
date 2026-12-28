import Reference.Validity.ClosureMapper
import Reference.Validity.ModeCases
import Reference.Validity.ClosureCases

/-! Here permission identity 1 stands for Abort and 2 for Alive.
The generic body examples use 2 as an unrelated opaque projection.
Keep the specialization at a call distinct from checking the generic
body for every permitted implementation. -/
namespace Reference.Validity.ClosureTraitCases
open BorrowCases (journal cache)
open ModeCases (one scope places)
open ModePair (headers unit)
open ClosureFixed ClosureInference ClosureMapper
open UnitOperand (Need)

-- spec: fn.closure.needs.type
def facts : Facts := ⟨fun p => match p with
  | [.slot n] => n+1
  | _ => 0, fun _ => false⟩

-- spec: fn.closure.needs.type
theorem task :
    ClosureRoute.route [⟨0,.write,none⟩] [⟨journal,.write⟩] =
      .ok [⟨⟨0,.write,none⟩,[journal]⟩] ∧
    infer facts ⟨⟨0,.write,none⟩,[journal]⟩ = .ok ⟨0,journal,none⟩ := ⟨rfl,rfl⟩

-- spec: fn.closure.needs.type
theorem abort :
    (pipeline facts (slots ⟨none,none⟩)).check [⟨journal,.read⟩] =
      .ok (result ⟨journal,unit⟩) := by
  apply (two facts [⟨journal,.read⟩]).mpr
  intro q m; cases List.mem_singleton.mp m; decide

-- spec: fn.closure.needs.type fn.closure.needs.lent
theorem reused :
    ClosureParameter.check ⟨0,.closure [],[⟨journal,.read⟩]⟩ =
      .ok [⟨0,0,.shared,journal⟩] ∧
    (pipeline facts (slots ⟨none,none⟩)).check [⟨journal,.read⟩] =
      .ok (result ⟨journal,unit⟩) := ⟨rfl,abort⟩

-- spec: fn.closure.needs.type
theorem alive :
    (pipeline facts (slots ⟨none,none⟩)).check [⟨cache,.read⟩] =
      .ok (result ⟨cache,unit⟩) := by
  apply (two facts [⟨cache,.read⟩]).mpr
  intro q m; cases List.mem_singleton.mp m; decide

-- spec: fn.closure.needs.type
theorem tuple :
    (pipeline facts (slots ⟨none,none⟩)).check [⟨cache,.read⟩,⟨journal,.read⟩] =
      .ok (result ⟨.tuple [cache,journal],unit⟩) := by
  apply (two facts [⟨cache,.read⟩,⟨journal,.read⟩]).mpr
  intro q m
  rcases List.mem_cons.mp m with h | h
  · cases h; decide
  · cases List.mem_singleton.mp h; decide

local macro "inBound" : tactic =>
  `(tactic| (simp only [infer,supply,frame,MergedScope.project,demands,ModeInvocation.call,
      BorrowPaths.block,BorrowParts.requests,BorrowParts.expand,journal,cache,
      List.map_cons,List.map_nil] <;> rfl))

-- spec: fn.closure.needs.type
theorem fixed :
    infer facts ⟨⟨0,.read,some journal⟩,[]⟩ = .ok ⟨0,journal,some (.borrowed [])⟩ ∧
    infer facts ⟨⟨0,.read,some journal⟩,[journal]⟩ =
      .ok ⟨0,journal,some (.borrowed [⟨⟨0,.shared,[],1⟩,0⟩])⟩ ∧
    infer facts ⟨⟨0,.read,some journal⟩,[cache]⟩ = .error () := by
  refine ⟨?_,?_,?_⟩ <;> inBound

-- spec: fn.closure.needs.type fn.contract.find
theorem duplicate :
    supply facts ⟨.read,journal,[journal,journal]⟩ =
      .ok (.borrowed [⟨⟨0,.shared,[],1⟩,0⟩,⟨⟨1,.shared,[],1⟩,0⟩]) ∧
    supply facts ⟨.write,journal,[journal,journal]⟩ = .error () ∧
    supply facts ⟨.write,.tuple [journal,journal],[journal,journal]⟩ =
      .ok (.borrowed [⟨⟨0,.exclusive,[],1⟩,2⟩,⟨⟨1,.exclusive,[],1⟩,1⟩]) := by
  refine ⟨?_,?_,?_⟩ <;> inBound

-- spec: fn.closure.needs.type fn.contract.find.choice
theorem consumed :
    supply facts ⟨.take,journal,[journal,journal]⟩ = .error () ∧
    supply { facts with copy := fun _ => true } ⟨.take,journal,[journal,journal]⟩ =
      .ok (.owned [⟨0,.take⟩,⟨0,.take⟩]) := by
  constructor <;> simp only [supply,movable,byValue,journal,PermissionParts.parts,List.flatMap_cons,
    List.flatMap_nil,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    List.zipIdx_cons,List.zipIdx_nil,List.reverse_cons,List.reverse_nil,
    PermissionPlan.fill,PermissionPlan.pick,PermissionChoice.pipeline,PermissionType.lookup,
    Stage.thenDo,PermissionType.stage,PermissionType.resolve,Stage.ofDecision,Except.mapError,
    PermissionChoice.stage,PermissionChoice.search,PermissionChoice.choose,PermissionChoice.unnamedTest,
    PermissionChoice.test,PermissionPlan.scope,List.find?_cons,PermissionNotation.code] <;> rfl

local macro "forward" : tactic =>
  `(tactic| (simp only [places,headers,ModeInvocation.call,BorrowPaths.block,BorrowParts.requests,
    BorrowParts.expand,unit,journal,cache,List.map_cons,List.map_nil] <;> rfl))

-- spec: fn.closure.needs.type gen.trait.perm.modes
theorem generic_body :
    places one (headers ⟨journal,cache⟩) = .error () ∧
    places one (headers ⟨journal,unit⟩) = .ok [1] ∧
    places (scope [(1,journal),(2,cache)]) (headers ⟨journal,cache⟩) = .ok [1,2] := by
  refine ⟨?_,?_,?_⟩ <;> forward

-- spec: fn.closure.needs.type gen.trait.perm.modes
theorem reduction :
    (pipeline facts (slots ⟨none,none⟩)).check [⟨journal,.write⟩] =
      .ok (result ⟨unit,journal⟩) ∧
    places one [(.shared,.tuple [unit,unit]),(.exclusive,.merged unit journal),(.shared,journal)] =
      .error () := by
  constructor
  · apply (two facts [⟨journal,.write⟩]).mpr
    intro q m; cases List.mem_singleton.mp m; decide
  · forward

end Reference.Validity.ClosureTraitCases
