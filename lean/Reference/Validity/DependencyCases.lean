import Reference.Validity.ProofUpdate
import Reference.Validity.OpeningErasure
import Reference.Validity.NameExamples

/-! The dependency judgments of the unfolding package examples.
The property p uses the rigid operator tags 1 for equality and
2 for addition. The scope and receiver IDs come from resolution. -/
namespace Reference.Validity.DependencyCases
open OpeningAccess OpeningRecord ProofInputs ProofRecheck ProofUpdate
open PublishedOpening EquationPattern NameCases
open EquationCases (x binary goal)
open RunCases (compiler perms)

-- spec: logic.unfold.dependencies
def owner : Receiver := .declared 0 2

-- spec: logic.unfold.dependencies
def callerAt (h : Home) : Caller := ⟨h,some owner⟩

-- spec: logic.unfold.dependencies
def property (fresh : Bool) : NameGrant.Body :=
  ⟨if fresh then 6 else 5,1,.direct,binary 1 (.slot 0)
    (if fresh then binary 2 (.slot 0) (.leaf (.number 1)) else .slot 0)⟩

-- spec: logic.unfold.dependencies
def application (fresh : Bool) : Request :=
  ⟨3,⟨root,.member owner⟩,property fresh,goal _,fun _ => x⟩

-- spec: logic.unfold.dependencies
def before : Receipt := ⟨3,5,⟨.app (.leaf (.name 3)) x,EquationCases.call 1 x x⟩⟩

-- spec: logic.unfold.dependencies mod.check
def law : Book :=
  [(.logical 4,[.named (.definition 3 (property false))]),
   -- A separate wrapper opens p. A later proof opens the wrapper.
   (.logical 11,[.opened before]),
   (.logical 5,[.opened ⟨11,8,⟨.leaf (.name 11),before.equation.right⟩⟩]),
   (.runtime 6,[.call 4])]

-- spec: logic.unfold.dependencies mod.check
theorem checked :
    issue (callerAt root) (application false) = .ok before ∧
    NameGrant.issue (callerAt root)
        ⟨0,3,true,.definition ⟨root,.member owner⟩ (some (property false))⟩ =
      some (.definition 3 (property false)) ∧
    NameEffect.use NameExamples.env (.definition 3 (property false)) before.equation.left =
      some ⟨3,some (3,5),before.equation⟩ ∧
    before.equation.right = EquationCases.call 1 x x := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.dependencies mod.check
theorem across_files :
    issue (callerAt root) (application false) = .ok before ∧
    affected law (.logical 4) (.logical 3) = true ∧
    affected law (.runtime 6) (.logical 3) = false := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.dependencies
theorem descendant :
    issue (callerAt child) (application false) = .ok before ∧
    NameGrant.issue (callerAt child)
        ⟨0,3,true,.definition ⟨root,.member owner⟩ (some (property false))⟩ =
      some (.definition 3 (property false)) ∧
    stale (fun _ => none) law (.logical 4) = true := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.dependencies mod.check
theorem changed (n : Nat) :
    let now : Versions := fun k => if k = 3 then some 6 else some 8
    stale now law (.logical 4) = true ∧ stale now law (.logical 5) = true ∧
    stale now law (.runtime 6) = false ∧
    issue (callerAt root) (application true) =
      .ok ⟨3,6,⟨before.equation.left,EquationCases.call 1 x
        (EquationCases.call 2 x (.leaf (.number 1)))⟩⟩ ∧ n ≠ n + 1 :=
  ⟨rfl,rfl,rfl,rfl,Nat.ne_of_lt (Nat.lt_succ_self _)⟩

-- spec: logic.unfold.dependencies logic.unfold.signature
def ordered : Request :=
  ⟨7,⟨root,.member owner⟩,⟨5,1,.direct,
    binary 4 (.app (.leaf (.name 5)) (.slot 0)) (.app (.leaf (.name 6)) (.slot 0))⟩,
    goal 1,fun _ => x⟩

-- spec: logic.unfold.dependencies logic.unfold.signature
def comparison := EquationCases.call 4 (.app (.leaf (.name 5)) x) (.app (.leaf (.name 6)) x)

-- spec: logic.unfold.dependencies logic.unfold.signature
def ordering : Receipt := ⟨7,5,⟨.app (.leaf (.name 7)) x,comparison⟩⟩

-- spec: logic.unfold.dependencies logic.unfold.signature
def exported : Fragment :=
  .app (.plain (.app (.leaf (.name 1)) ordering.equation.left)) (.opened ordering [])

-- spec: logic.unfold.dependencies logic.unfold.signature mod.signature
theorem imported :
    let expandedEq := EquationCases.call 1 ordering.equation.left comparison
    let imports : Book := [(.signature 8,(publish exported).2),(.runtime 9,[.call 8])]
    issue (callerAt root) ordered = .ok ordering ∧
    issue (callerAt ⟨1,[]⟩) ordered = .error () ∧
    publish exported = (⟨expandedEq,expandedEq⟩,[.opened ordering]) ∧
    plan imports [.logical 7] [.signature 8,.runtime 9,.runtime 10] =
      [.signature 8,.runtime 9] := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.dependencies logic.unfold.signature
theorem same_interface :
    let other := {ordering with version := 6}
    (publish (.opened ordering [])).1 = (publish (.opened other [])).1 ∧
    stale (fun _ => some 6) [(.signature 8,(publish (.opened ordering [])).2)]
      (.signature 8) = true ∧
    stale (fun _ => some 6) [(.signature 8,(publish (.opened other [])).2)]
      (.signature 8) = false := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.dependencies mod.check logic.strategy.crate
theorem steps :
    let now : Versions := fun _ => some 3
    let book : Book := [(.logical 9,[.named (.definition 8 NameCases.maximum)])]
    let update : StrategyBody.Catalog := ⟨fun _ => .defined 4,fun _ => false⟩
    (NameSite.pipeline NameExamples.site (compiler 11) NameExamples.attempt).check
        (request [path root]) =
      .ok ⟨(RunAttempts.side true,RunAttempts.side false),⟨perms,[(⟨.std,2⟩,3)]⟩⟩ ∧
    stale now book (.logical 9) = false ∧
    recheck now book (.logical 9) update [(⟨.std,2⟩,3)] = true ∧
    recheck now book (.logical 9) update [] = false := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.dependencies mod.check logic.strategy.crate
theorem std_closed :
    let k : StrategyBody.Key := ⟨.std,8⟩
    RunCases.attempt (compiler 1) (RunCases.invoke k) = .ok ⟨2,⟨perms,[(k,3)]⟩⟩ ∧
    permits caller ⟨⟨1,[]⟩,.free⟩ = false ∧ perms.unfoldable k = false := ⟨rfl,rfl,rfl⟩

end Reference.Validity.DependencyCases
