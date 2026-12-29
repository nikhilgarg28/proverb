import Reference.Validity.ClosureLocals
import Reference.Validity.ClosureStorage
import Reference.Validity.ContractTrial
import Reference.Validity.ClosureTraitCases

/-! Permission projections of closure-needs. IDs 1 and 2 denote Abort
and Alive in the ordinary cases. In generic forwarding they are the
unrelated associated projections and 3 denotes the separate Abort.
No equality between those projections is available in the generic body. -/
namespace Reference.Validity.ClosureNeedCases
open ClosureEntries ClosureInvocation
open PermissionPlan (Mode Use)
open PermissionPlanCases (item ctx)
open BorrowCases (journal cache)
open ModeCases (places scope)
open ModePair (headers unit)
open BorrowParts (requests expand)
open ContractFrame (Context Frame)

-- spec: fn.closure.needs
def env : Env := ⟨⟨[],[],[9]⟩,fun k => .atom (.permission k),
  ⟨fun l => decide (l ≠ .permission 4),fun _ => true⟩⟩

-- spec: fn.closure.needs
def abort : Source := .permission none .read (.atom (.rigid (.permission 1))) .closed

-- spec: fn.closure.needs
def shared : Interface := ⟨[⟨none,journal,.read⟩],[]⟩

-- spec: fn.closure.needs
def context (xs : List PermissionChoice.Candidate) : Context Unit (List Use) :=
  ⟨ContractTrial.rights,ContractTrial.goals,
    ContractPlan.stage ⟨ContractTrial.written,ContractTrial.rights,ctx xs,rfl⟩⟩

-- spec: fn.closure.needs
def caller := context [item 7 true 1,item 8 true 2]

-- spec: fn.closure.needs
def one (m : Mode) : Frame Unit (List Use) :=
  ⟨[.permission ⟨journal,m⟩ none],(),[⟨7,m⟩]⟩

-- spec: fn.closure.needs
theorem fact :
    form env [] [.fact none .take 0] = .error () := by cbv

-- spec: fn.closure.needs
theorem not_fungible :
    form env [] [.permission (some 2) .read (.atom (.rigid (.permission 4))) .closed] =
      .error () := by cbv

-- spec: fn.closure.needs perm.merged
theorem sized :
    check env (.permission none .take (.merged (.atom (.associated 1)) (.tuple [])) .closed) =
      .error () ∧
    check env (.permission none .read (.merged (.atom (.associated 1)) (.tuple [])) .closed) =
      .ok ⟨none,.merged journal unit,.read⟩ := by cbv

-- spec: fn.closure.needs fn.contract.find
theorem may_abort :
    (pipeline env [] caller (.named [])).check [abort] = .ok (one .read) := by cbv

-- spec: fn.closure.needs fn.contract.find
theorem missing :
    form env [] [abort] = .ok shared ∧
    (pipeline env [] (context []) (.named [])).check [abort] = .error (.inr ()) := by cbv

-- spec: fn.closure.needs fn.contract.modes
theorem between_calls :
    ClosureStorage.calls ⟨shared,()⟩ [(caller,.named []),(caller,.named [])] =
      .ok [one .read,one .read] ∧
    call caller (.named []) ⟨[⟨none,journal,.write⟩],[]⟩ = .ok (one .write) := by cbv

-- spec: fn.closure.needs fn.contract.find
theorem consumed :
    call caller (.named []) ⟨[⟨none,journal,.take⟩],[]⟩ = .ok (one .take) ∧
    call (context []) (.named []) ⟨[⟨none,journal,.take⟩],[]⟩ =
      .error (.inr (.inr ())) := by cbv

-- spec: fn.closure.needs fn.contract.explicit.named
theorem written :
    call ContractTrial.ctx (.named [(9,.permission ContractTrial.edit)])
      ⟨[⟨some 9,ContractTrial.write⟩],[]⟩ =
      .ok ⟨[.permission ContractTrial.write (some ContractTrial.edit)],(),[⟨2,.write⟩]⟩ := by cbv

-- spec: fn.closure.needs fn.closure.needs.about
def alive : Source := .permission none .read (.atom (.associated 2)) (.ref (.key 9))

-- spec: fn.closure.needs fn.closure.needs.about
theorem handle :
    form env [] [alive] = .ok ⟨[⟨none,cache,.read⟩],[9]⟩ ∧
    (pipeline env [] caller (.named [])).check [alive] =
      .ok ⟨[.permission ⟨cache,.read⟩ none],(),[⟨8,.read⟩]⟩ := by cbv

-- spec: fn.closure.needs
def pair : Interface := ⟨[⟨none,cache,.read⟩,⟨some 6,journal,.read⟩],[9]⟩

-- spec: fn.closure.needs fn.contract.explicit.named
theorem two :
    form env [] [alive,.permission (some 6) .read (.atom (.associated 1)) .closed] = .ok pair ∧
    call caller (.named []) pair = .ok
      ⟨[.permission ⟨cache,.read⟩ none,.permission ⟨journal,.read⟩ none],(),[⟨8,.read⟩,⟨7,.read⟩]⟩ ∧
    ClosureLocals.named pair 6 = [(⟨some 6,journal,.read⟩,1)] := by cbv

-- spec: fn.closure.needs
def localEnv : MergedScope.Env :=
  ⟨fun p => match p with | .slot i :: _ => i | _ => 0,
    fun _ => false,fun _ _ => true,[]⟩

-- spec: fn.closure.needs
def useIn (y : Interface) (k : UnitOperand.Borrow) :=
  ((ClosureLocals.stage localEnv y).check [((k,journal),none)]).map
    (fun o => o.found.map BorrowSearch.Binding.place)

-- spec: fn.closure.needs fn.contract.modes
theorem exclusive :
    useIn shared .shared = .ok [0] ∧ useIn shared .exclusive = .error () := by cbv

-- spec: fn.closure.needs
theorem unlisted : useIn ⟨[],[]⟩ .shared = .error () := by cbv

-- spec: fn.closure.needs fn.contract.find.choice
theorem label_priority :
    useIn ⟨[⟨none,journal,.read⟩,⟨some 4,journal,.read⟩],[]⟩ .shared = .ok [0] ∧
    useIn ⟨[⟨some 3,journal,.read⟩,⟨some 4,journal,.read⟩],[]⟩ .shared = .ok [1] := by cbv

-- spec: fn.closure.needs fn.contract.find
theorem revoked :
    ClosureStorage.calls ⟨shared,()⟩ [(caller,.named []),(context [],.named [])] =
      .error (.inr (.inr ())) := by cbv

-- spec: fn.closure.needs gen.trait.perm.modes
def count (write : PermissionType.Ty) : List BorrowPaths.Header :=
  headers (ModeAdapter.combine ModePair.empty ⟨journal,write⟩) ++
    [(.shared,.atom (.permission 3))]

local macro "countParts" : tactic =>
  `(tactic| (simp only [count,ModeAdapter.combine,ModePair.empty,places,headers,ModeInvocation.call,
    BorrowPaths.block,requests,expand,unit,journal,cache,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,List.append_nil] <;> rfl))

-- spec: fn.closure.needs gen.trait.perm.modes fn.closure.needs.type
theorem forward :
    places ModeCases.one (headers ⟨journal,cache⟩) = .error () ∧
    places (scope [(1,journal),(3,.atom (.permission 3))]) (count cache) = .error () ∧
    places (scope [(1,journal),(3,.atom (.permission 3))]) (count unit) = .ok [1,3] ∧
    places (scope [(1,journal),(2,cache),(3,.atom (.permission 3))]) (count cache) =
      .ok [1,2,3] := by
  refine ⟨ClosureTraitCases.generic_body.1,?_,?_,?_⟩ <;> countParts

end Reference.Validity.ClosureNeedCases
