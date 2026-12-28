import Reference.Validity.AllocatorUse
import Reference.Validity.ModeCases
import Reference.Validity.MergedExamples

/-! Allocator projections at the six mem.alloc.needs cases. Small is a
custom allocator borrowing an arena. Its client has to supply both. -/
namespace Reference.Validity.AllocatorCases
open BorrowCases (journal cache)
open MergedExamples (facts arena small)
open ModeCases (places scope)
open ModePair ModeInvocation AllocatorNeeds
open AllocatorUse (container)
open BorrowParts (requests expand)
open BorrowPaths (block)

-- spec: mem.alloc.needs
def external : Pair := ⟨unit,arena⟩

-- spec: mem.alloc.needs
def provider : Provider := .custom ⟨none,some arena⟩ (written external)

-- spec: mem.alloc.needs
def available := scope [(4,small),(3,arena)]

local macro "dischargeAllocator" : tactic =>
  `(tactic| (simp only [places,call,client,block,requests,headers,container,ModeAdapter.combine,
    external,empty,unit,journal,cache,arena,small,expand,List.map_cons,List.map_nil] <;> rfl))

-- spec: mem.alloc.needs mem.containers.drop perm.merged
theorem nested :
    places available (headers (container arena empty (container small external empty))) =
      .ok [3,4,3] := by dischargeAllocator

-- spec: mem.alloc.needs mem.containers.drop
theorem shared :
    project facts provider = .ok external ∧
    places available (client small external) = .ok [4,3] ∧
    places available (headers (container small external empty)) = .ok [4,3] := by
  refine ⟨?_,?_,?_⟩
  · exact (AllocatorNeeds.projected ..).mpr
      (.custom ⟨rfl,.tuple (by simp),.leaf rfl⟩ rfl)
  · dischargeAllocator
  · dischargeAllocator

-- spec: mem.alloc.needs mem.containers.drop
theorem generic_empty :
    project facts .malloc = .ok empty ∧ project facts .noPages = .ok empty ∧
    places (scope [(3,arena)]) (client arena empty) = .ok [3] ∧
    places (scope [(3,arena)]) (headers (container arena empty empty)) = .ok [3] := by
  refine ⟨rfl,rfl,?_,?_⟩ <;> dischargeAllocator

-- spec: mem.alloc.needs mem.containers.drop
theorem generic :
    places (scope [(3,arena),(1,journal),(2,cache)]) (client arena ⟨journal,cache⟩) =
      .ok [3,1,2] ∧
    places (scope [(3,arena),(1,journal),(2,cache)])
      (headers (container arena ⟨journal,cache⟩ empty)) = .ok [1,3,2] := by
  constructor <;> dischargeAllocator

-- spec: mem.alloc.needs mem.containers.drop
theorem missing_backing :
    places (scope [(4,small)]) (client small external) = .error () ∧
    places (scope [(4,small)]) (headers (container small external empty)) = .error () := by
  constructor <;> dischargeAllocator

-- spec: mem.alloc.needs mem.containers.drop
theorem missing_generic :
    places (scope [(3,arena)]) (client arena ⟨journal,cache⟩) = .error () ∧
    places (scope [(3,arena)]) (headers (container arena ⟨journal,cache⟩ empty)) = .error () := by
  constructor <;> dischargeAllocator

-- spec: mem.alloc.needs mem.alloc.heap
theorem operations :
    project facts (.arena 8 (.arena 9 provider)) = .ok external ∧
    borrow external (.alloc cache) = [(.shared,cache),(.shared,unit),(.exclusive,arena)] ∧
    borrow external .free = headers external ∧ borrow external .reset = headers external ∧
    borrow external .finish = headers external ∧ borrow external .finishIn = headers external :=
  ⟨shared.1,rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.AllocatorCases
