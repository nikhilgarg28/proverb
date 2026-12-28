import Reference.Validity.ModeAdapter
import Reference.Validity.BorrowCases

/-! Permissions at the calls in permission-modes. The type of the
Journal is concrete. The distinct leaves in the generic body stand for
two unrelated, still opaque associated types. Each new call after
return uses the original permission frame. -/
namespace Reference.Validity.ModeCases
open BorrowCases (journal cache shelf)
open ModePair ModeInvocation ModeAdapter BorrowPaths
open BorrowParts (requests expand)
open PermissionType (Ty)
open BorrowSearch (Binding)

-- spec: gen.trait.perm.modes
def scope (xs : List (Nat × Ty)) : MergedSide.Frame := ⟨shelf xs,[]⟩

-- spec: gen.trait.perm.modes
def places (c : MergedSide.Frame) (hs : List Header) :=
  (call c hs).map (List.map Binding.place)

-- spec: gen.trait.perm.modes fn.closure.needs.lent mem.alloc.needs
theorem exact_places (c : MergedSide.Frame) (hs : List Header) (ps : List Nat) :
    places c hs = .ok ps ↔ ∃ bs, ModeInvocation.Valid c hs bs ∧ bs.map Binding.place = ps := by
  simp only [places,← called]; cases call c hs <;> simp [Except.map]

-- spec: gen.trait.perm.modes
def counter : Pair := ⟨unit,journal⟩

-- spec: gen.trait.perm.modes
def one := scope [(1,journal)]

local macro "lookupModes" : tactic =>
  `(tactic| (simp only [places,call,block,requests,headers,combine,counter,
      journal,cache,unit,expand,List.map_cons,List.map_nil] <;> rfl))

-- spec: gen.trait.perm.modes perm.merged
theorem adapter :
    places one (headers (combine counter counter)) = .ok [1,1] := by lookupModes

-- spec: gen.trait.perm.modes
theorem closure :
    ModeLibrary.check counter (.callback 0)
      ⟨some ModeLibrary.bounds,some ModeLibrary.bounds,[ModeLibrary.entries]⟩ =
      .ok [headers counter] ∧
    places one (headers counter) = .ok [1] := by
  constructor
  · simp [ModeLibrary.check,ModeLibrary.compare,ModeLibrary.declarations,ModeMethod.check,
      ModeLibrary.entries,ModeMethod.roles,ModeMethod.both,ModeMethod.resolve,headers]
  · lookupModes

-- spec: gen.trait.perm.modes
theorem read_mut :
    places one [(.shared,unit),(.shared,unit),(.exclusive,.merged journal journal)] =
      .ok [1,1] ∧ grants .exclusive .shared = true := by
  constructor
  · lookupModes
  · rfl

-- spec: gen.trait.perm.modes gen.std.iter
theorem iterator :
    ModeLibrary.check counter .iterator
      ⟨some ModeLibrary.bounds,some ModeLibrary.bounds,[ModeLibrary.entries]⟩ =
      .ok [headers counter] ∧
    places (scope [(1,journal),(2,cache)]) (headers ⟨journal,cache⟩) = .ok [1,2] ∧
    places one (headers counter) = .ok [1] := by
  refine ⟨ModeLibrary.iterator _,?_,?_⟩ <;> lookupModes

-- spec: gen.trait.perm.modes
theorem loop :
    places one (headers counter) = .ok [1] ∧
    places one [(.exclusive,journal)] = .ok [1] ∧
    places one (headers counter ++ [(.exclusive,journal)]) = .error () := by
  refine ⟨?_,?_,?_⟩
  · lookupModes
  · lookupModes
  · simp only [headers,List.cons_append,List.nil_append]; lookupModes

-- spec: gen.trait.perm.modes
theorem tuple_conflict :
    places one (headers ⟨.tuple [unit,unit],.tuple [journal,journal]⟩) = .error () := by
  lookupModes

-- spec: gen.trait.perm.modes
theorem mixed :
    places one [(.shared,unit),(.shared,journal),(.exclusive,.merged journal unit)] = .error () := by
  lookupModes

-- spec: gen.trait.perm.modes gen.trait.perm
theorem generic_missing :
    places one (headers ⟨journal,cache⟩) = .error () := by lookupModes

-- spec: gen.trait.perm.modes gen.trait.contract
theorem omitted :
    ModeMethod.check counter ⟨ModeLibrary.entries,[(.exclusive,.needsMut)]⟩ = .error () := by rfl

end Reference.Validity.ModeCases
