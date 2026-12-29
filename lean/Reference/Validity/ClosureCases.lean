import Reference.Validity.ModeCases
import Reference.Validity.ClosureLifetime

/-! Small receiving calls, including conflicts with a function's own
entries. Source identities 0 and 1 distinguish the closure arguments.
Names are represented after resolution and permission normalization. -/
namespace Reference.Validity.ClosureCases
open BorrowCases (journal cache)
open ModeCases ModePair ClosureParameter ClosureBlame
open BorrowParts (requests expand)
open ModeInvocation (call)
open BorrowPaths (block)
open ClosureLifetime (Event)

-- spec: fn.closure.needs.lent
def argument : Input := ⟨0,.closure [],[⟨journal,.read⟩]⟩

-- spec: fn.closure.needs.lent
def received : Activation :=
  ⟨[⟨0,0,.shared,journal⟩],[⟨⟨0,.shared,[],1⟩,1⟩]⟩

local macro "loans" : tactic =>
  `(tactic| (simp only [run,demand,reason,seek,call,headers,counter,unit,block,requests,
    journal,cache,expand,List.map_cons,List.map_nil,List.cons_append,List.nil_append] <;> rfl))

-- spec: fn.closure.needs.lent
theorem both :
    (pipeline one []).check [argument] = .ok received ∧
    ClosureLifetime.run (.live received) [.invoke 0 [],.invoke 0 [],.finish] = .ok .returned := by
  refine ⟨(applied ..).mpr ⟨(collected ..).mp rfl,(ModeInvocation.called ..).mp ?_⟩,rfl⟩
  simp only [demand,received,call,block,requests,journal,expand,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append] <;> rfl

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem filter :
    (pipeline one []).check [argument] = .ok received ∧
    ModeLibrary.check ⟨journal,unit⟩ .predicate
      ⟨some ModeLibrary.bounds,some ModeLibrary.bounds,[ModeLibrary.entries]⟩ =
      .ok [headers ⟨journal,unit⟩] ∧
    places one (headers (ModeAdapter.combine empty ⟨journal,unit⟩)) = .ok [1] := by
  refine ⟨both.1,?_,?_⟩
  · simp [ModeLibrary.check,ModeLibrary.compare,ModeLibrary.declarations,ModeMethod.check,
      ModeLibrary.entries,ModeMethod.roles,ModeMethod.both,ModeMethod.resolve,headers]
  · simp only [places,call,block,requests,headers,ModeAdapter.combine,empty,unit,
      journal,expand,List.map_cons,List.map_nil] <;> rfl

-- spec: fn.closure.needs.lent
theorem lent :
    run one [(.exclusive,journal)] [⟨0,0,.shared,journal⟩] =
      .error (.entry ⟨0,0,.shared,journal⟩) := by loans

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem for_each :
    run one (headers counter) [⟨1,0,.exclusive,journal⟩] =
      .error (.entry ⟨1,0,.exclusive,journal⟩) := by loans

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem indexed :
    collect [argument,⟨1,.closure [],[⟨unit,.read⟩,⟨journal,.write⟩]⟩] =
      .ok [⟨0,0,.shared,journal⟩,⟨1,0,.shared,unit⟩,⟨1,1,.exclusive,journal⟩] ∧
    run one [] [⟨0,0,.shared,journal⟩,⟨1,0,.shared,unit⟩,⟨1,1,.exclusive,journal⟩] =
      .error (.entry ⟨1,1,.exclusive,journal⟩) := by
  constructor
  · rfl
  · loans

-- spec: fn.closure.needs.lent
theorem negative :
    ClosureParameter.check ⟨0,.closure [],[⟨journal,.take⟩]⟩ = .error () ∧
    ClosureParameter.check ⟨0,.pointer,[⟨unit,.read⟩]⟩ = .error () ∧
    ClosureParameter.check ⟨0,.closure [⟨unit,.write⟩],[]⟩ = .error () ∧
    ClosureLifetime.step (.live received,.invoke 0 [(.shared,journal)]) = .error () ∧
    ClosureLifetime.step (.returned,.invoke 0 []) = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: fn.closure.needs.lent fn.contract.find.choice
def recentWritable : MergedSide.Frame :=
  ⟨⟨[⟨2,true,journal⟩,⟨1,true,journal⟩],fun k x => decide (k = .shared ∨ x.place = 2)⟩,[]⟩

-- spec: fn.closure.needs.lent fn.contract.find.choice
theorem priority :
    run recentWritable [(.exclusive,journal)] [⟨0,0,.shared,journal⟩] =
      .error (.entry ⟨0,0,.shared,journal⟩) ∧
    places recentWritable [(.exclusive,journal),(.shared,journal)] = .ok [2,1] := by
  constructor
  · loans
  · simp only [places,call,block,requests,journal,expand,List.map_cons,List.map_nil] <;> rfl

end Reference.Validity.ClosureCases
