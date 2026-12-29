import Reference.Validity.ScopeTupleCases
import Reference.Validity.ScopeTupleOwned

/-! Distinguish the generic bound from a direct using head. Two lends share a period when entered directly. Neither provides an ordinary Scope witness. On a genuine tuple of scopes, two equal permission types still require distinct live sources for moves. -/
namespace Reference.Validity.ScopeTupleWitness
open ScopeTupleCases ScopeTupleTree ScopeTupleDerive ScopeTupleCall
open EntryCases (counter)

-- spec: gen.scope.tuple core.check.enter.tuple
def two : List (Tree Nat) := [.leaf 4,.leaf 4]

-- spec: gen.scope.tuple core.check.enter.tuple
theorem abstractPair :
    (builtin table two).check (.bound .shared) =
      .ok (.tuple [.leaf ⟨0,counter⟩,.leaf ⟨0,counter⟩]) := by
  rw [Stage.accepts]
  refine ⟨rfl,?_,?_⟩
  · apply Shaped.tuple (by decide)
    simp only [two,List.forall_mem_cons,List.not_mem_nil]
    exact ⟨.leaf ⟨⟨0,counter⟩,rfl,rfl,rfl⟩,.leaf ⟨⟨0,counter⟩,rfl,rfl,rfl⟩,fun _ h => h.elim⟩
  · simp only [two,project,List.map_cons,List.map_nil]; rfl

-- spec: gen.scope.tuple core.check.enter.tuple
theorem no_lending_pair :
    (builtin table [.leaf 6,.leaf 6]).check (.bound .shared) = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,h⟩
  obtain ⟨d,_,a,_,b⟩ := component _ h
    (At.child (i := 0) (t := .leaf 6) rfl .here)
  cases Option.some.inj (show some (Instance.mk 1 EntryCases.read) = some d from a)
  cases b

-- spec: gen.scope.tuple core.check.enter.tuple
theorem not_scopes :
    (builtin table [.leaf 3,.leaf 3]).check (.bound .shared) = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,h⟩
  obtain ⟨_,_,a,_⟩ := component _ h (At.child (i := 0) (t := .leaf 3) rfl .here)
  cases a

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.head
theorem direct :
    let policy := PeriodSchedule.Policy.mk PeriodSchedule.forward PeriodSchedule.forward
    let kinds := [AliasKeys.Component.during 8,.during 8]
    (ScopeTupleMode.stage policy kinds).check .builtin = .error () ∧
    (ScopeTupleMode.stage policy kinds).check .direct = .ok (PeriodSchedule.plan policy kinds) ∧
    (PeriodSchedule.plan policy kinds).permissions = [.period 8] := ⟨rfl,rfl,rfl⟩

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
def stock : ScopeTupleDebit.Store
  | 1 | 2 | 3 => some 42
  | _ => Option.none

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
def payWith (n : Nat) : Cell :=
  let x := cell 2 30
  {x with stop := {x.stop with payment := ⟨some ⟨42,n⟩,.move⟩}}

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
def result (s : ScopeTupleDebit.Store) (n : Nat) : Except Unit (List (Option Nat)) := do
  let (_,after) ← ScopeTupleOwned.check context s [.leaf (cell 1 20),.leaf (payWith n)]
  return [after 1,after 2,after 3]

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem consumed :
    result stock 2 = .ok [none,none,some 42] ∧
    result stock 3 = .ok [none,some 42,none] ∧
    result stock 1 = .error () ∧ result (ScopeTupleDebit.erase stock 2) 2 = .error () := by
  simp only [result,ScopeTupleOwned.check,ScopeTupleOwned.bindings,leaves,
    ScopeTupleProgram.compile,permits,ScopeTupleLocate.walk,List.map_cons,List.map_nil,
    ScopeTupleResults.bind,project]
  exact ⟨rfl,rfl,rfl,rfl⟩

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem recovered :
    let e := EntryStore.path (some ([],⟨42,2⟩))
    e.check [.relay ⟨42,3⟩] = .ok (some ([],⟨42,3⟩)) ∧
      result (ScopeTupleDebit.erase stock 2) 3 = .ok [none,none,none] := by
  simp only [result,ScopeTupleOwned.check,ScopeTupleOwned.bindings,leaves,
    ScopeTupleProgram.compile,permits,ScopeTupleLocate.walk,List.map_cons,List.map_nil,
    ScopeTupleResults.bind,project]
  exact ⟨rfl,rfl⟩

end Reference.Validity.ScopeTupleWitness
