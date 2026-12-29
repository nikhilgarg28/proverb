import Reference.Validity.WrittenCarry
import Reference.Validity.CarryCases

/-! The queried value is local 1. Local 2 is the unrelated counter.
An indexing case queries the outer index bound in the inner loop. -/
namespace Reference.Validity.WrittenLoopCases
open WrittenBlock WrittenRoute WrittenLoop WrittenStatus JoinFactExamples

-- spec: elab.loop.writes
def bound := both 20 (name 1) (.rigid 10)
-- spec: elab.loop.writes
def small := both 20 (name 1) (.rigid 2)
-- spec: elab.loop.writes
def skip : Block := .action []
-- spec: elab.loop.writes
def set (n : Nat) : Block := .action [.assign (place n)]
-- spec: elab.loop.writes
def change (e : Exit) : Block := .followed (set 1) (.jump e)
-- spec: elab.loop.writes
def maybe (x : Block) : Block := .branch x skip
-- spec: elab.loop.writes
def count (x : Block) (test : Block := skip) (done : Block := skip) : Loop :=
  ⟨0,.whileDo test done,(.followed x (set 2))⟩
-- spec: elab.loop.writes
def plain (x : Block) : Loop := ⟨0,.plain,x⟩
-- spec: elab.loop.writes
def forEach (x : Block) (head : Block := skip) (step : Block := skip) : Loop :=
  ⟨0,.forIn head step skip,x⟩
-- spec: elab.loop.writes
def lend : Block := .action [.lend .call (place 1)]
-- spec: elab.loop.writes
def returning := count (maybe (change .returning))
-- spec: elab.loop.writes
def breaking := count (maybe (change (.leave 0)))

-- spec: elab.loop.writes
theorem returned :
    assess ⟨returning,small,.entered,.atFalse⟩ = .known ∧
    assess ⟨returning,small,.entered,.after⟩ = .known := ⟨rfl,rfl⟩
-- spec: elab.loop.writes
theorem indexing : assess ⟨returning,bound,.entered,.body⟩ = .known := rfl
-- spec: elab.loop.writes
theorem break_header : assess ⟨breaking,small,.entered,.body⟩ = .known := rfl
-- spec: elab.loop.writes
theorem from_for :
    assess ⟨forEach (maybe (change .returning)),small,.beforeHead,.body⟩ = .known := rfl
-- spec: elab.loop.writes elab.join
theorem inside_if :
    assess ⟨plain (maybe (maybe (change .returning))),small,.entered,.body⟩ = .known := rfl
-- spec: elab.loop.writes elab.join
theorem match_arm :
    assess ⟨plain (.branch (maybe (change (.leave 0))) skip),small,.entered,.body⟩ =
      .known := rfl
-- spec: elab.loop.writes
theorem once :
    assess ⟨plain (change .returning),small,.entered,.body⟩ = .known ∧
    assess ⟨plain (change .returning),small,.entered,.after⟩ = .unreachable := ⟨rfl,rfl⟩

-- spec: elab.loop.writes elab.join
theorem literal_false :
    assess ⟨count (maybe (set 1)),small,.entered,.body⟩ = .lost := rfl
-- spec: elab.loop.writes
theorem break_exit :
    assess ⟨breaking,small,.entered,.after⟩ = .lost ∧
    assess ⟨breaking,small,.entered,.atFalse⟩ = .known := ⟨rfl,rfl⟩
-- spec: elab.loop.writes
theorem stale_index :
    assess ⟨count (maybe (maybe (set 1))),bound,.entered,.body⟩ = .lost := rfl
-- spec: elab.loop.writes
theorem first_test :
    assess ⟨count (.jump .returning) lend,small,.entered,.top⟩ = .known ∧
    assess ⟨count (.jump .returning) lend,small,.entered,.body⟩ = .lost ∧
    assess ⟨count (.jump .returning) lend,small,.entered,.atFalse⟩ = .lost := ⟨rfl,rfl,rfl⟩
-- spec: elab.loop.writes
theorem continued :
    assess ⟨count (.followed (set 2) (maybe (change (.again 0)))),small,.entered,.body⟩ =
      .lost := rfl
-- spec: elab.loop.writes
theorem else_write :
    assess ⟨count skip skip (set 1),small,.entered,.atFalse⟩ = .known ∧
    assess ⟨count skip skip (set 1),small,.entered,.after⟩ = .lost := ⟨rfl,rfl⟩
-- spec: elab.loop.writes
theorem for_head :
    assess ⟨forEach (.jump .returning) lend,small,.beforeHead,.body⟩ = .lost ∧
    assess ⟨forEach (.jump .returning) lend,small,.entered,.body⟩ = .known ∧
    assess ⟨forEach (.jump .returning) skip lend,small,.entered,.body⟩ = .lost := ⟨rfl,rfl,rfl⟩
-- spec: elab.loop.writes
theorem inner_break :
    assess ⟨⟨1,.whileDo skip skip,nested breaking⟩,small,.entered,.body⟩ = .lost := rfl
-- spec: elab.loop.writes logic.kept.loop
theorem assigned_on_return :
    assess ⟨returning,small,.entered,.top⟩ = .known ∧
    WrittenCarry.inspect CarryCases.family (⟨returning,small,.entered,.top⟩,
      { CarryCases.good with
        entry := CarryCases.here [] [1] 10
        edges := [CarryCases.same,{CarryCases.leave with exit := .returned}] }) =
      .error .entryMismatch := ⟨rfl,rfl⟩
-- spec: elab.loop.writes
theorem unused_loan :
    assess ⟨count (.action [.lend .alias (place 1)]),small,.entered,.body⟩ = .lost := rfl

end Reference.Validity.WrittenLoopCases
