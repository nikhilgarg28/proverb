import Reference.Validity.WrittenLoopCases
import Reference.Validity.LoopExitCases

/-! The guard is established at the false exit, after previous laps.
It has a different lifetime from a fact brought in at the top. Other
controls isolate effects that do not need a source-level decision. -/
namespace Reference.Validity.WrittenExtra
open WrittenBlock WrittenRoute WrittenLoop WrittenStatus WrittenLoopCases
open JoinFactExamples (name place anyScope)
open LoopExitCases (disj)
open LoopExitGuard (tree)
open JoinFactWhile (falseEdge negated)
open LoopExitUse (useAt)

-- spec: elab.loop.writes logic.facts.loop-exit
def neg := negated (tree disj)

-- spec: elab.loop.writes logic.facts.loop-exit
def onExit (n : Nat) := useAt anyScope disj
  ⟨[falseEdge (tree disj) [.write (place n)],⟨.back,[.write (place 1)]⟩],[],.neg disj⟩

-- spec: elab.loop.writes logic.facts.loop-exit
theorem fresh :
    assess ⟨⟨0,.whileDo skip (set 3),set 1⟩,neg,.entered,.atFalse⟩ = .lost ∧
    status (scan neg (set 3)) = .known ∧ onExit 3 = .ok () := ⟨rfl,rfl,rfl⟩

-- spec: elab.loop.writes logic.facts.loop-exit
theorem invalidated :
    status (scan neg (set 1)) = .lost ∧ onExit 1 = .error .unavailable := ⟨rfl,rfl⟩

-- spec: elab.loop.writes
def inner (e : Exit) := plain (change e)

-- spec: elab.loop.writes
def outer (e : Exit) : Loop := ⟨1,.whileDo skip skip,nested (inner e)⟩

-- spec: elab.loop.writes
theorem labels :
    assess ⟨inner (.again 1),small,.entered,.top⟩ = .known ∧
    assess ⟨outer (.again 1),small,.entered,.top⟩ = .lost ∧
    assess ⟨outer (.leave 1),small,.entered,.top⟩ = .known ∧
    assess ⟨outer (.leave 1),small,.entered,.after⟩ = .lost ∧
    assess ⟨outer .returning,small,.entered,.after⟩ = .known := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: elab.loop.writes
theorem cleanup :
    assess ⟨plain (.scope (.jump (.again 0)) [.drop [place 1]]),small,.entered,.top⟩ = .lost ∧
    assess ⟨plain (.scope (.jump (.leave 0)) [.leaveUsing [place 1]]),small,.entered,.after⟩ =
      .lost ∧
    ⟨.returning,false⟩ ∈ scan small (.scope (.jump .returning) [.drop [place 1]]) ∧
    assess ⟨plain (.scope (.jump .returning) [.drop [place 1]]),small,.entered,.top⟩ = .known :=
  ⟨rfl,rfl,List.mem_cons_self,rfl⟩

-- spec: elab.loop.writes
theorem no_exit :
    assess ⟨plain (set 1),small,.entered,.after⟩ = .unreachable ∧
    assess ⟨plain skip,small,.entered,.atFalse⟩ = .unreachable ∧
    assess ⟨count (.followed (set 1) .dead),small,.entered,.after⟩ = .known ∧
    assess ⟨count (.followed (.jump .returning) (set 1)),small,.entered,.top⟩ = .known :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: elab.loop.writes
theorem propagate :
    assess ⟨count (.branch skip (change .returning)),small,.entered,.top⟩ = .known ∧
    assess ⟨count (.followed (set 1) (.branch skip (.jump .returning))),small,.entered,.top⟩ =
      .lost := ⟨rfl,rfl⟩

-- spec: elab.loop.writes logic.version
theorem fields :
    assess ⟨count (.action [.observe (place 1),.shared (place 1),.move ⟨1,[0]⟩]),
      .ref ⟨1,[1]⟩,.entered,.top⟩ = .known ∧
    assess ⟨count (.action [.move ⟨1,[0]⟩]),name 1,.entered,.top⟩ = .lost ∧
    assess ⟨count (.action [.lend .closure (place 1)]),.ref ⟨1,[1]⟩,.entered,.top⟩ =
      .lost := ⟨rfl,rfl,rfl⟩

end Reference.Validity.WrittenExtra
