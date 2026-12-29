import Reference.Validity.StmtBlock
import Reference.Validity.StmtFinish
import Reference.Validity.VersionRead

/-! Projections of the mixed proof block programs. Keys 1 and 2 denote the propositions learned for n and y, 3 the equality returned by keep, 4 a reflexive equality and 5 False. The two versions of the mutable assignment have keys 6 and 7. Contributions are already checked expression outputs. This is a test of their scope and use, independent of arithmetic proof search. -/
namespace Reference.Validity.StmtMixed
open StmtBlock
open StmtExamples (stmt calls value)

-- spec: ops.statement.result logic.facts.exits
def test (steps : List Action) := (StmtBlock.stage steps).check [[]]

-- spec: ops.statement.result logic.facts.exits
theorem keep :
    test [.enter,.gives [3],.gives [1],.leave [1],.use [1]] = .ok [[1]] := rfl

-- spec: ops.statement.result logic.facts.exits
theorem learn :
    test [.enter,.gives [1],.leave [1],.use [1]] = .ok [[1]] := rfl

-- spec: ops.statement.result logic.facts.exits
theorem selected :
    stmt .tail .other [value 7,value 7] = .ok [⟨value 7,[]⟩,⟨value 7,[]⟩] ∧
    test [.enter,.gives [1],.leave [1],.use [1]] = .ok [[1]] := ⟨rfl,learn⟩

-- spec: ops.statement.result logic.facts.exits
theorem local_loop :
    stmt .bare .unit [⟨.normal .unit,0⟩] = .ok [⟨⟨.normal .unit,0⟩,[]⟩] ∧
    test [.enter,.enter,.leave [],.gives [1],.leave [1],.use [1]] = .ok [[1]] :=
  ⟨rfl,rfl⟩

-- spec: ops.statement.result logic.facts.exits
theorem branches :
    stmt .tail .proof [⟨.exits 0,0⟩,value 1] =
      .ok [⟨⟨.exits 0,0⟩,[]⟩,⟨value 1,[]⟩] ∧
    test [.enter,.gives [1],.leave [1],.use [1]] = .ok [[1]] := ⟨rfl,learn⟩

-- spec: ops.statement.result logic.facts.exits
theorem nested :
    test [.enter,.gives [3],.enter,.gives [1],.leave [1],.leave [1],.use [1]] =
      .ok [[1]] := rfl

-- spec: ops.statement.result logic.facts.exits
theorem assigned :
    test [.enter,.gives [6],.leave [6],.use [6]] = .ok [[6]] := rfl

-- spec: ops.statement.result logic.facts.exits
theorem rebound :
    test [.enter,.gives [1],.leave [1],.enter,.enter,.gives [3],.use [1],
      .leave [1],.leave [1],.use [1]] = .ok [[1,1]] := rfl

-- spec: ops.statement.result logic.facts.exits
theorem conjunction :
    test [.enter,.gives [1],.gives [2],.leave [2,1],.use [1]] = .ok [[2,1]] := rfl

-- spec: ops.statement.result logic.facts.exits
theorem reflexive :
    test [.enter,.gives [4],.leave [4],.use [4]] = .ok [[4]] := rfl

-- spec: ops.statement.result logic.facts.exits
theorem discarded :
    stmt .runningSemi .proof [value 1] = .ok [⟨⟨.normal .unit,0⟩,[.plain 1]⟩] ∧
    test [.enter,.gives [1],.use [1],.leave []] = .ok [[]] :=
  ⟨StmtCheck.proof calls 1 0,rfl⟩

-- spec: ops.statement.result logic.facts.exits
theorem wrong_inside :
    test [.enter,.use [5],.gives [1],.leave [1]] = .error () := rfl

-- spec: ops.statement.result logic.facts.exits
theorem one_arm :
    test [.enter,.enter,.gives [3],.gives [1],.use [1],.leave [],.leave [1]] =
      .error () ∧ test [.enter,.enter,.leave [],.leave [1]] = .error () := ⟨rfl,rfl⟩

-- spec: ops.statement.result logic.facts.exits
theorem bad_tail :
    test [.enter,.gives [3],.leave [5]] = .error () := rfl

-- spec: ops.statement.result logic.facts.exits
theorem different :
    test [.enter,.gives [1],.gives [4],.leave [4],.use [1]] = .error () := rfl

-- spec: ops.statement.result logic.facts.exits
theorem closed :
    test [.enter,.enter,.gives [3],.gives [1],.leave [1],.leave [],.use [1]] =
      .error () := rfl

-- spec: ops.statement.result logic.facts.exits
theorem lost :
    test [.enter,.gives [1],.use [1],.leave [],.use [1]] = .error () := rfl

-- spec: ops.statement.result logic.facts.exits
theorem stale (v : VersionPath.Versions) (p : VersionPath.Place) :
    VersionRead.read v (.ref p) ≠ VersionRead.read (VersionPath.write p v) (.ref p) ∧
    test [.enter,.gives [6],.leave [6],.use [7]] = .error () := by
  refine ⟨?_,rfl⟩
  intro eq
  have same := (VersionRead.current ..).mp eq p (.head _)
  rw [VersionPath.self] at same
  exact Nat.ne_of_lt (Nat.lt_succ_self _) same

-- spec: ops.statement.result logic.facts.exits
theorem old_copy (v : VersionPath.Versions) (n x : VersionPath.Place)
    (independent : ¬ VersionPath.Overlap x n) :
    VersionRead.read (VersionPath.run v [x]) (.ref n) = VersionRead.read v (.ref n) ∧
    test [.enter,.gives [1],.leave [1],.use [1]] = .ok [[1]] := by
  refine ⟨(VersionRead.survives ..).mpr ?_,learn⟩
  simpa [VersionRead.refs] using independent

end Reference.Validity.StmtMixed
