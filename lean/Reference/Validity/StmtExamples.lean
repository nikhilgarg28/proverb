import Reference.Validity.StmtRun

/-! Statement examples. A call returns a value and a proof of a remainder bound. The continuation still has the bound. An observable state change at the call precedes any destructor effect. -/
namespace Reference.Validity.StmtExamples
open StmtGate StmtUse

-- spec: ops.statement.value
def tick (k : Nat) : Stage Nat Nat Unit :=
  Stage.ofDecision (fun s => Except.ok (ε := Unit) (s + k))
    (fun s t => t = s + k) (by intro s t; rw [Except.ok.injEq,eq_comm])

-- spec: ops.statement.value
def calls : CleanupRun.Calls Nat Nat := ⟨fun _ => tick 2,fun _ => tick 3⟩

-- spec: ops.statement.value
def value (n : Nat) (d : ScopeEnd.Duty := .plain) : Path Nat Nat :=
  ⟨.normal (.data n d),0⟩

-- spec: ops.statement.value
def stmt (p : Site) (t : Written) (paths : List (Path Nat Nat)) :=
  (StmtCheck.stage calls p).check ⟨t,paths⟩

-- spec: ops.statement.value
def halve (n : Nat) : Stage Nat (StmtRun.Result Nat Nat Prop) Unit :=
  Stage.ofDecision (fun s => Except.ok (ε := Unit)
    ⟨⟨.normal (.data (n / 2) .plain),s+1⟩,[n % 2 < 2]⟩)
    (fun s x => x = ⟨⟨.normal (.data (n / 2) .plain),s+1⟩,[n % 2 < 2]⟩ ∧ n % 2 < 2)
    (by intro s x; rw [Except.ok.injEq,eq_comm,and_iff_left (Nat.mod_lt n (by decide))])

-- spec: ops.statement.value
theorem on_purpose (n s : Nat) :
    (StmtRun.stage calls .other .ignore (halve n)).check s =
      .ok ⟨⟨⟨.normal .unit,s+1⟩,[.plain (n / 2)]⟩,[n % 2 < 2]⟩ ∧
    n % 2 < 2 :=
  by
    have lt := Nat.mod_lt n (by decide : 0 < 2)
    exact ⟨(Stage.accepts ..).mpr ⟨(fun eq => by cases eq),_,⟨rfl,lt⟩,
      .release .trivial (.plain .nil),rfl⟩,lt⟩

-- spec: ops.statement.value
theorem units :
    stmt .runningSemi .unit [⟨.normal .unit,0⟩] = .ok [⟨⟨.normal .unit,0⟩,[]⟩] ∧
    stmt .runningSemi .proof [value 1] = .ok [⟨⟨.normal .unit,0⟩,[.plain 1]⟩] ∧
    stmt .runningSemi .never [⟨.exits 3,0⟩] = .ok [⟨⟨.exits 3,0⟩,[]⟩] := ⟨rfl,StmtCheck.proof calls 1 0,rfl⟩

-- spec: ops.statement.value
theorem ordinary :
    stmt .ignore .other [value 1,value 2] =
      .ok [⟨⟨.normal .unit,0⟩,[.plain 1]⟩,⟨⟨.normal .unit,0⟩,[.plain 2]⟩] := by
  unfold stmt
  rw [Stage.accepts]
  exact ⟨(fun eq => by cases eq),.cons (.release .trivial (.plain .nil))
    (.cons (.release .trivial (.plain .nil)) .nil)⟩

-- spec: ops.statement.value
theorem conditional :
    stmt .runningSemi .other [value 3,value 4] = .error () := rfl

-- spec: ops.statement.value
theorem generic :
    stmt .runningSemi (.param 0) [⟨.normal .unit,0⟩] = .error () := rfl

-- spec: ops.statement.value
theorem result :
    stmt .runningSemi .other [value 40] = .error () := rfl

-- spec: ops.statement.value
theorem variable_result :
    stmt .runningSemi .other [value 3] = .error () ∧
    (StmtRun.stage calls .other .ignore (StmtRun.variableRead Nat Nat Nat)).check 3 =
      .ok ⟨⟨⟨.normal .unit,3⟩,[]⟩,[]⟩ := ⟨rfl,rfl⟩

-- spec: ops.statement.value ops.statement.result
theorem linear :
    stmt .ignore .other [value 1 .linear] = .error () ∧
    stmt .runningSemi .other [value 1 .linear] = .error () ∧
    stmt .tail .other [value 1 .linear] = .ok [⟨value 1 .linear,[]⟩] := by
  refine ⟨?_,rfl,rfl⟩
  exact StmtCheck.linear calls .ignore rfl _ (.head _)

-- spec: ops.statement.value ops.statement.result values.drop.call
theorem effects :
    stmt .ignore .other [⟨.normal (.data 1 .own),1⟩,⟨.normal (.data 2 .supplied),1⟩] =
      .ok [⟨⟨.normal .unit,3⟩,[.own 1]⟩,⟨⟨.normal .unit,4⟩,[.supplied 2]⟩] := by
  unfold stmt
  rw [Stage.accepts]
  exact ⟨(fun eq => by cases eq),.cons (.release .written (.own rfl .nil))
    (.cons (.release .supplied (.supplied rfl .nil)) .nil)⟩

-- spec: ops.statement.result
theorem bare :
    stmt .bare .other [value 1,value 2] = .error () ∧
    stmt .bare .unit [⟨.exits 1,0⟩,⟨.normal .unit,0⟩] =
      .ok [⟨⟨.exits 1,0⟩,[]⟩,⟨⟨.normal .unit,0⟩,[]⟩] := ⟨rfl,rfl⟩

-- spec: ops.statement.value
theorem permission : stmt .runningSemi .permission [value 0] = .error () := rfl

end Reference.Validity.StmtExamples
