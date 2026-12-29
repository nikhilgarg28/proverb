import Reference.Validity.KeptProofProgram

/-! Finite tables supply the discharged formation obligations and
propositions proved at each source point. Assignment still has to select
the right statement from these tables at its current versions. -/
namespace Reference.Validity.KeptProofCases
open KeptProofWalk KeptProofSupply KeptProofInit KeptProofJoin KeptProofProgram
open JoinFactExamples JoinFactFresh LoopExitLocals LoopExitEarlier VersionRead VersionPath

-- spec: logic.kept
def lookup (facts : List Statement) (g : Statement) : Except Unit Unit :=
  if facts.any (· == g) then .ok () else .error ()

-- spec: logic.kept
theorem found (facts : List Statement) (g : Statement) (u : Unit) :
    lookup facts g = .ok u ↔ g ∈ facts := by
  cases u
  simp [lookup,List.any_eq_true]

-- spec: logic.kept
def table (facts : List Statement) : Judge :=
  Stage.ofDecision (lookup facts) (fun g _ => g ∈ facts) (found facts)

-- spec: logic.kept
def seen (p : Fact) (ws : List Nat) := read (VersionPath.run zero (ws.map place)) p

-- spec: logic.kept
def available (p : Fact) (wss : List (List Nat)) : Evidence :=
  let j := table (wss.map (seen p))
  ⟨j,.hole j⟩

-- spec: logic.kept
def written (p : Fact) : Decl := ⟨true,false,some p,available p [[]]⟩

-- spec: logic.kept
def useAt (p : Fact) (arms : List Arm) (tail : List Action := []) :=
  KeptProofProgram.run zero ⟨written p,arms,tail⟩

-- spec: logic.kept
def set (n : Nat) := Action.write (place n)

-- spec: logic.kept
def reset (p : Fact) (writes : List Nat) := Action.refresh (available p [writes])

-- spec: logic.kept
def next (p : Fact) : Arm := ⟨[set 1,reset p [1]],true⟩

-- spec: logic.kept
def stay : Arm := ⟨[],true⟩

-- spec: logic.kept
def stale : Arm := ⟨[set 1],true⟩

-- spec: logic.kept
theorem written_loop :
    declare zero {(written reflexive) with acrossIterations := true} = .ok reflexive ∧
    declare zero {(written reflexive) with mutable := false} = .error () ∧
    declare zero {(written reflexive) with annotation := none} = .error () ∧
    declare zero ⟨true,true,none,table [seen reflexive []],.term (seen reflexive [])⟩ =
      .error () := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.kept elab.join
theorem generic :
    useAt flag [next flag,next flag,next flag] [ .useCurrent,set 1,reset flag [1,1] ] =
      .ok (some flag) ∧
    useAt reflexive [next reflexive] = .ok (some reflexive) := ⟨rfl,rfl⟩

-- spec: logic.kept
theorem shadow :
    useAt reflexive [⟨[set 2,reset reflexive []],true⟩] = .ok (some reflexive) ∧
    useAt reflexive [stay] [set 1,reset reflexive [1]] = .ok (some reflexive) :=
  ⟨rfl,rfl⟩

-- spec: logic.kept
theorem arms :
    useAt reflexive [next reflexive,stay] = .ok (some reflexive) ∧
    useAt reflexive [next reflexive,next reflexive] = .ok (some reflexive) ∧
    useAt reflexive [next reflexive,next reflexive,next reflexive] = .ok (some reflexive) ∧
    useAt reflexive [next reflexive,next reflexive] [set 1,reset reflexive [1,1]] =
      .ok (some reflexive) := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.kept
theorem leaving :
    useAt reflexive [next reflexive,⟨[set 1],false⟩] = .ok (some reflexive) ∧
    useAt reflexive [⟨[set 1],false⟩] = .ok none ∧
    useAt oneClaim [stay,⟨[set 1,reset oneClaim []],false⟩] = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.kept elab.join
theorem before_copy :
    let old := seen reflexive []
    let v := write (place 1) zero
    useAt reflexive [next reflexive,next reflexive] = .ok (some reflexive) ∧
    discharge old (.term old) = .ok () ∧
    discharge (read v reflexive) (.term old) = .error .typeMismatch ∧
    discharge (read v reflexive) (.hole (table [read v reflexive])) = .ok () :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.kept elab.join
theorem outdated :
    useAt reflexive [stale] = .error () ∧
    useAt reflexive [next reflexive,next reflexive] [set 1] = .error () ∧
    useAt reflexive [next reflexive] [.useCurrent,set 1,.useCurrent] = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.kept elab.join
theorem not_provable :
    let v := write (place 1) zero
    let e := Evidence.mk (table [read v oneClaim]) (.hole (table [seen oneClaim []]))
    walk oneClaim ⟨zero,zero⟩ [set 1,.refresh e] = .error .unproved ∧
    useAt oneClaim [⟨[set 1,.refresh e],true⟩,stay] = .error () := ⟨rfl,rfl⟩

end Reference.Validity.KeptProofCases
