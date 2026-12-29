import Reference.Validity.LoopExitCarry

/-! Examples that check a proof before a join or at a private
statement, including losing the invariant when no assignment remains.
Opaque calls to same give current component facts. A stale named proof
cannot be substituted for a fresh one. -/
namespace Reference.Validity.LoopExitEarlier
open LoopExitKept LoopExitCarry JoinFactExamples JoinFactFresh JoinFactLoop JoinFactMerge
open VersionPath VersionRead JoinFactPath

-- spec: logic.facts.loop-exit
def zero : Versions := fun _ => 0

-- spec: logic.facts.loop-exit
def entry (p : Fact) : Supply := ⟨zero,[],read zero p⟩
-- spec: logic.facts.loop-exit
def flag := both 41 (name 1) (name 1)
-- spec: logic.facts.loop-exit
def num := both 42 (name 2) (name 2)
-- spec: logic.facts.loop-exit
def template := both 43 flag num
-- spec: logic.facts.loop-exit
def update := [place 2,place 1]
-- spec: logic.facts.loop-exit
def leave := Path.mk .broken (some update) []
-- spec: logic.facts.loop-exit
def again := Path.mk .back (some update) [place 3]

-- spec: logic.facts.loop-exit
def loop (p : Fact) (rs : List Path) := check p (entry p) rs

/-- A declaration not assigned in the loop supplies ordinary incoming
facts. The conjunction has already been projected to its components. -/
-- spec: logic.kept.loop logic.facts.loop-exit logic.facts.exits
theorem absent :
    let rs := [Path.mk .broken none update,Path.mk .back none (update ++ [place 3])]
    let ctx := {anyScope with before := [template,flag,num]}
    assigns rs = false ∧ loop template rs = .ok () ∧
    available (top ctx (rs.map edge)) num = false := ⟨rfl,rfl,rfl⟩

-- spec: logic.kept.loop logic.facts.loop-exit logic.facts.exits
theorem maintained :
    let rs := [leave,again,leave]
    loop template rs = .ok () ∧
    ∃ t, install template anyScope (input template (entry template) rs) = .ok t ∧
      available t template = true := by
  exact ⟨rfl,body _ _ _ _ rfl rfl⟩

-- spec: logic.kept.loop logic.facts.loop-exit logic.kept logic.version
theorem old :
    fits template ⟨zero,update,read zero template⟩ = false ∧
    fits template ⟨zero,update,read (VersionPath.run zero update) template⟩ = true :=
  ⟨rfl,rfl⟩

-- spec: logic.kept.loop logic.facts.loop-exit logic.kept logic.version
theorem extra_write :
    let u := VersionPath.run zero update
    fits flag ⟨u,[place 1],read u flag⟩ = false ∧
    fits num ⟨u,[place 1],read u num⟩ = true ∧
    fits template ⟨u,[place 1],read u template⟩ = false := ⟨rfl,rfl,rfl⟩

-- spec: logic.facts.loop-exit
def one (n : Nat) : Fact := .app (.rigid 44) (name n)
-- spec: logic.facts.loop-exit
def other (n : Nat) : Fact := .app (.rigid 45) (name n)

-- spec: logic.facts.loop-exit
def atReturn (assigned : Fact) :=
  let v := write (place 1) zero
  decide (read v assigned = read v (one 2))

-- spec: logic.facts.loop-exit ops.loop
theorem matching :
    atReturn (one 2) = true ∧
    (JoinFactLoop.stage anyScope).check [⟨.returned,[.write (place 1)]⟩,⟨.returned,[]⟩] =
      .ok none := ⟨rfl,rfl⟩

-- spec: logic.facts.loop-exit ops.loop
theorem changed : atReturn (other 2) = false := rfl

-- spec: logic.facts.loop-exit
def privateCall : Edge := ⟨.broken,[.learn .localStatement (.rigid 46)]⟩

-- spec: logic.facts.loop-exit ops.loop logic.facts.exits
theorem leaves :
    (JoinFactLoop.stage anyScope).check [privateCall,privateCall] =
      .ok (some (collect (top anyScope [privateCall,privateCall])
        anyScope.scope [privateCall,privateCall])) := rfl

-- spec: logic.facts.loop-exit ops.loop logic.facts.exits
theorem confined :
    (JoinFactWhile.stage anyScope (.rigid 46)).check [privateCall,privateCall] =
      .error () := rfl

end Reference.Validity.LoopExitEarlier
