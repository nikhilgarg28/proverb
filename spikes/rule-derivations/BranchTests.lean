import BranchSemantics

namespace Ground.Branch.Tests
open Local (Kind)
open Block (act seq branch)

-- The third slot carries an independent obligation through every join.
abbrev B := Block 3
def moved : B := .seq (.act (.init 0 11)) (.act (.transfer 0 1))
def choose : B := branch 0 (act (.init 0 42)) (act (.init 0 91))
def maybeMove : B := seq (act (.init 0 11))
  (branch 0 (act (.transfer 0 1)) (act (.read 0)))
def nested : B := seq (act (.init 2 55)) (branch 1 maybeMove (act (.read 2)))

inductive Verdict where
  | ok (events : List (Event 3))
  | fail (why : Fault)
  | invalidCore
  deriving DecidableEq, Repr

def test (k : Kinds 3) (p : B) (g : Choices := fun _ => true) : Verdict :=
  match (compile k).check p with
  | .error (.inl e) => .fail e
  | .error (.inr _) => .fail .linearExit
  | .ok code =>
    match verify k (live (empty 3)) code with
    | some endState => if (List.finRange 3).any endState then .invalidCore
        else .ok (run g (fun i => 400 + i.val) (erase k code)).2
    | none => .invalidCore

def managed : Kinds 3 := fun _ => .managed
def linear : Kinds 3 := fun _ => .linear
def plain : Kinds 3 := fun _ => .plainMove
def copy : Kinds 3 := fun _ => .copy

#guard test plain (seq choose (act (.pass 0))) == .ok [.passed 0 42]
#guard test plain (seq choose (act (.pass 0))) (fun _ => false) == .ok [.passed 0 91]
#guard test linear (seq choose (act (.pass 0))) == .ok [.passed 0 42]
#guard test managed moved == .ok [.dropped 1 11]
#guard test managed (seq moved (act (.read 0))) == .fail .operation
#guard test copy (seq moved (seq (act (.pass 0)) (act (.pass 1)))) ==
  .ok [.passed 0 11, .passed 1 11]
#guard test plain (act (.transfer 0 1)) == .fail .operation
#guard test copy (seq choose (act (.transfer 0 0))) == .fail .operation
#guard test (put managed 1 .linear) moved == .fail .operation
#guard test linear moved == .fail .linearExit
#guard test linear (seq moved (act (.pass 1))) == .ok [.passed 1 11]
#guard test linear maybeMove == .fail .linearJoin
#guard test plain maybeMove == .ok []
#guard test plain (seq maybeMove (act (.read 1))) == .fail .operation
#guard test plain (seq maybeMove (act (.init 1 22))) == .fail .operation
#guard test managed (seq maybeMove (act (.read 0))) == .fail .operation
#guard test managed nested == .ok [.dropped 1 11, .dropped 2 55]
#guard test managed nested (· == 1) == .ok [.dropped 0 11, .dropped 2 55]
#guard test managed nested (· == 0) == .ok [.dropped 2 55]
#guard test managed (seq choose (act (.init 1 3))) == .ok [.dropped 1 3, .dropped 0 42]
#guard test managed (branch 0 choose (act (.pass 2))) == .fail .operation
#guard test plain (seq choose (act (.init 0 2))) == .fail .operation

-- Direct instructions bypass the source checker.
#guard (verify linear (fun _ => true) (.seal (fun _ => true))).isNone
#guard (verify managed (fun _ => false) (.branch 0 (.act (.init 0 3)) (.act (.init 1 4)))).isNone
#guard (verify copy (fun _ => false) (.act (.read 1))).isNone

end Ground.Branch.Tests
