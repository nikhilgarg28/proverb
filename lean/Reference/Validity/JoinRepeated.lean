import Reference.Validity.JoinFactExamples
import Reference.Validity.JoinHistoryCases

/-! Nested branches work with the output of the preceding merge.
A private statement contributes no fact to the next merge even if
the same call was made on every arm. The facts here use resolved
identities, including the binder of each result. -/
namespace Reference.Validity.JoinRepeated
open JoinFactFresh JoinFactMerge JoinFactPath JoinCandidates
open JoinFactExamples (place name both)

-- spec: elab.join logic.facts.exits
def shared (before : List Fact) (xs : List Edge) :=
  issue ⟨before,[],[]⟩ (fun _ => true) xs

-- spec: elab.join
def branch (p : Fact) : Edge := ⟨.branch,[.learn .condition p]⟩

-- spec: elab.join
def result (binder value : Nat) := both 1 (name binder) (.rigid value)

-- spec: elab.join
def choose (k l r : Nat) := [branch (result k l),branch (result k r)]

-- spec: elab.join
def selfEq (k : Nat) := both 1 (name k) (name k)

-- spec: elab.join
def test (k : Nat) (v : Bool) := both 1 (name k) (.rigid (if v then 1 else 0))

-- spec: elab.join
def stop : Edge := ⟨.returned,[]⟩

-- spec: elab.join
def hidden (p : Fact) : Edge := ⟨.branch,[.learn .localStatement p]⟩

-- spec: elab.join logic.facts.exits
theorem returning :
    (shared [] (choose 1 7 9) >>= fun first =>
      shared (selfEq 1 :: first) [stop,branch (test 2 false)]) =
        some [selfEq 1,test 2 false] := rfl

-- spec: elab.join logic.facts.exits
theorem terminal :
    shared [selfEq 1] [stop,stop] = none ∧
    shared [selfEq 1] [stop,branch (test 2 false)] = some [selfEq 1,test 2 false] := ⟨rfl,rfl⟩

-- spec: elab.join
def prior := both 1 (name 3) (name 1)

-- spec: elab.join logic.facts.exits
theorem copied :
    (shared [] (choose 1 7 9) >>= fun first =>
      shared (prior :: first) (choose 4 13 17)) = some [prior] := rfl

-- spec: elab.join logic.facts.exits
theorem shadow :
    shared [selfEq 1] [branch (test 7 true),branch (test 7 false)] = some [selfEq 1] ∧
    test 7 true ≠ test 2 true := ⟨rfl,by decide⟩

-- spec: elab.join logic.facts.exits
theorem nested :
    (shared [] (choose 3 7 9) >>= fun inner =>
      shared [] [⟨.branch,inner.map (.learn .promised)⟩,branch (result 1 13)]) =
        some [] := rfl

-- spec: elab.join logic.facts.exits
theorem repeated :
    (shared [] (choose 1 7 9) >>= fun first =>
      shared (selfEq 1 :: first) (choose 3 13 17) >>= fun inner =>
      shared (selfEq 1 :: first) [⟨.branch,inner.map (.learn .promised)⟩,
        branch (result 2 19)]) = some [selfEq 1] := rfl

-- spec: elab.join logic.facts.exits
theorem both_private :
    shared [] [hidden (name 1),hidden (name 1)] = some [] := rfl

-- spec: elab.join logic.facts.exits
theorem nested_private :
    (shared [] [hidden (name 0),hidden (name 0)] >>= fun inner =>
      shared [] [⟨.branch,inner.map (.learn .promised)⟩,hidden (name 0)]) = some [] := rfl

-- spec: elab.join logic.facts.exits logic.version
theorem copied_then_written :
    shared [prior] [⟨.branch,[.learn .currentValue (result 1 13),.write (place 1)]⟩,
      ⟨.branch,[.learn .currentValue (result 1 17),.write (place 1)]⟩] = some [] ∧
    VersionRead.read (fun _ => 0) prior ≠
      VersionRead.read (VersionPath.write (place 1) (fun _ => 0)) prior := ⟨rfl,by decide⟩

-- spec: elab.join logic.facts.exits
theorem opposite :
    shared [] [⟨.returned,[.learn .condition (test 2 true)]⟩,branch (test 2 false)] =
      some [test 2 false] ∧ test 2 true ≠ test 2 false := ⟨rfl,by decide⟩

-- spec: elab.join logic.facts.exits
theorem sibling_arm :
    let p := both 8 (name 1) (name 2)
    let touched := Edge.mk .branch [.write (place 1)]
    let untouched := Edge.mk .branch [.write (place 3)]
    shared [p] [touched] = some [] ∧ shared [p] [untouched] = some [p] ∧
      shared [p] [touched,untouched] = some [] ∧
      shared [p] [touched,untouched,untouched] = some [] := ⟨rfl,rfl,rfl,rfl⟩

-- spec: elab.join logic.facts.exits
theorem generic :
    (shared [] [branch (both 1 (name 1) (name 3)),branch (both 1 (name 1) (name 4))] >>=
      fun first => shared (selfEq 2 :: first)
        [⟨.branch,[.learn .promised (both 1 (name 2) (name 1))]⟩]) =
      some [selfEq 2,both 1 (name 2) (name 1)] := rfl

end Reference.Validity.JoinRepeated
