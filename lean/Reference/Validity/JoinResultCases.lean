import Reference.Validity.JoinRepeated

/-! Project the shared-result examples onto their resolved equality
sites. Constructors and payload references are rigid terms. When
matching the input and the reconstruction, equality at a jump uses
the branch's constructor equation. The shared result has a single
identity after the merge. -/
namespace Reference.Validity.JoinResultCases
open JoinFactFresh JoinFactMerge JoinRepeated
open JoinFactExamples (both name)

-- spec: elab.join
def equality : Fact := both 1 (name 0) (name 1)

-- spec: elab.join
def reconstruct (scrutinee returned : Fact) : Edge :=
  ⟨.branch,if scrutinee = returned then [.learn .currentValue equality] else []⟩

-- spec: elab.join logic.facts.exits
theorem matched (a b : Fact) :
    shared [] [reconstruct a b] = some [equality] ↔ a = b := by
  by_cases h : a = b
  · subst b; simp only [reconstruct,ite_true]; exact iff_of_true rfl trivial
  · rw [reconstruct,ite_eq_right h]; exact iff_of_false (by decide) h

-- spec: elab.join
def ctor (tag : Nat) (x : Fact) : Fact := .app (.rigid tag) x

-- spec: elab.join
def empty : Fact := .rigid 10

-- spec: elab.join
def one := ctor 11 (name 2)

-- spec: elab.join
def other := ctor 12 (name 2)

-- spec: elab.join
def choice (out : Fact) :=
  shared [] [reconstruct empty empty,reconstruct one out,reconstruct other other]

-- spec: elab.join logic.facts.exits
theorem rebuilt :
    choice one = some [equality] ∧
    shared [] [reconstruct empty empty,reconstruct one one] = some [equality] ∧
    shared [] [reconstruct one one,reconstruct other other] = some [equality] :=
  ⟨rfl,rfl,rfl⟩

-- spec: elab.join logic.facts.exits
theorem wrong_tag : choice other = some [] ∧ one ≠ other := ⟨rfl,by decide⟩

-- spec: elab.join logic.facts.exits
theorem wrong_payload :
    choice (ctor 11 (.rigid 7)) = some [] ∧ one ≠ ctor 11 (.rigid 7) := ⟨rfl,by decide⟩

-- spec: elab.join
def inspect (tag payload : Nat) := if tag = 0 then 0 else if tag = 1 then payload else 99

-- spec: elab.join logic.facts.exits
theorem continuation :
    (choice one >>= fun copied =>
      shared copied [reconstruct empty empty,reconstruct one one]) = some [equality] ∧
    inspect 0 0 = 0 ∧ inspect 2 7 = 99 ∧ inspect 1 42 = 42 := ⟨rfl,rfl,rfl,rfl⟩

-- spec: elab.join
def certified (otherArm : Fact) :=
  shared [both 1 (.app (.rigid 20) (name 0)) (name 0)]
    [reconstruct (name 0) (name 0),reconstruct (name 0) otherArm]

-- spec: elab.join logic.facts.exits
theorem both_paths :
    certified (name 0) = some [both 1 (.app (.rigid 20) (name 0)) (name 0),equality] := rfl

-- spec: elab.join logic.facts.exits
theorem literal :
    certified (.rigid 7) = some [both 1 (.app (.rigid 20) (name 0)) (name 0)] := rfl

end Reference.Validity.JoinResultCases
