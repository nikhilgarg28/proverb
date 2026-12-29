import Reference.Validity.LawReport
import Reference.Validity.ProjectedCases

/-! The two disjoint cycles in the default diagnostic example.
The edge out of the tail has no return. A known call through a
local alias has the same resolved target as a direct call. These
examples make no decision about a discarded function value. -/
namespace Reference.Validity.CycleCases
open LawTarget LawGraph LawReview LawReport
open LawCases (arg job simple ordinary)

-- spec: core.check.generic-logic
def groups : Plan :=
  simple (fun _ m => .template (some (job m 0))) ((List.range 6).map (job · 0)) fun d =>
    let m := match d with
      | 0 => 1
      | 1 => 2
      | 4 => 5
      | 5 => 4
      | _ => 0
    [.member arg m]

-- spec: core.check.generic-logic
def diagnose (p : Plan) := (build p).map (fun ds => reports ds p.keys.length)

-- spec: core.check.generic-logic
theorem twice :
    review ordinary groups = .ok false ∧ diagnose groups = .ok [0,4] := ⟨rfl,rfl⟩

-- spec: core.check.generic-logic
theorem original :
    let p := simple (fun _ _ => .implementation none (some (job 7 0)))
      [job 7 0] (fun _ => [.member arg 0])
    let source := fun d => if d = 7 then "library/trait.prvb" else "library/main.prvb"
    (diagnose p).map (fun ids => ids.filterMap fun i =>
      p.keys[i]?.map fun k => source k.decl) = .ok ["library/trait.prvb"] := rfl

-- spec: core.check.generic-logic
theorem alias_call :
    diagnose (LawCases.pair false true) = .ok [0] ∧
    diagnose (LawCases.relay arg 0) = .ok [0] := ⟨rfl,rfl⟩

-- spec: core.check.generic-logic
theorem two_traits :
    let p := simple (fun b _ => .implementation (some (job b b)) none)
      [job 0 0,job 1 1] (fun d => [.member (LawCases.fixed (1-d)) 0])
    review ordinary p = .ok false ∧ diagnose p = .ok [0] ∧
    review ordinary {p with refs := fun d => if d = 1 then [] else p.refs d} = .ok true :=
  ⟨rfl,rfl,rfl⟩

-- spec: core.check.generic-logic
def stored (count : Bool) (p : Plan) (owner : Nat) : Plan :=
  {p with refs := fun d => if d = owner && !count then [] else p.refs d}

-- spec: core.check.generic-logic
def unusedPair (count : Bool) :=
  let q := {LawCases.pair false false with keys := [job 0 0,job 1 0]}
  stored count (stored count q 0) 1

-- spec: core.check.generic-logic
theorem stored_pair (count : Bool) :
    review ordinary (unusedPair count) = .ok (!count) ∧
    build (unusedPair count) = .ok (if count then [⟨0,1,.opening⟩,⟨1,0,.opening⟩] else []) := by
  cases count <;> exact ⟨rfl,rfl⟩

-- spec: core.check.generic-logic
theorem stored_helper (count : Bool) :
    review ordinary (stored count (LawCases.relay arg 0) 1) = .ok (!count) := by
  cases count <;> rfl

-- spec: core.check.generic-logic
theorem repeated_template :
    let p := simple (fun _ _ => .implementation none (some (job 0 0)))
      [job 0 0,job 1 1] fun
      | 0 => [.helper 1 [LawCases.fixed 1]]
      | _ => [.member arg 0]
    review ordinary p = .ok false ∧
    review ordinary (LawCases.relay (LawCases.fixed 1) 1) = .ok true := ⟨rfl,rfl⟩

end Reference.Validity.CycleCases
