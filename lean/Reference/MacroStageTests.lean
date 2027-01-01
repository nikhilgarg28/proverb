/-! RFC 0016, macro.fn.code. Independently check a proposed set of
functions for the evaluator. Edges use resolved declaration identities.
Splices and both arms of a conditional belong to evaluation. Calls in
the generated program have their own ordinary checking rules. -/
namespace Reference.MacroStage

structure Body where
  trusted : Bool := false
  -- A macro that evaluates code cannot be entered from macro computation.
  -- A fixed quote has no such call. Rendering a call in generated code
  -- does not enter its callee during the outer evaluation.
  runsMacro : Bool := false
  evaluating : List Nat := []
  generated : List Nat := []

abbrev Program := Nat → Body

def valid (p : Program) (entry : Nat) (members : List Nat) : Bool :=
  members.contains entry && members.all fun i =>
    (!(p i).trusted && !(p i).runsMacro) && (p i).evaluating.all members.contains

inductive Reaches (p : Program) (entry : Nat) : Nat → Prop where
  | root : Reaches p entry entry
  | call {i j} : Reaches p entry i → j ∈ (p i).evaluating → Reaches p entry j

theorem closed {p : Program} {entry i : Nat} {members : List Nat}
    (ok : valid p entry members = true) (path : Reaches p entry i) :
    i ∈ members ∧ (p i).trusted = false ∧ (p i).runsMacro = false := by
  simp [valid, List.all_eq_true] at ok
  induction path with
  | root => exact ⟨ok.1, (ok.2 _ ok.1).1⟩
  | call _ edge ih =>
    have inside := (ok.2 _ ih.1).2 _ edge
    exact ⟨inside, (ok.2 _ inside).1⟩

private def nested (evaluating : Bool) (runs : Bool) : Program
  | 0 => if evaluating then { evaluating := [1] } else { generated := [1] }
  | _ => { runsMacro := runs }

#guard valid (nested false true) 0 [0]
#guard valid (nested true false) 0 [0, 1]
#guard !valid (nested true true) 0 [0, 1]

private def cycle (poison : Bool) : Program
  | 0 => { evaluating := [1], generated := [3] }
  | 1 => { evaluating := [2] }
  | 2 => { evaluating := [1], trusted := poison }
  | _ => { trusted := true }

#guard valid (cycle false) 0 [0, 1, 2]
#guard !valid (cycle false) 0 [0, 1]
#guard !valid (cycle true) 0 [0, 1, 2]

-- Plant the forbidden call at a varying depth. Reachability of the
-- last index depends solely on which side of the quote contains it.
private def chain (n : Nat) (compute : Bool) : Program := fun i =>
  if i < n then { evaluating := [i+1] }
  else if i = n then
    if compute then { evaluating := [n+1] } else { generated := [n+1] }
  else { trusted := true }

private def exercise : Nat → Nat → Bool
  | 0, _ => true
  | k+1, seed =>
    let next := (1664525 * seed + 1013904223) % 4294967296
    let n := next % 23
    valid (chain n false) 0 (List.range (n+1)) &&
      !(valid (chain n true) 0 (List.range (n+2))) &&
      !(valid (chain n true) 0 (List.range (n+1))) &&
      exercise k next

#guard exercise 128 17
end Reference.MacroStage
