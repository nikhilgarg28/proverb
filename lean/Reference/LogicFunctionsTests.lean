import Reference.LogicFunctions

namespace Reference.Shared.LogicFunctions.Tests

private def params : List (String × Scalar) := [("x", .bool), ("y", .bool)]
private def first : Decl := ⟨"first", params, .compute .bool (.var "x")⟩
private def call (opening : Bool) : Expr := .call "first" [.var "y", .var "x"] opening
private def outcome (body : Body) :=
  ((check [first, ⟨"second", params, body⟩]).run allRules Work.done).result

#guard match outcome (.compute .bool (call true)) with
  | .accept c => c.definitions.head?.map (·.body) == some (.slot 1)
  | _ => false
#guard match outcome (.compute .bool (call false)) with
  | .accept c => c.definitions.head?.map (·.body) == some (.call "first" [.slot 1, .slot 0])
  | _ => false
#guard match outcome (.equalityHole (call false) (call true)) with
  | .accept c => c.dependencies.head?.map (·.2.length) == some 1
  | _ => false
#guard match outcome (.equalityHole (call false) (.var "y")) with
  | .reject n => n.rule == "logic.unfold.scope"
  | _ => false
#guard match outcome (.compute .bool (.call "second" [.var "x", .var "y"] false)) with
  | .reject n => n.rule == "logic.fn.total"
  | _ => false
#guard match outcome (.compute .bool (.call "second" [.var "x", .var "y"] true)) with
  | .reject n => n.rule == "logic.unfold.checked"
  | _ => false

-- The call has identical arguments, so comparing just the resulting RHS
-- would miss changing the definition to return the second parameter.
#guard match outcome (.compute .bool (.call "first" [.var "x", .var "x"] true)) with
  | .accept c =>
    let defs := c.definitions.map fun d =>
      if d.name == "first" then { d with body := .slot 1 } else d
    c.validDependencies && !({ c with definitions := defs }).validDependencies
  | _ => false

#guard match outcome (.prove (call false) (.var "y") (call false) (call true)) with
  | .accept _ => true
  | _ => false
#guard match outcome (.prove (call false) (.var "x") (call false) (call true)) with
  | .reject n => n.rule == "logic.unfold.open"
  | _ => false

private def nested (n : Nat) : Expr :=
  Nat.rec (.var "x" : Expr) (fun _ e => .call "first" [e, .var "y"] true) n

-- Keep one opening and expand the other, with the proof sides reversed.
private def mixed := Expr.call "first" [call true, call false] false
private def other := Expr.call "first" [.var "y", call true] false
#guard match outcome (.prove mixed other other mixed) with
  | .accept _ => true
  | _ => false

#guard match outcome (.equalityHole (nested 64) (.var "x")) with
  | .unspecified n _ => n.rule == "logic.unfold.scope"
  | _ => false

end Reference.Shared.LogicFunctions.Tests
