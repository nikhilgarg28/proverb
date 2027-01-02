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

private def boolCases (x a b : Expr) : Expr :=
  .cases false x [("false", []), ("true", [])] [a, b]

#guard match outcome (.equalityHole (boolCases (.boolean false) (.var "x") (.var "y")) (.var "x")) with
  | .accept _ => true
  | _ => false
#guard match outcome (.equalityHole (boolCases (.var "x") (.var "y") (.var "y")) (.var "y")) with
  | .reject n => n.rule == "logic.unfold.scope"
  | _ => false
#guard match outcome (.compute .bool (.cases true (.numeral 1) [] [])) with
  | .reject n => n.rule == "logic.if"
  | _ => false
#guard match outcome (.compute .bool (boolCases (.boolean true) (.numeral 0) (.boolean true))) with
  | .reject n => n.rule == "logic.match.refine"
  | _ => false
#guard match outcome .measure with
  | .unspecified n _ => n.rule == "logic.fn.total"
  | _ => false

private def chain : Decl :=
  ⟨"Chain", [], .variants [("End", []), ("Link", [.nat, .named "Chain"])]⟩

private def split (src value rest : String) (body : Expr) : Expr :=
  .cases false (.var src) [("End", []), ("Link", [value, rest])] [.numeral 0, body]

private def recursive (x : String) : Decl :=
  ⟨"last", [("xs", .named "Chain")], .compute .nat
    (split "xs" "a" "ys" (split "ys" "b" "zs" (.call "last" [.var x] false)))⟩

private def accepts (ds : List Decl) : Bool :=
  match ((check ds).run allRules Work.done).result with
  | .accept c => c.validDependencies
  | _ => false

#guard accepts [recursive "zs", chain]
#guard !accepts [chain, recursive "xs"]
#guard !accepts [chain, recursive "b"]

private def endValue := Expr.ctor "Chain" "End" []
private def link (xs : Expr) := Expr.ctor "Chain" "Link" [.numeral 7, xs]
-- Match y first. The second call must keep x because the first grows y.
private def reverseOrder (x : Expr) : Decl :=
  ⟨"pair", [("x", .named "Chain"), ("y", .named "Chain")], .compute .nat
    (.cases false (.var "y") [("End", []), ("Link", ["a", "ys"])]
      [split "x" "b" "xs" (.call "pair" [.var "xs", link (.var "y")] false),
       .call "pair" [x, .var "ys"] false])⟩

#guard accepts [chain, reverseOrder (.var "x")]
#guard !accepts [chain, reverseOrder (link (.var "x"))]

private def opened := Expr.call "last" [link (link endValue)] true
private def goal (rhs : Expr) : Decl := ⟨"test", [], .equalityHole opened rhs⟩
#guard accepts [goal (.call "last" [endValue] false), chain, recursive "zs"]
#guard !accepts [goal (.numeral 0), chain, recursive "zs"]

private def head : Decl :=
  ⟨"head", [("xs", .named "Chain")], .compute .nat (split "xs" "n" "tail" (.var "n"))⟩
#guard accepts [chain, head, ⟨"payload", [], .equalityHole
    (.call "head" [link endValue] true) (.numeral 7)⟩]

#guard accepts [chain, {head with name := "Chain"}]
#guard !accepts [chain, chain]
#guard !accepts [chain, head, head]
#guard match outcome (.equalityHole (boolCases (.var "x") (.var "x") (.var "x"))
    (boolCases (.var "x") (.boolean false) (.boolean true))) with
  | .reject n => n.rule == "logic.unfold.scope"
  | _ => false

end Reference.Shared.LogicFunctions.Tests
