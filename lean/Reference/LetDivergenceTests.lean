import Reference.TypeDecisionsTests

/- Independent source-tree checks for initializer control, without a Rust
checker supplying either the tree or expected verdict. A binding annotation
does not make an initializer return; absent initialization has no such effect. -/
namespace Reference.LetDivergenceTests
open Reference.TypeDecisionsTests

def returns (n : Nat) : Tree :=
  block [stmt (node "ReturnExpr" [lit s!"{n}u32"]) true]
def branch (yes no : Tree) : Tree :=
  node "IfExpr" [node "Lit" [tok "True" "true"], yes, no]
def terminal := branch (returns 1) (returns 2)

#eval do
  let empty := node "NeverType" [tok "Bang" "!"]
  check "a never-returning declaration rejects a unit body"
    [fnTree (some empty) []] ["P0200"]
  check "a never-returning declaration rejects a value"
    [fnTree (some empty) [stmt (lit "1u32")]] ["P0200"]
  check "a loop without exits can supply the empty result"
    [fnTree (some empty) [stmt (node "LoopExpr" [block []])]] []
  check "a diverging first branch does not demand a diverging sibling"
    [fnTree (some (ty "u32"))
      [letTree "x" (branch (returns 1) (block [stmt (lit "2u32")])), stmt (lit "3u32")]] []
  check "a cast cannot produce the empty type from an integer"
    [fnTree (some empty) [stmt (node "CastExpr" [lit "1u32", tok "As" "as", empty])]] ["P0206"]
  for annotation in [none, some (ty "bool")] do
    check "both initializer paths return"
      [fnTree (some (ty "u32")) [letTree "x" terminal annotation]] []
    check "nested initializer preserves termination"
      [fnTree (some (ty "u32")) [letTree "outer"
        (block [letTree "inner" terminal annotation]) (some (ty "bool"))]] []
  check "one returning path does not terminate the initializer"
    [fnTree (some (ty "u32")) [letTree "x"
      (branch (returns 1) (block [stmt (node "Lit" [tok "True" "true"])]))
      (some (ty "bool"))]] ["P0200"]
  check "an uninitialized binding does not establish divergence"
    [fnTree (some (ty "u32"))
      [node "LetStmt" [node "IdentPat" [tok "Ident" "x"], ty "bool", tok "Semi" ";"]]]
    ["P0200"]
  -- decision 7: the statement is reported as never reached (P0255) and
  -- is still type checked (P0200)
  check "unreachable statements are still checked"
    [fnTree (some (ty "u32"))
      [letTree "x" terminal, letTree "bad" (lit "0u32") (some (ty "bool"))]] ["P0255", "P0200"]
  let mut initializer := terminal
  for depth in [1:17] do
    initializer := block [letTree s!"level{depth}" initializer (some (ty "bool"))]
    check s!"nested initializer depth {depth}"
      [fnTree (some (ty "u32")) [letTree "outer" initializer]] []

end Reference.LetDivergenceTests
