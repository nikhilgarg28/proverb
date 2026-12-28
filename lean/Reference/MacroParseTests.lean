import Reference.Parse.Grammar

/-! Test the source boundary without sending a compiler tree to the reference. -/
namespace Reference.MacroParseTests
open Reference.Parse

private def tree (src : String) : IO (Array Grammar.Elem) := do
  let (tokens, errors, _) := lex src.toUTF8
  unless errors.isEmpty do throw <| IO.userError s!"lexing {src}: {repr errors}"
  match Grammar.parse src.toUTF8 tokens with
  | .ok elems => return elems
  | .error e => throw <| IO.userError s!"parsing {src}: {repr e}"

private def count (nodes : Array Grammar.Elem) (kind : String) (expected : Nat) : IO Unit := do
  let found := (nodes.filter fun n => !n.token && n.kind == kind).size
  unless found == expected do throw <| IO.userError s!"{kind}: wanted {expected}, found {found}"

private def reject (src : String) : IO Unit := do
  let (tokens, errors, _) := lex src.toUTF8
  unless errors.isEmpty do throw <| IO.userError s!"expected a grammar error: {repr errors}"
  if let .ok _ := Grammar.parse src.toUTF8 tokens then
    throw <| IO.userError s!"unexpectedly parsed {src}"

#eval do
  let nodes ← tree "macro fn twice(x: Expr<u32>) -> Expr<u32> { `$x + $x` }
    fn macro(n: u32) -> u32 { assert!(true); twice!(n) }"
  count nodes "MacroItem" 1
  count nodes "TemplateExpr" 1
  count nodes "Splice" 2
  count nodes "BangExpr" 1
  count nodes "AssertExpr" 1
  let nested ← tree "fn helper(x: Expr<u32>) -> Expr<u32> {
    `{ let t = $(helper(`$x`)); // ` $x )
        let s = \"$x ` )\"; t }` }"
  count nested "TemplateExpr" 2
  count nested "Splice" 2
  count nested "LetStmt" 2
  -- A splice starts code. Parentheses there can nest before another template.
  for depth in [0:24] do
    let parens := String.ofList (List.replicate depth '(')
    let ends := String.ofList (List.replicate depth ')')
    let body := "$(" ++ parens ++ "`$x`" ++ ends ++ ")"
    let head := "macro fn m(x: Expr<u32>) -> Expr<u32> { `"
    let parsed ← tree (head ++ body ++ "` }")
    count parsed "Splice" 2
    count parsed "TemplateExpr" 2
    reject (head ++ "$ (" ++ parens ++ "x" ++ ends ++ ")` }")
  reject "macro fn m(x: Expr<u32>) -> Expr<u32> { `$x +` }"
  let (_, errors, _) := lex "`$(`".toUTF8
  unless errors == (#[⟨2, 0⟩, ⟨2, 3⟩] : Array LexError) do
    throw <| IO.userError s!"unclosed templates: {repr errors}"

end Reference.MacroParseTests
