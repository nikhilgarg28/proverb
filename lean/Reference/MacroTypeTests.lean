import Reference.Check
import Reference.Parse.Grammar

/-! Check the fixed-template type boundary independently of the compiler.
The fixture supplies the language item and resolved names for a single
parameter. The reference lexer and parser supply the entire source tree. -/
namespace Reference.MacroTypeTests

open Reference Reference.Types

private def parseSource (path src : String) : IO SFile := do
  let bytes := src.toUTF8
  let (tokens, errors, _) := Parse.lex bytes
  unless errors.isEmpty do throw <| IO.userError s!"{path}: {repr errors}"
  match Parse.Grammar.parse bytes tokens with
  | .error e => throw <| IO.userError s!"{path}: {repr e}"
  | .ok tree =>
    let elems := tree.map fun e => (⟨e.kind, e.token, e.start, e.stop, e.next⟩ : Elem)
    return { path, bytes, elems, lines := lineStarts bytes }

private def check (body args : String) (expected : List String) : IO Unit := do
  let std ← parseSource "macros.prvb" "#[attr(Lang { item: \"macros.expr\" })] pub struct Expr<T> {}"
  let lib : TFile := { pkg := "std", path := std.path, standard := true, src := std, names := {} }
  let some expr := (std.nodes 0)[0]? | throw <| IO.userError "missing Expr"
  let src := "macro fn id(x: Expr<u32>) -> Expr<u32> { `" ++ body ++ "` }\n" ++
             "fn f() -> u32 { id!(" ++ args ++ ") }"
  let f ← parseSource "case.prvb" src
  let some entry := f.child 0 "MacroItem" | throw <| IO.userError "missing macro"
  let some pat := (Array.range f.elems.size).find? (fun i => f.kind i == "Param")
    | throw <| IO.userError "missing parameter"
  let some param := f.child pat "Ident" | throw <| IO.userError "missing parameter name"
  let mut names : Std.HashMap Nat RDef := {}
  for i in [:f.elems.size] do
    if f.kind i != "Ident" then continue
    match f.text i with
    | "Expr" => names := names.insert i (.item (keyOf lib expr))
    | "u32" => names := names.insert i (.builtin "prim" "u32")
    | "x" => names := names.insert i (.loc param "binding")
    | "id" => names := names.insert i (.item s!"app/case.prvb#{entry}")
    | _ => pure ()
  let file : TFile := { pkg := "app", path := f.path, standard := false, src := f, names }
  let files := #[lib, file]
  let world := build files
  let some i := world.fnOf[keyOf file entry]? | throw <| IO.userError "macro missing from world"
  let sig := world.fns[i]!
  unless sig.ret == .int "u32" && sig.params.size == 1 && sig.params[0]!.ty == .int "u32" do
    throw <| IO.userError "expected a code parameter and result indexed by u32"
  let (results, missing) := checkAll files false
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && results.all (·.skipped.isEmpty) && codes == expected do
    throw <| IO.userError s!"{src}: expected {expected}, got {codes}, unsupported {missing}"

#eval do
  check "$x" "1u32" []
  check "$(x)" "true" ["P0200"]
  check "$x" "" ["P0201"]
  check "$x" "1u32, 2u32" ["P0201"]
  check "true" "1u32" ["P0200"]

end Reference.MacroTypeTests
