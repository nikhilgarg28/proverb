import Reference.Check
import Reference.Resolve
import Reference.Parse.Grammar

/-! Check the fixed-template type boundary independently of the compiler.
Use a small standard library with an Expr language item. The reference
lexer, parser and resolver supply the input to type checking. -/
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

private def standardLibrary : IO TFile := do
  let std ← parseSource "macros/api.prvb" "#[attr(Lang { item: \"macros.expr\" })] pub struct Expr<T> {}"
  return { pkg := "std", path := std.path, standard := true, src := std, names := {} }

private def typed (src : SFile) (r : Resolve.FileResult) : TFile :=
    { pkg := r.pkg, path := src.path, standard := false, src
      names := Std.HashMap.ofList (r.uses.toList.map fun (tok, defn) => (tok, RDef.parse defn)) }

private def check (body args : String) (expected : List String) (useBang := true) : IO Unit := do
  let lib ← standardLibrary
  let std := lib.src
  let src := "use std::macros::Expr;\nmacro fn id(x: Expr<u32>) -> Expr<u32> { `" ++ body ++ "` }\n" ++
             "fn f() -> u32 { id" ++ (if useBang then "!" else "") ++ "(" ++ args ++ ") }"
  let f ← parseSource "case.prvb" src
  let some entry := f.child 0 "MacroItem" | throw <| IO.userError "missing macro"
  let packages : Array SPackage := #[⟨"std", true, #[std]⟩, ⟨"app", false, #[f]⟩]
  let (resolved, unsupported) := Resolve.resolveAll packages #[]
  let some app := resolved[0]? | throw <| IO.userError "missing application"
  unless app.errors.isEmpty && unsupported.isEmpty do
    throw <| IO.userError s!"resolution: {app.errors}, {unsupported}, {app.uses}"
  let file := typed f app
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

/-- The template's helper belongs to the defining package. The caller
declares an incompatible helper of the same name. Test binding before
placement, including the private entry case. -/
private def crossPackage (exported : Bool) : IO Unit := do
  let lib ← standardLibrary
  let std := lib.src
  let dep ← parseSource "lib.prvb" <|
    "use std::macros::Expr;\nfn clamp(n: u32) -> u32 { n }\n" ++
    (if exported then "pub " else "") ++
    "macro fn checked(e: Expr<u32>) -> Expr<u32> { `clamp($e)` }"
  let app ← parseSource "app.prvb" <|
    "use dep::checked;\nfn clamp(n: bool) -> bool { n }\n" ++
    "fn f(e: u32) -> u32 { checked!(e) }"
  let packages : Array SPackage := #[⟨"std", true, #[std]⟩, ⟨"dep", false, #[dep]⟩, ⟨"app", false, #[app]⟩]
  let (resolved, unsupported) := Resolve.resolveAll packages #[]
  let #[d, a] := resolved | throw <| IO.userError "expected two user packages"
  unless unsupported.isEmpty && d.errors.isEmpty do
    throw <| IO.userError s!"definition: {d.errors}, unsupported {unsupported}"
  if !exported then
    unless a.errors.toList.map Prod.fst == ["P0102"] do
      throw <| IO.userError s!"expected a private import error, got {a.errors}"
    return
  let some helper := dep.child 0 "FnItem" | throw <| IO.userError "missing helper"
  let some entry := dep.child 0 "MacroItem" | throw <| IO.userError "missing macro"
  unless a.errors.isEmpty &&
         d.uses.any (fun (i, key) => dep.text i == "clamp" && key == s!"item dep/lib.prvb#{helper}") &&
         a.uses.any (fun (i, key) => app.text i == "checked" && key == s!"item dep/lib.prvb#{entry}") do
    throw <| IO.userError s!"wrong binding: {a.errors}, {d.uses}, {a.uses}"
  let (results, missing) := checkAll #[lib, typed dep d, typed app a] false
  unless missing.isEmpty && results.all (fun r => r.skipped.isEmpty && r.errors.isEmpty) do
    throw <| IO.userError s!"cross-package check: {results.map (·.errors)}, unsupported {missing}"


#eval do
  crossPackage true
  crossPackage false
  check "$x" "1u32" []
  check "$(x)" "true" ["P0200"]
  check "$x" "" ["P0201"]
  check "$x" "1u32, 2u32" ["P0201"]
  check "true" "1u32" ["P0200"]
  check "x" "1u32" ["P0271"]
  check "return $x" "1u32" ["P0273"]
  check "break" "1u32" ["P0273"]
  check "continue" "1u32" ["P0273"]
  check "$x" "1u32" ["P0274"] false
  check "{ let x = $x; x }" "1u32" []

end Reference.MacroTypeTests
