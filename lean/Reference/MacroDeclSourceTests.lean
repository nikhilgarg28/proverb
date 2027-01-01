import Reference.Resolve
import Reference.Parse.Grammar

namespace Reference.MacroDeclSourceTests

private def parseSource (path src : String) : IO SFile := do
  let bytes := src.toUTF8
  let (tokens, errors, _) := Parse.lex bytes
  unless errors.isEmpty do throw <| IO.userError s!"{path}: {repr errors}"
  match Parse.Grammar.parse bytes tokens with
  | .error e => throw <| IO.userError s!"{path}: {repr e}"
  | .ok tree =>
    let elems := tree.map fun e => (⟨e.kind, e.token, e.start, e.stop, e.next⟩ : Elem)
    return { path, bytes, elems, lines := lineStarts bytes }

private def registration (decl : String) (valid : Bool) : IO Unit := do
  let dep ← parseSource "lib.prvb" "pub struct Struct<S> {} pub struct Impl<S> {}
    pub trait Label {} pub fn ordinary() {}
    pub macro fn make<S>(s: Struct<S>) -> Impl<S: Label> { `impl Label for S {}` }"
  let app ← parseSource "main.prvb" ("use dep::{Label, make, ordinary, Struct}; " ++ decl)
  let (files, unsupported) := Resolve.resolveAll
    #[⟨"dep", false, #[dep]⟩, ⟨"app", false, #[app]⟩] #[]
  let #[d, a] := files | throw <| IO.userError "expected both packages"
  let expected := if valid then [] else ["P0100"]
  unless unsupported.isEmpty && d.errors.isEmpty && a.errors.toList.map Prod.fst == expected do
    throw <| IO.userError s!"{decl}: {d.errors} {a.errors} {unsupported}"
  if valid then
    for name in ["Label", "make"] do
      let uses := a.uses.filter fun x => app.text x.1 == name && x.2.startsWith "item dep/"
      unless uses.size == 2 do throw <| IO.userError s!"missing {name}: {a.uses}"

#eval do
  let code ← parseSource "macros/api.prvb"
    "#[attr(Lang { item: \"macros.some\" })] pub struct Some<P> {}
     #[attr(Lang { item: \"macros.field_of\" })] pub struct FieldOf<S, T> {}"
  let anyMod ← parseSource "any/api.prvb" ""
  let option ← parseSource "option/api.prvb" "pub enum Option<T> { Some(T), None }"
  let app ← parseSource "app.prvb" "use std::macros::FieldOf; trait Label {}
    fn retain<S>(x: Some<|T: Label| -> FieldOf<S, T>>) -> Some<|U: Label| -> FieldOf<S, U>> { x }
    fn value() -> Option<u32> { Some(1u32) }
    fn native() -> Some<|T: Label| -> T> { 1u32 }"
  let (files, unsupported) := Resolve.resolveAll
    #[⟨"std", true, #[code, option, anyMod]⟩, ⟨"app", false, #[app]⟩] #[]
  let #[a] := files | throw <| IO.userError "expected one app"
  let uses := (a.uses.filter (fun (x : Nat × String) => app.text x.1 == "Some")).map Prod.snd
  unless unsupported.isEmpty && a.errors.isEmpty && uses.size == 4 && uses[3]! == "builtin any::Some" &&
      uses[0]!.startsWith "item std/macros/" && uses[1]! == uses[0]! &&
      uses[2]!.contains "std/option/" do
    throw <| IO.userError s!"wrong existential or constructor: {a.errors}, {a.uses}, {unsupported}"

#eval do
  registration "derive Label using make;" true
  registration "derive Label using ordinary;" false
  registration "derive Struct using make;" false
  registration "derive Label using make<u32>;" false
  registration "pub derive Label using make;" false

  let dep ← parseSource "lib.prvb" "pub struct Struct<S> {} pub struct Impl<S> {}
    fn seed() -> u32 { 43u32 }
    pub macro fn attach<S>(s: Struct<S>) -> Impl<S> {
        `impl S { pub fn answer(&self) -> u32 { seed() } }`
    }"
  let app ← parseSource "main.prvb" "use dep::attach;
    fn seed() -> bool { false }
    #[derive(attach)] struct Use {}"
  let (files, unsupported) := Resolve.resolveAll
    #[⟨"dep", false, #[dep]⟩, ⟨"app", false, #[app]⟩] #[]
  unless files.size == 2 && unsupported.isEmpty do
    throw <| IO.userError s!"unsupported package {unsupported}"
  for result in files do
    unless result.errors.isEmpty do
      throw <| IO.userError s!"{result.pkg} {result.errors} {result.uses}"
    let src := if result.pkg == "dep" then dep else app
    let name := if result.pkg == "dep" then "seed" else "attach"
    let uses : Array (Nat × String) := result.uses.filter fun x => src.text x.1 == name
    let want := if result.pkg == "dep" then 1 else 2
    unless uses.size == want && uses.all (fun x => x.2.startsWith "item dep/") do
      throw <| IO.userError s!"expected {want} references to {name} in dep, got {result.uses}"

end Reference.MacroDeclSourceTests
