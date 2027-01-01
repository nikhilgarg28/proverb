import Reference.MacroStage
import Reference.Resolve
import Reference.Parse.Grammar

/-! Check the macro type boundary independently of the compiler.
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
  let std ← parseSource "macros/api.prvb" "#[attr(Lang { item: \"macros.expr\" })] #[derive(Copy)] pub struct Expr<T: ?Discard> {} #[attr(Lang { item: \"macros.const_array\" })] #[derive(Copy)] pub struct ConstArray<T> {} #[attr(Lang { item: \"macros.type\" })] #[derive(Copy)] pub struct Type {} #[attr(Lang { item: \"macros.pat\" })] #[derive(Copy)] pub struct Pat<T: ?Discard> {}"
  return { pkg := "std", path := std.path, standard := true, src := std, names := {} }

private def typed (src : SFile) (r : Resolve.FileResult) : TFile :=
    { pkg := r.pkg, path := src.path, standard := false, src
      names := Std.HashMap.ofList (r.uses.toList.map fun (tok, defn) => (tok, RDef.parse defn)) }

private def check (body args : String) (expected : List String) (useBang := true) (pointerBits : Nat := 64) (preludeText := "") (asValue := false) : IO Unit := do
  let lib ← standardLibrary
  let std := lib.src
  let src := preludeText ++ "use std::macros::Expr;\nmacro fn id(x: Expr<u32>) -> Expr<u32> { `" ++ body ++ "` }\n" ++
             (if asValue then "fn f() -> fn(u32) -> u32 { id }"
              else "fn f() -> u32 { id" ++ (if useBang then "!" else "") ++ "(" ++ args ++ ") }")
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
  unless expressionIndex world sig.ret == some (.int "u32") && sig.params.size == 1 &&
      sig.params[0]!.ty == sig.ret do
    throw <| IO.userError "expected a code parameter and result indexed by u32"
  let (results, missing) := checkAll files false pointerBits
  if expected.contains "P0271" || expected.contains "P0273" then
    for r in results do
      if r.path == f.path && r.uses.any (fun (n, what) =>
          entry ≤ n && n < f.elems[entry]!.next && (what.startsWith "local " || what.startsWith "expr ")) then
        throw <| IO.userError s!"a rejected template exposed partial types: {r.uses}"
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


private def computed (body : String) (expected : List String) (bind := true)
    (extra := "") : IO Unit := do
  let lib ← standardLibrary
  let f ← parseSource "case.prvb" <|
    "use std::macros::Expr; fn twice(e: Expr<bool>) -> Expr<bool> { `$e && $e` } " ++
    extra ++ "macro fn quad(e: Expr<bool>) -> Expr<bool> { " ++
    (if bind then "let t = twice(e); " else "") ++ body ++ " } " ++
    "fn use_it(x: bool) -> bool { quad!(x) }"
  let packages : Array SPackage := #[⟨"std", true, #[lib.src]⟩, ⟨"app", false, #[f]⟩]
  let (resolved, unsupported) := Resolve.resolveAll packages #[]
  let #[app] := resolved | throw <| IO.userError "expected one application"
  unless app.errors.isEmpty && unsupported.isEmpty do
    throw <| IO.userError s!"resolution: {app.errors}, {unsupported}"
  let (results, missing) := checkAll #[lib, typed f app] false
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && results.all (·.skipped.isEmpty) && codes == expected do
    throw <| IO.userError s!"{body}: expected {expected}, got {codes}, unsupported {missing}"

-- The runtime type reference reports constant initializers separately.
-- Require exactly those spans. Every macro body, argument and use must
-- still be checked, including all references to the named constants.
private def checkedUses (results : Array Reference.Types.FileResult) (f : SFile) : Bool := Id.run do
  let #[app] := results | return false
  let mut initializers := #[]
  for n in f.nodes 0 do
    if f.kind n == "ConstItem" then
      let stop := f.elems[n]!.next
      initializers := initializers.push (n, stop, f.line n, f.line (stop - 1),
        "constant/static initializer checking", false)
  return app.skipped == initializers

private def choose (arg : String) (expected : List String) (bits : Nat)
    (body := "if high { `$a` } else { `$b` }") (extra := "") : IO Unit := do
  let lib ← standardLibrary
  let f ← parseSource "case.prvb" <|
    "use std::macros::Expr; " ++
    extra ++ "macro fn choose(a: Expr<bool>, high: bool, b: Expr<bool>) -> Expr<bool> { " ++
    body ++ " } " ++
    "fn select(x: bool) -> bool { choose!(x, " ++ arg ++ ", false) }"
  let packages : Array SPackage := #[⟨"std", true, #[lib.src]⟩, ⟨"app", false, #[f]⟩]
  let (resolved, unsupported) := Resolve.resolveAll packages #[]
  let #[app] := resolved | throw <| IO.userError "expected one application"
  unless app.errors.isEmpty && unsupported.isEmpty do
    throw <| IO.userError s!"resolution: {app.errors}, {unsupported}"
  let (results, missing) := checkAll #[lib, typed f app] false bits
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && checkedUses results f && codes == expected do
    throw <| IO.userError s!"{arg}: expected {expected}, got {codes}, unsupported {missing}"

private def scalar (bits : Nat) (ty arg : String) (expected : List String) : IO Unit := do
  let lib ← standardLibrary
  let f ← parseSource "case.prvb" <|
    "use std::macros::Expr; const BASE: u32 = 4u32; " ++
    "macro fn pick(x: Expr<" ++ ty ++ ">, n: " ++ ty ++ ") -> Expr<" ++ ty ++ "> { `" ++
    (if ty == "u32" then "$(n ^ 1u32)" else "$n") ++ "` } " ++
    "fn select(x: " ++ ty ++ ") -> " ++ ty ++ " { pick!(x, " ++ arg ++ ") }"
  let packages : Array SPackage := #[⟨"std", true, #[lib.src]⟩, ⟨"app", false, #[f]⟩]
  let (resolved, unsupported) := Resolve.resolveAll packages #[]
  let #[app] := resolved | throw <| IO.userError "expected one application"
  unless app.errors.isEmpty && unsupported.isEmpty do
    throw <| IO.userError s!"resolution: {app.errors}, {unsupported}"
  let (results, missing) := checkAll #[lib, typed f app] false bits
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && checkedUses results f && codes == expected do
    throw <| IO.userError s!"{arg}: expected {expected}, got {codes}, unsupported {missing}"

private def genericChoice (bits : Nat) (arg : String) (expected : List String)
    (forward := "") : IO Unit := do
  let lib ← standardLibrary
  let f ← parseSource "case.prvb" <|
    "use std::macros::Expr; " ++
    (if forward.isEmpty then "" else
      "fn choose<U>(x: Expr<U>, first: bool, y: Expr<U>) -> Expr<U> { if first { x } else { y } } ") ++
    "macro fn pick<T>(x: Expr<T>, first: bool, y: Expr<T>) -> Expr<T> { " ++
    (if forward.isEmpty then "if first { `$x` } else { y } } " else forward ++ "(x, first, y) } ") ++
    "fn a() -> bool { pick!(true, true, false) } " ++
    "fn b() -> u32 { pick!(14u32, true, " ++ arg ++ ") }"
  let packages : Array SPackage := #[⟨"std", true, #[lib.src]⟩, ⟨"app", false, #[f]⟩]
  let (resolved, unsupported) := Resolve.resolveAll packages #[]
  let #[app] := resolved | throw <| IO.userError "expected one application"
  unless app.errors.isEmpty && unsupported.isEmpty do
    throw <| IO.userError s!"resolution: {app.errors}, {unsupported}"
  let (results, missing) := checkAll #[lib, typed f app] false bits
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && checkedUses results f && codes == expected do
    throw <| IO.userError s!"{arg}: expected {expected}, got {codes}, unsupported {missing}"

private def variadic (bits : Nat) (tail : String) (expected : List String)
    (scalar := false) : IO Unit := do
  let lib ← standardLibrary
  let f ← parseSource "case.prvb" <|
    "use std::macros::Expr; use std::macros::ConstArray; " ++
    (if scalar then
      "macro fn first<T>(x: Expr<T>, ..xs: ConstArray<u32>) -> Expr<T> { `$x` } " else
      "macro fn first<T>(x: Expr<T>, ..xs: ConstArray<Expr<T>>) -> Expr<T> { `$x` } ") ++
    "fn a() -> bool { first!(true) } " ++
    "fn b() -> u32 { first!(14u32, 2u32, " ++ tail ++ ") }"
  let packages : Array SPackage := #[⟨"std", true, #[lib.src]⟩, ⟨"app", false, #[f]⟩]
  let (resolved, unsupported) := Resolve.resolveAll packages #[]
  let #[app] := resolved | throw <| IO.userError "expected one application"
  unless app.errors.isEmpty && unsupported.isEmpty do
    throw <| IO.userError s!"resolution: {app.errors}, {unsupported}"
  let (results, missing) := checkAll #[lib, typed f app] false bits
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && checkedUses results f && codes == expected do
    throw <| IO.userError s!"{tail}: expected {expected}, got {codes}, unsupported {missing}"

-- Resolve both standard methods and callers. No intrinsic treatment
-- of names is needed to infer the type of the selected expression.
private def arrayMethods (bits : Nat) (index : String) (expected : List String)
    (named : Option String := none) (extra : String := "") : IO Unit := do
  let ops ← parseSource "ops/ops.prvb" "
    pub trait Add<Rhs> {
        type Output;
        fn add(self, rhs: Rhs) -> Self::Output;
    }
    pub trait AddAssign<Rhs> { fn add_assign(&mut self, rhs: Rhs); }"
  let lib ← parseSource "macros/api.prvb" "
    use std::ops::{Add, AddAssign};
    #[attr(Lang { item: \"macros.expr\" })] #[derive(Copy)] pub struct Expr<T> {}
    #[attr(Lang { item: \"macros.const_array\" })] #[derive(Copy)] pub struct ConstArray<T> {}
    #[attr(Lang { item: \"macros.any\" })] struct OpaqueIndex {}
    #[attr(Lang { item: \"macros.trait\" })] #[derive(Copy)] pub struct Trait {}
    #[attr(Lang { item: \"macros.name\" })] #[derive(Copy)] pub struct Name {}
    #[attr(Lang { item: \"macros.stmts\" })] #[derive(Copy)] pub struct Stmts {}
    #[attr(Lang { item: \"macros.var\" })] #[derive(Copy)] pub struct Var<T> {}
    impl<T> Var<T> { pub fn new(label: Name) -> Var<T>; }
    impl Stmts { pub fn new() -> Stmts; }
    impl Add<Stmts> for Stmts {
        type Output = Stmts;
        fn add(self, rhs: Stmts) -> Stmts;
    }
    impl AddAssign<Stmts> for Stmts { fn add_assign(&mut self, rhs: Stmts); }
    impl Name { pub fn of(text: &str) -> Name; }
    #[attr(Lang { item: \"macros.concat\" })] pub fn concat(left: Name, right: Name) -> Name;
    #[attr(Lang { item: \"macros.error\" })] #[derive(Copy)] pub struct Error {}
    impl Error {
        pub fn at<T>(value: Expr<T>, message: Name) -> Error;
    }
    #[attr(Lang { item: \"result\" })] pub enum Result<T, E> { Ok(T), Err(E) }
    #[attr(Lang { item: \"try\" })] pub trait Try { type Output; type Residual; }
    pub struct Residual<E> { error: E }
    impl<T, E> Try for Result<T, E> { type Output = T; type Residual = Residual<E>; }
    #[attr(Lang { item: \"option\" })] #[derive(Copy, Literal)] pub enum Option<T> { Some(T), None }
    impl<T> ConstArray<T> {
        pub fn len(&self) -> usize;
        pub fn is_empty(&self) -> bool;
        pub fn rev(&self) -> Self;
        pub fn get(&self, i: usize) -> Option<T>;
    }"
  let marker ← parseSource "marker/api.prvb" ""
  let anyModule ← parseSource "any/api.prvb" ""
  let std : SPackage := ⟨"std", true, #[ops, lib, marker, anyModule]⟩
  let (stdlib, absent) := Resolve.resolveAll #[std] #[]
  let some library := stdlib.find? (·.path == lib.path) | throw <| IO.userError "missing macros module"
  let some operators := stdlib.find? (·.path == ops.path) | throw <| IO.userError "missing ops module"
  unless library.errors.isEmpty && operators.errors.isEmpty && absent.isEmpty do
    let uses := library.uses.map fun (n, ref) => (lib.text n, ref)
    throw <| IO.userError s!"library: {library.errors}, {absent}, {uses}"
  let f ← parseSource "case.prvb" <|
    "use std::macros::{Expr, ConstArray, Option, Name, concat, Result, Error, Stmts, Var, Trait}; " ++ extra ++
    "fn size<U>(items: ConstArray<Expr<U>>) -> usize { items.len() } " ++
    "macro fn pick<T>(x: Expr<T>, ..xs: ConstArray<Expr<T>>) -> Expr<T> { " ++
    "let ys = xs.rev(); let n = size(ys); if ys.is_empty() { x } else { match ys.get(" ++ index ++
    ") { Option::Some(e) => e, Option::None => x, } } } " ++
    "fn read() -> bool { pick!(true, false) } " ++
    (match named with
     | none => ""
     | some args =>
        "#[derive(Copy, Literal)] struct Flags { on: bool, alt: Option<u32> } " ++
        "macro fn select(..xs: ConstArray<Expr<u32>>, opts: Flags) -> Expr<u32> { " ++
        "if opts.on { match xs.get(0usize) { Option::Some(e) => e, Option::None => `0u32`, } } " ++
        "else { match opts.alt { Option::Some(x) => `$x`, Option::None => `1u32`, } } } " ++
        "fn test(input: bool) -> u32 { select!(" ++ args ++ ") }")
  let (resolved, unsupported) := Resolve.resolveAll #[std, ⟨"app", false, #[f]⟩] #[]
  let #[app] := resolved | throw <| IO.userError "expected one application"
  unless app.errors.isEmpty && unsupported.isEmpty do
    throw <| IO.userError s!"resolution: {app.errors}, {unsupported}"
  let (results, missing) := checkAll
    #[{ typed ops operators with standard := true }, { typed lib library with standard := true },
      typed f app] false bits
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && checkedUses results f && codes == expected do
    throw <| IO.userError s!"array methods {index} {extra}: expected {expected}, got {codes}, skipped {results.map (·.skipped)}, unsupported {missing}"

-- A quote constructed in a generic helper receives that helper's
-- index, including a tuple formed by a previous helper.
private def relay (bits : Nat) : IO Unit := do
  let lib ← standardLibrary
  let f ← parseSource "case.prvb" "use std::macros::Expr;
        fn keep<U>(e: Expr<U>) -> Expr<U> { `{ let x: U = $e; x }` }
        fn pack<V>(e: Expr<V>) -> Expr<(V, bool)> { `($e, true)` }
        fn both<A>(e: Expr<A>) -> Expr<(A, bool)> { keep(pack(keep(e))) }
        macro fn wrap<T>(e: Expr<T>) -> Expr<(T, bool)> { both(e) }
        fn main() -> u32 {
            let (n, flag) = wrap!(43u32);
            let (x, y) = wrap!(true);
            if flag && x && y { n } else { 1u32 }
        }"
  let packages : Array SPackage := #[⟨"std", true, #[lib.src]⟩, ⟨"app", false, #[f]⟩]
  let (resolved, unsupported) := Resolve.resolveAll packages #[]
  let #[app] := resolved | throw <| IO.userError "expected one application"
  unless app.errors.isEmpty && unsupported.isEmpty do
    throw <| IO.userError s!"resolution: {app.errors}, {unsupported}"
  let (results, missing) := checkAll #[lib, typed f app] false bits
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && checkedUses results f && codes.isEmpty do
    throw <| IO.userError s!"relay: got {codes}, unsupported {missing}"

-- The proposition is checked at the call. Discharging the resulting
-- obligation with the caller's facts belongs to the proof checker.
private def known (bits : Nat) : IO Unit := do
  let lib ← standardLibrary
  let f ← parseSource "case.prvb" <|
    "use std::macros::Expr; " ++
    "macro fn known(p: Expr<Prop>) -> Expr<()> { `{ prove!($p); }` } " ++
    "fn f(n: u32) needs(@(n > 2u32)) { known!(n > 1u32); }"
  -- The resolver supplies the built-in Prop through std::logical.
  let logical ← parseSource "logical/api.prvb" ""
  let (resolved, unsupported) := Resolve.resolveAll #[⟨"std", true, #[lib.src, logical]⟩, ⟨"app", false, #[f]⟩] #[]
  let #[app] := resolved | throw <| IO.userError "expected one application"
  unless app.errors.isEmpty && unsupported.isEmpty do
    let uses := app.uses.map fun (n, ref) => (f.text n, ref)
    throw <| IO.userError s!"resolution: {app.errors}, {unsupported}, {uses}"
  let (results, missing) := checkAll #[lib, typed f app] false bits
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && results.all (·.skipped.isEmpty) && codes.isEmpty do
    throw <| IO.userError s!"known: got {codes}, unsupported {missing}"

/-- Resolve a type template in a second package. Changing just the quoted
primitive must affect the receiving signature. -/
private def typeUse (body : String) (expected : List String) : IO Unit := do
  let lib ← standardLibrary
  let dep ← parseSource "lib.prvb" <|
    "use std::macros::Type; pub macro fn word() -> Type { " ++ body ++ " }"
  let app ← parseSource "main.prvb" <|
    "use dep::word; fn take(x: word!()) -> word!() { x } fn f(x: u32) -> u32 { take(x) }"
  let packages : Array SPackage := #[⟨"std", true, #[lib.src]⟩, ⟨"dep", false, #[dep]⟩, ⟨"app", false, #[app]⟩]
  let (resolved, unsupported) := Resolve.resolveAll packages #[]
  let #[d, a] := resolved | throw <| IO.userError "missing package"
  unless unsupported.isEmpty && d.errors.isEmpty && a.errors.isEmpty do
    throw <| IO.userError s!"type resolution: {d.errors} {a.errors} {unsupported}"
  let files := #[lib, typed dep d, typed app a]
  let (results, missing) := checkAll files false 64
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && results.all (·.skipped.isEmpty) && codes == expected do
    throw <| IO.userError s!"type template {body}: expected {expected}, got {codes}, unsupported {missing}"

private def patternUse (body arms : String) (expected : List String) : IO Unit := do
  let lib ← standardLibrary
  let app ← parseSource "main.prvb" <|
    "use std::macros::Pat; macro fn first() -> Pat<bool> { " ++ body ++ " } " ++
    "fn f(x: bool) -> u32 { match x { " ++ arms ++ " } }"
  let packages : Array SPackage := #[⟨"std", true, #[lib.src]⟩, ⟨"app", false, #[app]⟩]
  let (resolved, unsupported) := Resolve.resolveAll packages #[]
  let #[a] := resolved | throw <| IO.userError "missing package"
  unless unsupported.isEmpty && a.errors.isEmpty do
    throw <| IO.userError s!"pattern resolution: {a.errors} {unsupported}"
  let (results, missing) := checkAll #[lib, typed app a] false 64
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && results.all (·.skipped.isEmpty) && codes == expected do
    throw <| IO.userError s!"pattern {body} in {arms}: expected {expected}, got {codes}, unsupported {missing}"

open Proverb.CoreSpec.Erase in
private def checkLinks (w : World) (sig : FnSig) : IO Unit := do
  let tb := Founded.tables w
  let (w, _) := Founded.prepare w tb
  let f := w.files[sig.file]!.src
  let source ← IO.ofExcept (MacroQuotes.checkProducer w tb sig)
  let layouts := source.layouts
  -- Two statement fragments, a concatenation without a constructor,
  -- and the implementation. The proof in gives contributes no argument.
  let #[a,b,c] := layouts | throw <| IO.userError "unexpected constructor count"
  unless a.inputs.size == 2 && b.inputs.size == 5 && c.inputs.size == 5 &&
      c.contracts.size == 4 do throw <| IO.userError s!"incorrect layouts {repr layouts}"
  let sites := layouts.zipIdx.map fun (l,i) =>
    let e := f.elems[l.node]!
    (⟨e.start, e.stop, i+20⟩ : MacroQuotes.Address)
  let ctor := fun (n count : Nat) => ({
    name := "app::make::$quote" ++ toString n, cAbi := false, result := .unit
    params := (List.range count).map fun i => (i, .value)
    locals := List.replicate count ("", .unit), body := none } : IFunction)
  let run := fun addr (ops : List IFunction) =>
    source.link addr { statics := [], structs := [], enums := [], functions := ops } 5
  let ops := [ctor 22 5, ctor 20 2, ctor 21 5]
  let entries ← IO.ofExcept (run sites ops)
  unless entries.map (fun q => (q.function,q.template,q.holes)) ==
      [(1,5,2), (2,6,5), (0,7,5)] do throw <| IO.userError "incorrect constructor order"
  let bad := fun addr fs (why : String) => do
    match run addr fs with
    | .error msg => unless msg == why do throw <| IO.userError msg
    | .ok _ => throw <| IO.userError s!"expected {why}"
  bad (sites.modify 0 fun x => { x with stop := x.stop+1 }) ops "missing or ambiguous source address"
  bad (sites.modify 1 fun x => { x with address := 20 }) ops "duplicate compiler address"
  bad sites ops.tail "missing quote constructor"
  bad sites (ctor 22 3 :: ops.tail) "invalid constructor signature"
  bad sites (ctor 21 5 :: ops) "ambiguous quote constructor"
  bad sites (ctor 23 1 :: ops) "unmatched quote constructor"
  bad sites ({ ctor 22 5 with result := .bool } :: ops.tail) "expected a handle result"
  bad sites ({ ctor 22 5 with params := List.replicate 5 (0,.value) } :: ops.tail)
    "duplicate operand slot"

  -- Reusing one evaluated fragment twice freshens its ordinary local
  -- and both bindings. The nested binding must disappear before the
  -- following initializer reads the previous value.
  let plans ← IO.ofExcept (MacroLocals.plans source)
  let operations : MacroLocals.Ops := ⟨5,8,9,some 10⟩
  let v := Proverb.CoreSpec.TreeRun.Val.binder 0 "v"
  let subject := Proverb.CoreSpec.TreeRun.Val.made 0 #[]
  let first := Proverb.CoreSpec.TreeRun.Val.made 5 #[subject,v]
  let again := Proverb.CoreSpec.TreeRun.Val.made 6 #[subject,v,v,v,v]
  let run := fun body tail => MacroLocals.place operations plans
    (.made 7 #[subject,.made 10 #[],body,tail,.made 10 #[]])
  let steps := Proverb.CoreSpec.TreeRun.Val.made 9 #[first,.made 9 #[again,again]]
  let trace ← IO.ofExcept (run steps (.binder 0 "renamed"))
  let expected : Array MacroLocals.Event := #[
    ⟨.param,0⟩, ⟨.gives,1⟩, ⟨.read,0⟩, ⟨.read,0⟩,
    ⟨.read,0⟩, ⟨.read,0⟩, ⟨.binding,2⟩,
    ⟨.read,2⟩, ⟨.binding,3⟩, ⟨.read,3⟩, ⟨.binding,4⟩, ⟨.read,2⟩, ⟨.binding,5⟩,
    ⟨.read,5⟩, ⟨.binding,6⟩, ⟨.read,6⟩, ⟨.binding,7⟩, ⟨.read,5⟩, ⟨.binding,8⟩, ⟨.read,8⟩, ⟨.read,0⟩]
  unless trace.events == expected do throw <| IO.userError s!"placement: {repr trace.events}"
  unless trace.binaries == #[⟨"===",2,3,4⟩, ⟨"===",4,5,6⟩, ⟨"&&",2,4,6⟩] do
    throw <| IO.userError s!"contract operands: {repr trace.binaries}"
  for attempt in [run again v, run steps (.binder 1 "v")] do
    unless attempt.toOption.isNone do throw <| IO.userError "unbound handle"

/-- The output predicate identifies a promised implementation. Even
when the producer returns a single quote it has no such input bound. -/
private def producerFiles (registration result body extra members subject support : String) :
    IO (Array TFile) := do
  let lib ← parseSource "macros/api.prvb" <|
    "#[attr(Lang { item: \"macros.struct\" })] pub struct Struct<S: ?Discard> {}
     #[attr(Lang { item: \"macros.impl\" })] pub struct Impl<S: ?Discard> {}
     #[attr(Lang { item: \"macros.const_array\" })] pub struct ConstArray<T> {}
     #[attr(Lang { item: \"macros.field\" })] pub struct Field {}
     #[attr(Lang { item: \"macros.fragments\" })] pub struct Fragments<K> {}
     #[attr(Lang { item: \"macros.stmts\" })] pub type Stmts = Fragments<()>;
     #[attr(Lang { item: \"macros.var\" })] pub struct Var<T> {}
     #[attr(Lang { item: \"macros.any\" })] struct OpaqueIndex {}
     impl<T> Var<T> { pub fn receiver() -> Var<T>; pub fn new() -> Var<T>; }" ++ support
  let f ← parseSource "case.prvb" <| "use std::macros::{Struct, Impl, Field, ConstArray, Var, Stmts};
    trait Label { " ++ members ++ " } trait Other {}
    " ++ registration ++ "
    macro fn make<" ++ subject ++ ">(s: Struct<S>) -> Impl<" ++ result ++ "> { " ++ body ++ " }
    " ++ extra
  let marker ← parseSource "marker/api.prvb" ""
  let any ← parseSource "any/api.prvb" ""
  let (resolved, unsupported) := Resolve.resolveAll
    #[⟨"std", true, #[lib, any, marker]⟩, ⟨"app", false, #[f]⟩] #[]
  let #[app] := resolved | throw <| IO.userError "expected one application"
  unless app.errors.isEmpty && unsupported.isEmpty do
    throw <| IO.userError s!"resolution: {app.errors}, {unsupported}"
  let file := typed f app
  let (library, missing) := Resolve.resolveAll #[⟨"std", true, #[lib, marker]⟩] #[]
  let #[r,_] := library | throw <| IO.userError "expected one library"
  unless r.errors.isEmpty && missing.isEmpty do throw <| IO.userError "library resolution"
  let files := #[{ typed lib r with standard := true }, file]
  return files

private def producer (registration result body : String) (expected : List String)
    (extra := "") (members := "")
    (inspectProducer : World → FnSig → IO Unit := fun _ _ => pure ()) (subject := "S")
    (support := "") : IO Unit := do
  let files ← producerFiles registration result body extra members subject support
  let file := files[1]!
  let f := file.src
  let w := build files
  let some entry := f.child 0 "MacroItem" | throw <| IO.userError "missing producer"
  let some i := w.fnOf[keyOf file entry]? | throw <| IO.userError "missing producer signature"
  let sig := w.fns[i]!
  unless w.localFns.isEmpty && w.instances.all (·.file == 0) do
    throw <| IO.userError "quoted declaration escaped into the producer scope"
  if result == "S: Label" then
    let some label := f.child 0 "TraitItem" | throw <| IO.userError "missing trait"
    let some marker := w.lang["macros.impl"]? | throw <| IO.userError "missing Impl"
    unless sig.ret == .adt marker [.param 0, .trait (keyOf file label) []] && sig.bounds.isEmpty &&
        sig.outputTrait == some { key := keyOf file label, receiver := .param 0 } do
      throw <| IO.userError s!"incorrect implementation signature: {sig.text}"
  inspectProducer w sig
  let (results, missing) := checkAll files false
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && results.all (·.skipped.isEmpty) && codes == expected do
    throw <| IO.userError s!"{registration} {result} {body}: expected {expected}, got {codes}, unsupported {missing}"

#eval do
  let helper := "fn build<S>(s: Struct<S>) -> Impl<S: Label> { `impl Label for S {}` }"
  producer "derive Label using make;" "S: Label" "build(s)" [] helper
  producer "" "S: Other" "build(s)" ["P0200"] helper

/- Concrete dispatch in an inactive method still counts. A written
override of the same trait and a disconnected reader are both legal. -/
#eval do
  let method := fun (value : String) => "`impl Label for S { fn read(&self) -> u32 { " ++ value ++ " } }`"
  let ok := method "42u32"
  let calls := method "helper()"
  for (body, tailCall, helpers, reader) in
      [(calls, "a.read()", 2, "later"), (calls, "A::read(&a)", 2, "later"),
       ("if true { " ++ ok ++ " } else { " ++ calls ++ " }", "a.read()", 2, "later"),
       (ok, "a.read()", 0, ""), (calls, "b.read()", 3, ""),
       (calls, "relay(&b)", 5, ""), (calls, "ignore(&c)", 3, ""),
       (calls, "let _x = relay(&c); relay(&b)", 7, "inner"),
       (calls, "let x = Wrap { value: b }; via(&x)", 6, ""),
       (calls, "let x = Wrap { value: c }; via(&x)", 7, "inner"),
       (calls, "let x = Outer { item: Wrap { value: c } }; via(&x)", 8, "inner"),
       (calls, "let x = Outer { item: Wrap { value: b } }; via(&x)", 7, ""),
       (calls, "via(&a)", 4, "invoke"), (calls, "skip(&a)", 3, ""),
       (calls, "via(&c)", 6, "inner"), (calls, "via(&b)", 5, ""),
       (calls, "let _r = flip(&c, &c); flip(&b, &b)", 6, ""),
       (calls, "let _r = flip(&b, &b); flip(&c, &c)", 6, ""),
       (calls, "let _r = flip(&c, &c); flip(&c, &b)", 7, "inner"),
       (calls, "pack(c, &b)", 9, "inner"),
       (calls, "pack(B {}, &b)", 8, ""),
       (calls, "b.apply(&c)", 5, "inner"), (calls, "b.apply(&b)", 4, ""),
       (calls, "flip(&c, &b)", 6, "inner"), (calls, "flip(&b, &b)", 5, ""),
       (calls, "let w = Wrap { value: c }; w.read()", 6, "inner"),
       (calls, "let w = Wrap { value: b }; w.read()", 5, "")] do
    let files ← producerFiles "derive Label using make;" "S: Label" body
      ("#[derive(Label)] struct A {}
        struct B {}
        impl Label for B { fn read(&self) -> u32 { 1u32 } }
        struct Wrap<T> { value: T }
        impl<T: Label> Label for Wrap<T> { fn read(&self) -> u32 { invoke(&self.value) } }
        struct C {}
        impl Label for C { fn read(&self) -> u32 { inner(A {}) } }
        fn inner(a: A) -> u32 { a.read() }
        fn helper() -> u32 { later(A {}, B {}, C {}) }
        fn later(a: A, b: B, c: C) -> u32 { " ++ tailCall ++ " }
        trait Apply { fn apply<T: Label>(&self, other: &T) -> u32; }
        impl Apply for B { fn apply<T: Label>(&self, other: &T) -> u32 { other.read() } }
        impl Apply for C { fn apply<T: Label>(&self, other: &T) -> u32 { 0u32 } }
        fn pack<T: Label>(x: T, b: &B) -> u32 { let z = Wrap { value: x }; flip(&z, &b) }
        fn flip<T: Label, R: Apply>(y: &T, x: &R) -> u32 { x.apply(&y) }
        trait Parent: Label {} trait Child: Parent {}
        struct Outer<T> { item: T }
        impl<T: Label> Label for Outer<T> { fn read(&self) -> u32 { self.item.read() } }
        impl<T: Parent> Parent for Outer<Wrap<T>> {}
        impl<T: Child> Child for Outer<Wrap<T>> {}
        impl<T: Parent> Parent for Wrap<T> {}
        impl<T: Child> Child for Wrap<T> {}
        impl Parent for A {} impl Child for A {}
        impl Parent for B {} impl Child for B {}
        impl Parent for C {} impl Child for C {}
        fn skip<T: Child>(x: &T) -> u32 { 1u32 }
        fn via<T: Child>(x: &T) -> u32 { invoke(&x) }
        fn relay<T: Label>(x: &T) -> u32 { invoke(&x) }
        fn invoke<T: Label>(x: &T) -> u32 { x.read() }
        fn ignore<T: Label>(x: &T) -> u32 { 0u32 }")
      "fn read(&self) -> u32;" "S" ""
    let w : World := build files
    let some sig := w.fns.find? (fun (s : FnSig) => s.name == "make") | throw <| IO.userError "missing producer"
    let some a := w.adts.toList.find? (fun (x : String × Adt) => x.2.name == "A") | throw <| IO.userError "missing subject"
    let tb := Founded.tables w
    let (prepared,_) := Founded.prepare w tb
    let inst ← IO.ofExcept (MacroStage.provisional prepared tb sig a.1)
    let report ← IO.ofExcept (MacroStage.inspect w #[inst])
    unless report.helpers.size == helpers && report.reads.size == (if reader.isEmpty then 0 else 1) &&
        report.reads.all (fun r => w.fns.any fun s =>
          s.file == r.file && s.node == r.caller && s.name == reader) do
      throw <| IO.userError s!"unexpected helper closure for {body} {tailCall}, got {report.helpers.size} and {repr report.reads}"

#eval do
  producer "derive Label using make;" "S: Label"
    "let v: Var<bool> = Var::new();
     let a: Stmts = `let $v = true;`;
     let b: Stmts = `let copy = $v; { let $v = copy; }; let $v = $v;`;
     let steps: Stmts = `$a $b`;
     let me: Var<S> = Var::receiver();
     `impl Label for S { fn read(&$me) -> bool gives(@(($me === $me) && ($me === $me))) { $steps; $v # (paired(&$me)) } }`"
    [] "logic fn paired<T>(x: &T) -> @((x === x) && (x === x)) { _ }"
    "fn read(&self) -> bool gives(@((self === self) && (self === self)));" checkLinks

-- Check the method at definition time, even when there is no derive
-- request or the guest would select a different constructor.
#eval do
  let check := fun (ty body : String) (codes : List String) => do
    let sig := "fn read(&self, x: bool) -> " ++ ty ++ " gives(@(true))"
    let quote := fun tail => "`impl Label for S { " ++ sig ++ " { let h = proved(); " ++ tail ++ " } }`"
    let good := quote (if ty == "bool" then "x # (h)" else "() # (h)")
    for (code, selected) in [(quote body, 0), ("let _flag = true; " ++ quote body, 0),
        ("if true { " ++ good ++ " } else { " ++ quote body ++ " }", 0),
        ("if false { " ++ quote body ++ " } else { " ++ good ++ " }", 1)] do
      let inspect := fun (w : World) (s : FnSig) => do
        let tb := Founded.tables w
        let (w, _) := Founded.prepare w tb
        let program := MacroProgram.compile w tb s
        if !codes.isEmpty then
          unless program matches .error "invalid producer" do
            throw <| IO.userError "invalid quoted method reached lowering"
        else
          let p ← IO.ofExcept program
          -- The subject view and type handle precede the quote handles.
          let .ok ((.returned (.made tag _), _), #[]) := p.run [.fields 0, .code]
            | throw <| IO.userError "expected an implementation"
          unless tag == 2 + selected && p.sources.size == 1 do
            throw <| IO.userError "wrong implementation or proof helper in guest"
      producer "derive Label using make;" "S: Label" code codes
        "logic fn proved() -> @(true) { _ }" (sig ++ ";") inspect
  check "bool" "if x { return x # (h); } false # (h)" []
  check "bool" "return if x { x # (h) } else { false # (h) };" []
  check "bool" "if x { return x; } false # (h)" ["P0271"]
  check "bool" "if x { x # (_) } else { false # (h) }" ["P0271"]
  check "bool" "match x { true => x, false => x # (h) }" ["P0271"]
  check "bool" "let p: @(true) = _; x # (p)" ["P0271"]
  check "bool" "x # (false)" ["P0200"]
  check "()" "return;" ["P0271"]
  check "()" "if x { return () # (h); }" ["P0271"]
  check "()" "if x { return () # (h); } else { () # (h) }" []

-- A residual reaching the method cannot carry its evidence. A residual
-- caught inside a try block leaves the method's written return intact.
#eval do
  let carrier := "
    #[attr(Lang { item: \"try\" })] pub trait Try { type Output; type Residual; }
    #[attr(Lang { item: \"option\" })] pub enum Option<T> { Some(T), None }
    impl<T> Try for Option<T> { type Output = T; type Residual = (); }"
  let sig := "fn read(&self, x: Option<u32>) -> Option<u32> gives(@(true))"
  let check := fun (tail : String) (codes : List String) =>
    producer "derive Label using make;" "S: Label"
      ("`impl Label for S { " ++ sig ++ " { let h = proved(); " ++ tail ++ " } }`") codes
      "use std::macros::Option; logic fn proved() -> @(true) { _ }" (sig ++ ";")
      (support := carrier)
  check "let _n = x?; x # (h)" ["P0271"]
  check "let v: Option<u32> = try { x? }; v # (h)" []

/-- Repeating a proof-producing call must freshen the ordinary output
as well as the two generated bindings. The last proof is returned. -/
private def checkProofLocals (w : World) (sig : FnSig) : IO Unit := do
  let tb := Founded.tables w
  let (w, _) := Founded.prepare w tb
  let source ← IO.ofExcept (MacroQuotes.checkProducer w tb sig)
  let plans ← IO.ofExcept (MacroLocals.plans source)
  let ops : MacroLocals.Ops := ⟨1,3,4,some 5⟩
  let ty := Proverb.CoreSpec.TreeRun.Val.made 0 #[]
  let v := Proverb.CoreSpec.TreeRun.Val.binder 0 "value"
  let p := Proverb.CoreSpec.TreeRun.Val.binder 1 "value"
  let step := Proverb.CoreSpec.TreeRun.Val.made 1 #[ty,v,p]
  let run := fun last => MacroLocals.place ops plans (.made 2 #[ty,.made 4 #[step,step],v,last])
  let trace ← IO.ofExcept (run p)
  let expected : Array MacroLocals.Event := #[
    ⟨.result,0⟩, ⟨.gives,1⟩, ⟨.read,0⟩,
    ⟨.output,2⟩, ⟨.binding,3⟩, ⟨.read,2⟩, ⟨.binding,4⟩,
    ⟨.output,5⟩, ⟨.binding,6⟩, ⟨.read,5⟩, ⟨.binding,7⟩, ⟨.read,6⟩, ⟨.read,7⟩]
  unless trace.events == expected do throw <| IO.userError s!"proof outputs: {repr trace.events}"
  unless (run v).toOption.isNone do throw <| IO.userError "read result as proof"

#eval do
  producer "derive Label using make;" "S: Label"
    "let v: Var<bool> = Var::new();
     let p: Var<Any> = Var::new();
     let step: Stmts = `let $v # evidence = yes(); let $p = evidence;`;
     let both: Stmts = `$step $step`;
     `impl Label for S { fn read() -> (r: bool) gives(@(r)) { $both; $v # ($p) } }`"
    [] "fn yes() -> (r: bool) gives(@(r)) { true }"
    "fn read() -> (r: bool) gives(@(r));" checkProofLocals

#eval do
  let register := "derive Label using make;"
  let emit := "`impl Label for S {}`"
  producer register "S: Label" emit []
  let generic := "#[attr(Lang { item: \"macros.generic\" })] pub struct Generic {}
    pub fn parameters() -> Fragments<Generic>;"
  producer register "S: Label"
    "let gs = parameters(); `impl<$gs> Label for S {}`" []
    "use std::macros::parameters;" (support := generic)
  producer register "S: Label" "let gs = true; `impl<$gs> Label for S {}`" ["P0271"]
    (support := generic)
  producer register "S: Label" emit [] (subject := "S: ?Discard")
  producer "" "S: Label" emit ["P0272"] (subject := "S: ?Discard + Copy")
  producer register "S: Label" emit []
    "fn join(a: Stmts, b: Stmts) -> Stmts { `$a $b` }"
  producer register "S: Label" emit ["P0271"]
    "use std::macros::Fragments; fn bad(a: Fragments<bool>, b: Stmts) -> Stmts { `$a $b` }"
  producer register "S: Label" ("let _fs: ConstArray<Field> = s.fields; " ++ emit) []
  producer register "S: Label" "if true { `impl Label for S {}` } else { `impl Other for S {}` }" ["P0271"]
  producer "derive Other using make;" "S: Label" emit ["P0271"]
  producer (register ++ register) "S: Label" emit ["P0271"]
  producer "" "u32: Label" emit ["P0272"]
  producer register "S: Label" emit ["P0272"] "fn misuse() { make!(); }"


-- Direct and computed trait quotes must authorize the same subjects.
private def checkSubjectBound (allow : Bool) (w : World) (sig : FnSig) : IO Unit := do
  let some (key,_) := w.adts.toList.find? (·.2.name == "Linear")
    | throw <| IO.userError "missing linear subject"
  let result := MacroFields.check w (Founded.tables w) sig key 2 #[] #[] #[]
  if allow then
    discard <| IO.ofExcept result
  else unless result matches .error "subject requires Discard" do
    throw <| IO.userError "missing subject bound"

#eval do
  for lead in ["", "let _flag = true; "] do
    let check := fun (subject : String) (allow : Bool) => do
      producer "derive Label using make;" "S: Label"
        (lead ++ "`impl Label for S { fn flag(&self) -> bool { true } }`") []
        "#[derive(!Discard)] struct Linear {}" "fn flag(&self) -> bool;" (checkSubjectBound allow) subject
    check "S" false
    check "S: ?Discard" true
    producer "derive Label using make;" "S: Label"
      (lead ++ "`impl Label for S { fn flag(&self) -> bool { 1u32 } }`")
      ["P0200"] "" "fn flag(&self) -> bool;" (subject := "S: ?Discard")

#eval do
  let check := fun (body : String) (codes : List String) =>
    producer "derive Label using make;" "S: Label" body codes ""
      "fn read(&self) -> u32; fn defaulted(&self) -> bool { true }"
  check "`impl Label for S { fn read(&self) -> u32 { 1u32 } }`" []
  check "`impl Label for S { fn read(&self) -> bool { true } }`" ["P0271"]
  check "`impl Label for S { fn read(self) -> u32 { 1u32 } }`" ["P0271"]
  check "`impl Label for S { fn read(&self) -> u32 { true } }`" ["P0200"]
  check "`impl Label for S {}`" ["P0271"]
  check "if true { `impl Label for S { fn read(&self) -> u32 { 0u32 } }` } else {
    `impl Label for S { fn read(&self) -> u32 { true } }` }" ["P0200"]

#eval do
  let check := fun (code : String) (codes : List String) =>
    producer "derive Label using make;" "S: Label"
      ("let me: Var<S> = Var::receiver(); let x: Var<u32> = Var::new();
        let bad: Var<bool> = Var::new(); let steps: Stmts = `let _ = 1u32;`; " ++ code)
      codes "" "fn read(&self, x: u32) -> u32;"
  check "`impl Label for S { fn read(&$me, $x: u32) -> u32 { $steps; $x } }`" []
  check "`impl Label for S { fn read(&$bad, $x: u32) -> u32 { $x } }`" ["P0271"]
  check "`impl Label for S { fn read(&$me, $bad: u32) -> u32 { 1u32 } }`" ["P0271"]
  check "`impl Label for S { fn read(&$me, $x: u32) -> u32 { $bad } }`" ["P0200"]

#eval do
  let check := fun (code : String) (codes : List String) =>
    producer "derive Label using make;" "S: Label"
      ("let p: Var<Any> = Var::new();
        let steps: Stmts = `let $p = proved();`; " ++ code)
      codes "logic fn proved() -> @(true) { _ }" "fn get() -> bool gives(@(true));"
  check "`impl Label for S { fn get() -> bool gives(@(true)) { $steps; true # ($p) } }`" []
  check "`impl Label for S { fn get() -> bool gives(@(true)) { $steps; $p # ($p) } }`" ["P0271"]

open Proverb.CoreSpec.Erase Proverb.CoreSpec.TreeRun in
private def checkLowering (w : World) (tb : Founded.Tables) (sig : FnSig)
    (src : MacroQuotes.Checked) (op : IFunction) : IO Unit := do
  let some choose := w.fns.find? (·.name == "choose") | throw <| IO.userError "missing choose"
  let checked ← IO.ofExcept (MacroQuotes.checkProducer w tb choose)
  let #[(operationNode,_)] := checked.requests | throw <| IO.userError "missing conditional requirement"
  let span := checked.file.src.elems[operationNode]!
  let address : MacroQuotes.Address := ⟨span.start,span.stop,22⟩
  let lower := MacroLower.lower w tb choose .unit
  if (lower #[]).isOk || (lower #[address,address]).isOk then
    throw <| IO.userError "invalid source mapping accepted"
  let body ← IO.ofExcept (lower #[address])
  let program : IProgram := { statics := [], structs := [], enums := []
                              functions := [body,{op with name := "app::choose::$require22"}] }
  let runIf := fun flag => MacroRun.expandObserved [1] program "app::choose" [⟨1,0,1⟩]
    [.flag flag,.code,.code,.code]
  let .ok ((.returned (.made 2 #[]),_),#[]) := runIf false
    | throw <| IO.userError "unselected branch requested evidence"
  let .ok ((.returned (.made 4 #[.made 1 #[]]),_),#[.made 4 #[.made 1 #[]]]) := runIf true
    | throw <| IO.userError "lost executed requirement"
  let #[layout] := src.layouts | throw <| IO.userError "missing layout"
  let e := src.file.src.elems[layout.node]!
  let sites : Array MacroQuotes.Address := #[⟨e.start,e.stop,25⟩]
  let entry ← IO.ofExcept (MacroLower.lower w tb sig .unit sites)
  let quoteFn : IFunction := { op with name := "app::capture::$quote25"
                                       params := (List.range 4).map (·, .value)
                                       locals := List.replicate 4 ("", .unit) }
  let p := { program with functions := [entry,quoteFn] }
  let qs ← IO.ofExcept (src.link sites p 0)
  let .ok (.returned (.made 6 #[.made 5 #[], .made 3 #[], .made 0 #[], .made 1 #[]]),_) :=
      MacroRun.expand p "app::capture" qs (List.replicate 6 .code)
    | throw <| IO.userError "changed generic, witness or splice order"
  let some assemble := w.fns.find? (·.name == "assemble") | throw <| IO.userError "missing assemble"
  let seqProgram ← IO.ofExcept (MacroProgram.compile w tb assemble)
  unless seqProgram.sources.size == 1 && seqProgram.names.isEmpty && seqProgram.arrays.isEmpty &&
      seqProgram.sites.isEmpty && seqProgram.quotes.length == 2 do
    throw <| IO.userError "unreachable operations entered the guest"
  let runJoin := fun flag => (seqProgram.run [.code,.code,.flag flag]).map Prod.fst
  let .ok (.returned (.made 4 #[.made 4 #[.made 3 #[], .made 0 #[]], .made 1 #[]]),_) := runJoin true
    | throw <| IO.userError "changed statement sequence order or omitted update"
  let .ok (.returned (.made 4 #[.made 4 #[.made 3 #[], .made 1 #[]], .made 0 #[]]),_) := runJoin false
    | throw <| IO.userError "lost branch-local statement binding"

open Proverb.CoreSpec.Erase Proverb.CoreSpec.TreeRun in
private def checkIteration (w : World) (tb : Founded.Tables) : IO Unit := do
  let some display := w.fns.find? (·.name == "display") | throw <| IO.userError "missing display"
  let labels ← IO.ofExcept (MacroProgram.compile w tb display)
  unless labels.names.length == 3 do throw <| IO.userError "unlinked variable operations"
  for (flag,text) in [(true,"a"),(false,"b")] do
    let .ok ((.returned (.binder _ name),_),#[]) := labels.run [.flag flag]
      | throw <| IO.userError "missing fresh variable"
    unless name == text do throw <| IO.userError "wrong name literal"
  for (name,code) in [("compare_type","P0206"), ("match_type","P0271"), ("make_type","P0271")] do
    let some bad := w.fns.find? (·.name == name) | throw <| IO.userError "missing opacity probe"
    let some (.ok st) := checkFn w tb bad | throw <| IO.userError s!"unsupported {name}"
    unless st.errors.toList.map Prod.fst == [code] do throw <| IO.userError s!"{name}: {st.errors}"
  -- The environment after lifting a callback is explicit here. The last
  -- invocation must read its own field, even with the same fallback.
  let some cap := w.fns.find? (·.name == "use_capture") | throw <| IO.userError "missing callback"
  let lifted ← IO.ofExcept (MacroProgram.compile w tb cap)
  for (count,flag,expected) in [(0,true,2),(1,true,3),(2,true,4),(2,false,2)] do
    let .ok ((.returned (.made actual #[]),_),#[]) := lifted.run [.fields count,.flag flag,.code]
      | throw <| IO.userError "callback lost a type handle"
    unless actual == expected do throw <| IO.userError s!"wrong callback environment {actual}"
  let some project := w.fns.find? (·.name == "project_type") | throw <| IO.userError "missing type view"
  let projection ← IO.ofExcept (MacroProgram.compile w tb project)
  let .ok ((.returned (.made 2 #[]),_),#[]) := projection.run [.fields 0,.code,.code]
    | throw <| IO.userError "wrong subject type input"
  let .ok ((.returned (.made 3 #[]),_),#[]) := projection.run [.fields 1,.code,.code]
    | throw <| IO.userError "wrong field type input"
  let some entry := w.fns.find? (·.name == "visit") | throw <| IO.userError "missing visitor"
  let checked ← IO.ofExcept (MacroQuotes.checkProducer w tb entry)
  let [(n,_)] := checked.calls | throw <| IO.userError "missing guest call"
  unless checked.indices[n]? == some #[.param 0] do throw <| IO.userError "wrong guest index"
  let abi : MacroLower.ViewABI := ⟨.unit,.enum "option",.unit⟩
  if (MacroLower.lower w tb entry .unit #[] (some abi)).isOk then
    throw <| IO.userError "accepted unlinked index"
  let program ← IO.ofExcept (MacroProgram.compile w tb entry)
  unless program.sources.size == 2 && program.indices == #[(0,0)] && program.sites.size == 1 &&
      program.arrays.length == 2 && program.names.isEmpty do
    throw <| IO.userError "wrong reachable guest operations"
  let run := fun size => program.run [.fields size,.code,.code]
  let .ok ((.returned (.made 1 #[]),_),#[]) := run 0 | throw <| IO.userError "empty iterator"
  let .ok ((.returned (.made tag #[.made 4 #[]]),_),#[.made first #[.made 3 #[]],.made last #[.made 4 #[]]]) :=
      run 2 | throw <| IO.userError "unexpected field visit order"
  let #[site] := program.sites | throw <| IO.userError "missing site"
  unless tag == 5 + site.template && first == tag && last == tag do
    throw <| IO.userError "unregistered field requirement"

open Proverb.CoreSpec.TreeRun in
private def checkDelegated (w : World) (tb : Founded.Tables) : IO Unit := do
  let some sig := w.fns.find? (·.name == "delegated") | throw <| IO.userError "missing delegated"
  let some (subject,_) := w.adts.toList.find? (·.2.name == "Duo") | throw <| IO.userError "missing Duo"
  -- The same helper is reached twice, through different permutations.
  let some mix := w.fns.find? (·.name == "mix") | throw <| IO.userError "missing mix"
  let m ← IO.ofExcept (MacroProgram.compile w tb mix)
  let layouts ← IO.ofExcept m.plans
  let ((.returned output,_),_) ← IO.ofExcept (m.run [.code,.code])
    | throw <| IO.userError "mix failed"
  let tag : MacroProgram.Program → Nat → String → IO Nat := fun prog base name => do
    let some op := prog.quotes.find? (fun q => (prog.ir.functions[q.function]?.map (·.name)) == some name)
      | throw <| IO.userError s!"missing {name}"
    pure (base + op.template)
  let joins : MacroLocals.Ops := ⟨2,← tag m 2 "$statements_empty",← tag m 2 "$statements_append",none⟩
  let apply := fun second => MacroLocals.place joins layouts output
    { types := #[.param 0,.param 1], scope := { next := 2, active := [⟨2,0,0,false⟩,⟨4,1,second,false⟩] } }
  let mixed ← IO.ofExcept (apply 1)
  unless (mixed.events.filter (·.role == .read)).map (·.destination) == #[0,1] do
    throw <| IO.userError "lost a forwarded variable"
  if (apply 0).isOk then throw <| IO.userError "collapsed helper arguments"
  let .made _ #[.made ctor #[.made key _,a],_] := output
    | throw <| IO.userError "missing forwarded indices"
  let malformed := MacroLocals.place joins layouts (.made ctor #[.made key #[],a])
  unless malformed matches .error "wrong type projection arity" do
    throw <| IO.userError "accepted malformed type projection"
  let p ← IO.ofExcept (MacroProgram.compile w tb sig)
  let plans ← IO.ofExcept p.plans
  let ((.returned body,_),log) ← IO.ofExcept (p.run [.fields 2,.code,.code])
    | throw <| IO.userError "delegated producer failed"
  let ops : MacroLocals.Ops := ⟨5,← tag p 5 "$statements_empty",← tag p 5 "$statements_append",← tag p 5 "$receiver"⟩
  -- The first two host calls create the name and handle for a method
  -- parameter. The entry's u32 local takes index 0 before the helper's S.
  let seeded := fun ty => MacroLocals.place ops plans body
    { scope := { next := 1, active := [⟨2,0,ty,false⟩] } }
  let trace ← IO.ofExcept (seeded 1)
  unless trace.selections.size == 4 && trace.selections.all (·.source.path == "app::piece") do
    throw <| IO.userError "lost helper selector identity"
  let check := MacroFields.check w tb sig subject 3 p.sites log
  let (_,projections) ← IO.ofExcept (check trace.selections)
  unless projections.map (·.witness.ordinal) == #[0,0,1,1] do
    throw <| IO.userError "wrong helper field witnesses"
  let some (_,entry) := p.sources[0]? | throw <| IO.userError "no entry"
  if (check (trace.selections.map fun x => {x with source := entry})).isOk then
    throw <| IO.userError "accepted selector in wrong source"
  let wrong := trace.selections.map fun x => { x with arguments := #[.param 1] }
  unless check wrong matches .error "field witness target mismatch" do
    throw <| IO.userError "accepted a different witness subject"
  -- Discarded witnesses must agree with the input view before any run.
  -- Check both a conflicting route and an unambiguous but wrong route.
  for name in ["both","wrong"] do
    let some bad := w.fns.find? (·.name == name) | throw <| IO.userError s!"missing {name}"
    unless MacroProgram.compile w tb bad matches .error "field witness belongs to another subject" do
      throw <| IO.userError s!"accepted a requirement on a different subject in {name}"
  if (seeded 0).isOk then throw <| IO.userError "confused helper and entry variable types"
  for (index,_) in p.indices do
    if (MacroLocals.place ops plans (.made (5+index) #[])).isOk then
      throw <| IO.userError "accepted a type argument as a statement"

open Proverb.CoreSpec.Erase Proverb.CoreSpec.TreeRun in
private def checkFields (w : World) (tb : Founded.Tables) (sig : FnSig)
    (hole : Nat) : IO Unit := do
  let some helper := w.fns.find? (·.name == "checked") | throw <| IO.userError "missing helper"
  let some (row,_) := w.adts.toList.find? (·.2.name == "Row") | throw <| IO.userError "missing Row"
  let some explain := w.fns.find? (·.name == "explained") | throw <| IO.userError "missing explained"
  let program ← IO.ofExcept (MacroProgram.compile w tb explain)
  let .ok ((.returned _,_),observed) := program.run [.fields 3,.code]
    | throw <| IO.userError "could not run explained"
  unless observed.size == 3 do throw <| IO.userError "lost discarded requirement"
  match MacroFields.check w tb explain row 2 program.sites observed #[] with
  | .error msg => unless msg.startsWith "missing field evidence" && msg.endsWith ": label needed" do
      throw <| IO.userError msg
  | .ok _ => throw <| IO.userError "message suppressed an obligation"
  let src ← IO.ofExcept (MacroQuotes.checkProducer w tb sig)
  let req ← IO.ofExcept (MacroQuotes.checkProducer w tb helper)
  let #[(node,_)] := req.requests | throw <| IO.userError "missing requirement"
  let e := req.file.src.elems[node]!
  let op : IFunction := {
    name := "app::checked::$require20", cAbi := false, result := .unit
    params := [(0,.value)], locals := [("",.unit)], body := none }
  checkLowering w tb sig src op
  checkIteration w tb
  checkDelegated w tb
  let link := fun ops => MacroFields.sites req #[⟨e.start,e.stop,20⟩]
    { statics := [], structs := [], enums := [], functions := ops } [⟨0,4,1⟩]
  let sites ← IO.ofExcept (link [op])
  if let .ok _ := link [op,op] then throw <| IO.userError "ambiguous requirement accepted"
  let run := MacroFields.check w tb sig row 2 sites
  let field := fun n => Val.made 9 #[.made n #[]]
  let uses : Array MacroLocals.Selection := #[⟨src,#[.param 0],hole,0,field 3⟩,⟨src,#[.param 0],hole,1,field 2⟩]
  -- The subject permission applies even when the guest never requested
  -- a field. The existential witness has its own Discard bound.
  let some (holder,_) := w.adts.toList.find? (·.2.name == "Holder")
    | throw <| IO.userError "missing Holder"
  let some borrowed := w.fns.find? (·.name == "borrowed")
    | throw <| IO.userError "missing linear helper"
  let loose ← IO.ofExcept (MacroQuotes.checkProducer w tb borrowed)
  let #[(reqNode,_)] := loose.requests | throw <| IO.userError "missing linear requirement"
  let pos := loose.file.src.elems[reqNode]!
  let borrowOp := { op with name := "app::borrowed::$require20" }
  let allow ← IO.ofExcept (MacroFields.sites loose #[⟨pos.start,pos.stop,20⟩]
    { statics := [], structs := [], enums := [], functions := [borrowOp] } [⟨0,4,1⟩])
  -- Holder has a single field, so the constructor range begins at 2 + 1.
  let observed := #[Val.made (2+1+4) #[.made 2 #[]]]
  unless MacroFields.check w tb sig holder 2 allow #[] #[] matches .error "subject requires Discard" do
    throw <| IO.userError "omitted the subject bound on an empty observation log"
  unless MacroFields.check w tb borrowed holder 2 sites observed #[] matches .error "field requires Discard" do
    throw <| IO.userError "the subject permission weakened a field requirement"
  let (accepted,_) ← IO.ofExcept (MacroFields.check w tb borrowed holder 2 allow observed #[])
  unless accepted.size == 1 do throw <| IO.userError "lost the linear field"
  let copies := allow.map fun site => { site with requirement := { site.requirement with copy := true } }
  unless MacroFields.check w tb borrowed holder 2 copies observed #[] matches .error "field requires Copy" do
    throw <| IO.userError "a discarded witness skipped its Copy requirement"
  let (log,ps) ← IO.ofExcept (run #[field 2,field 3] uses)
  unless log.size == 2 && ps.map (·.witness.field.name) == #["b","a"] do
    throw <| IO.userError "lost field identity"
  let bad := fun xs ys (why : String) => do
    match run xs ys with
    | .error msg => unless msg == why do throw <| IO.userError msg
    | .ok _ => throw <| IO.userError s!"expected {why}"
  bad #[field 2] uses "unobserved field requirement"
  let wrong := sites.map fun site => { site with requirement := { site.requirement with traits := [] } }
  if (MacroFields.check w tb sig row 2 wrong #[field 2,field 3] uses).isOk then
    throw <| IO.userError "weakened field witness accepted"
  bad #[field 5] #[] "invalid field input"
  bad #[.made 8 #[.made 2 #[]]] #[] "unknown requirement"
  -- An unused requirement on c still needs evidence.
  match run #[field 2,field 4] #[] with
  | .error msg => unless msg.startsWith "missing field evidence" do throw <| IO.userError msg
  | .ok _ => throw <| IO.userError "discarded missing evidence"

/-- Quote-local field witnesses are generative. Repeating one witness
across receivers shares its type. Opening another never equates them. -/
private def project (body : String) (expected : List String) (openings : Nat) : IO Unit := do
  let lib ← parseSource "macros/api.prvb"
    "#[attr(Lang { item: \"macros.struct\" })] pub struct Struct<S> {}
     #[attr(Lang { item: \"macros.type\" })] pub struct Type {}
     #[attr(Lang { item: \"macros.const_array\" })] pub struct ConstArray<T> {}
     #[attr(Lang { item: \"macros.some\" })] pub struct Some<P> {}
     #[attr(Lang { item: \"macros.field_of\" })] pub struct FieldOf<S,T> {}
     #[attr(Lang { item: \"macros.field\" })] pub struct Field {}
     #[attr(Lang { item: \"macros.var\" })] pub struct Var<T> {}
     #[attr(Lang { item: \"macros.stmts\" })] pub struct Stmts {}
     #[attr(Lang { item: \"macros.name\" })] pub struct Name {}
     impl<T> Var<T> {
       #[attr(Lang { item: \"macros.var.new\" })] pub fn new(name: Name) -> Var<T>;
     }"
  let f ← parseSource "case.prvb" <| "use std::macros::{Struct, Var, Stmts, Field, FieldOf, Type};
    trait Label {}
    impl Label for u32 {}
    struct Row { a: u32, b: u32, c: bool }
    #[derive(!Discard)] struct Token { id: u32 }
    impl Label for Token {}
    #[derive(!Discard)] struct Holder { value: Token }
    fn borrowed<S: ?Discard>(f: Field) -> Some<|T: ?Discard + Label| -> FieldOf<S,T>> {
      f.require()
    }
    fn checked<S>(f: Field) -> Some<|T: Label| -> FieldOf<S,T>> { f.require() }
    fn display(flag: bool) -> Var<u32> {
      if flag { Var::new(\"a\") } else { Var::new(\"b\") }
    }
    fn compare_type(t: Type) -> bool { t == t }
    fn match_type(t: Type) -> bool { match t { _ => true } }
    fn make_type() -> Type { Type {} }
    fn captured_type(field: Field, flag: bool, fallback: Type) -> Type {
      if flag { field.ty } else { fallback }
    }
    fn use_capture<S>(s: Struct<S>, flag: bool) -> Type {
      let mut result: Type = s.ty;
      for f in s.fields { result = captured_type(f, flag, s.ty); }
      result
    }
    fn project_type<U,S>(s: Struct<S>) -> Type {
      let mut last = s.ty;
      for f in s.fields { last = f.ty; }
      last
    }
    fn visit<S>(s: Struct<S>, seed: Some<|T: Label| -> FieldOf<S,T>>)
        -> Some<|T: Label| -> FieldOf<S,T>> {
      let mut last = seed;
      let members = s.fields;
      for member in members { last = checked<S>(member); }
      last
    }
    fn assemble(a: Stmts, b: Stmts, forward: bool) -> Stmts {
      let mut steps: Stmts = ``;
      if forward {
        let first: Stmts = `$steps $a`;
        steps = first;
        steps = `$steps $b`;
      } else {
        let first: Stmts = `$steps $b`;
        steps = first;
        steps = `$steps $a`;
      }
      `$steps`
    }
    fn choose<S>(flag: bool, f: Field, existing: Some<|T: Label| -> FieldOf<S,T>>)
        -> Some<|T: Label| -> FieldOf<S,T>> {
      let take = flag;
      if take { f.require() } else { existing }
    }
    fn pair<T: Label>(a: &T, b: &T) {}
    struct Duo { a: u32, b: u32 }
    fn piece<S>(a: Var<S>, x: Some<|T: Label| -> FieldOf<S,T>>) -> Stmts {
      `pair(&$a.$x, &$a.$x);`
    }
    fn shifted<S,U>(a: Var<U>, x: Some<|T: Label| -> FieldOf<U,T>>) -> Stmts {
      piece<U>(a,x)
    }
    fn read_one<T>(a: Var<T>) -> Stmts { `let _tmp = &$a;` }
    fn forward<A,B>(b: Var<B>) -> Stmts { read_one<B>(b) }
    fn mix<S,U>() -> Stmts {
      let a: Var<S> = Var::new(\"a\");
      let b: Var<U> = Var::new(\"b\");
      let x: Stmts = forward<U,S>(a);
      let y: Stmts = forward<S,U>(b);
      `$x $y`
    }
    fn checked_second<U,S>(f: Field) -> Some<|T: Label| -> FieldOf<S,T>> { f.require() }
    fn explained<S>(s: Struct<S>) -> Stmts {
      for f in s.fields {
        let x: Some<|T: Label| -> FieldOf<S,T>> = f.require_with(\"label needed\");
      }
      ``
    }
    fn both<S,U>(s: Struct<S>) -> Stmts {
      for f in s.fields {
        let x = checked<S>(f);
        let y = checked<U>(f);
      }
      ``
    }
    fn wrong<S,U>(s: Struct<S>) -> Stmts {
      for f in s.fields {
        let x = checked_second<S,U>(f);
      }
      ``
    }
    fn delegated<S,U>(s: Struct<S>) -> Stmts {
      let a: Var<S> = Var::new(\"a\");
      let v: Var<u32> = Var::new(\"v\");
      let mut steps: Stmts = `let $v = 0u32;`;
      for f in s.fields {
        let x: Some<|T: Label| -> FieldOf<S,T>> = checked_second<U,S>(f);
        let next: Stmts = shifted<U,S>(a,x);
        steps = `$steps $next`;
      }
      steps
    }
    fn capture<S>(a: Var<S>, b: Var<S>, c: Var<u32>,
        x: Some<|T: Label| -> FieldOf<S,T>>, y: Some<|U: Label| -> FieldOf<S,U>>) -> Stmts {
      " ++ body ++ " }"
  -- The marker module provides the built-in Discard name.
  let marker ← parseSource "marker/api.prvb" ""
  let anyModule ← parseSource "any/api.prvb" ""
  let (resolved, unsupported) := Resolve.resolveAll
    #[⟨"std", true, #[lib,marker,anyModule]⟩, ⟨"app", false, #[f]⟩] #[]
  let #[app] := resolved | throw <| IO.userError "expected one application"
  unless app.errors.isEmpty && unsupported.isEmpty do
    throw <| IO.userError s!"resolution: {app.errors}, {unsupported}"
  let file := typed f app
  let (library, missing) := Resolve.resolveAll #[⟨"std", true, #[lib]⟩] #[]
  let #[r] := library | throw <| IO.userError "expected one library"
  unless r.errors.isEmpty && missing.isEmpty do throw <| IO.userError "library resolution"
  let files := #[{ typed lib r with standard := true }, file]
  let world := build files
  let tb := Founded.tables world
  let (w, _) := Founded.prepare world tb
  let some sig := w.fns.find? (·.name == "capture") | throw <| IO.userError "missing capture"
  let some result := checkFn w tb sig | throw <| IO.userError "no body"
  let st ← match result with
    | .ok st => pure st
    | .error why => throw <| IO.userError s!"{body} unsupported: {why}"
  unless st.errors.toList.map Prod.fst == expected && st.fieldTypes.size == openings do
    throw <| IO.userError s!"{body}: {st.errors}, opened {st.fieldTypes.size}"

  if expected.isEmpty then
    let layouts ← IO.ofExcept (MacroQuotes.checked w tb sig)
    unless layouts.size == openings do throw <| IO.userError "missing field template"
    for l in layouts do
      let #[.generic _, .field _, .splice _, .splice _] := l.inputs
        | throw <| IO.userError "wrong witness order"
      if openings == 1 then checkFields w tb sig l.selectors[0]!.1
      unless l.selectors.map Prod.snd == #[1,1] do throw <| IO.userError "split witness"

#eval do
  project "`pair(&$a.$x, &$b.$x);`" [] 1
  project "`pair(&$a.$x, &$a.$y);`" ["P0200"] 2
  project "`let _ = $c.$x;`" ["P0271"] 0
  project "let p: Stmts = `pair(&$a.$x, &$a.$x);`; `pair(&$b.$x, &$a.$x);`" [] 2

/-- The evidence helper in the library producer renames its existential
binder. Both the captured subject and the required trait still matter. -/
private def retain (subject bound : String) (expected : List String) (extra := "") : IO Unit := do
  let lib ← parseSource "macros/api.prvb"
    "#[attr(Lang { item: \"macros.some\" })] pub struct Some<P> {}
     #[attr(Lang { item: \"macros.expr\" })] pub struct Expr<T> {}
     #[attr(Lang { item: \"macros.any\" })] struct OpaqueIndex {}
     #[attr(Lang { item: \"macros.name\" })] pub struct Name {}
     #[attr(Lang { item: \"macros.field\" })] pub struct Field {}
     #[attr(Lang { item: \"macros.field_of\" })] pub struct FieldOf<S,T> {}"
  let f ← parseSource "case.prvb" <| "use std::macros::{Field, FieldOf, Expr}; trait Label {} trait Other {}
    fn retain<S>(x: Some<|T: Label| -> FieldOf<S, T>>) -> Some<|U: " ++ bound ++
    "| -> FieldOf<" ++ subject ++ ", U>> { x }
    fn checked<S>(f: Field) -> Some<|T: Label| -> FieldOf<S,T>> { f.require() } " ++ extra
  let marker ← parseSource "marker/api.prvb" ""
  let anyModule ← parseSource "any/api.prvb" ""
  let (resolved, unsupported) := Resolve.resolveAll
    #[⟨"std", true, #[lib,marker,anyModule]⟩, ⟨"app", false, #[f]⟩] #[]
  let #[app] := resolved | throw <| IO.userError "expected one application"
  unless app.errors.isEmpty && unsupported.isEmpty do
    throw <| IO.userError s!"resolution: {app.errors}, {unsupported}"
  let file := typed f app
  let files := #[{ pkg := "std", path := lib.path, standard := true, src := lib, names := {} }, file]
  let w := build files
  let some entry := f.child 0 "FnItem" | throw <| IO.userError "missing helper"
  let some i := w.fnOf[keyOf file entry]? | throw <| IO.userError "missing signature"
  let sig := w.fns[i]!
  let .adt k [.any [.hidden [_] _] (.adt field [.param 0, .bound 0 0])] := sig.params[0]!.ty
    | throw <| IO.userError s!"lost hidden field type: {sig.text}"
  let some evidence := fieldEvidence w sig.params[0]!.ty
    | throw <| IO.userError "expected field evidence"
  let some label := f.child 0 "TraitItem" | throw <| IO.userError "missing trait"
  unless evidence.subject == .param 0 && evidence.discard && evidence.traits == [keyOf file label] &&
      w.lang["macros.some"]? == some k && w.lang["macros.field_of"]? == some field &&
      computesCode w sig && (sig.ret == sig.params[0]!.ty) == (bound == "Label" && subject == "S") do
    throw <| IO.userError s!"incorrect evidence signature: {sig.text}"
  let (results, missing) := checkAll files false
  let codes := results.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless missing.isEmpty && results.all (·.skipped.isEmpty) && codes == expected do
    throw <| IO.userError s!"{sig.text}: expected {expected}, got {codes}, unsupported {missing}"

#eval do
  retain "S" "Label" []
    "fn forward<S>(f: Field) -> Some<|V: Label| -> FieldOf<S,V>> { retain(checked<S>(f)) }"
  retain "S" "Label" []
    "fn show(x: Expr) -> Some<|T: Label| -> Expr<T>> { x.require_with(\"label\") }"
  retain "S" "Label" ["P0271"]
    "fn bad(f: Field) -> Some<|T: Label| -> Expr<T>> { f.require() }"
  retain "S" "Label" ["P0271"]
    "fn bad<S>(x: Expr) -> Some<|T: Label| -> FieldOf<S,T>> { x.require() }"
  retain "S" "Label" []
    "fn duplicate<S>(f: Field) -> Some<|T: Copy| -> FieldOf<S,T>> { f.require() }"
  retain "S" "Label" []
    "fn duplicate(x: Expr) -> Some<|T: Copy| -> Expr<T>> { x.require() }"
  retain "S" "Label" ["P0271"] "fn bad(f: Field) -> Field { f.require() }"
  retain "S" "Label" ["P0271"]
    "fn bad<S>(f: Field) -> Some<|T: Label| -> FieldOf<T,S>> { f.require() }"
  retain "S" "Label" ["P0201"]
    "fn bad<S>(f: Field) -> Some<|T: Label| -> FieldOf<S,T>> { f.require(true) }"
  -- A parameter that acquires the witness type through inference
  -- does not declare a target for a requirement.
  retain "S" "Label" ["P0271"]
    "fn keep<X>(x: X) -> X { x }
     fn bad<S>(f: Field) -> Some<|T: Label| -> FieldOf<S,T>> { keep(f.require()) }"
  retain "S" "Label" []
    "fn good<S>(f: Field) -> Some<|T: Label| -> FieldOf<S,T>> { retain<S>(f.require()) }"
  retain "S" "Other" ["P0200"]
  retain "u32" "Label" ["P0200"]

#eval do
  patternUse "`true`" "first!() => 1u32, false => 0u32," []
  patternUse "let p: Pat<bool> = `false`; p" "first!() => 1u32, true => 0u32," []
  patternUse "`false`" "first!() => 1u32," ["P0214"]
  patternUse "`_`" "first!() => 1u32," []
  patternUse "`true`" "first!() => 1u32, true => 3u32, false => 0u32," ["P0241"]
  typeUse "`u32`" []
  typeUse "let t: Type = `u32`; t" []
  typeUse "`i32`" ["P0200", "P0200"]
  for bits in [32, 64] do
    known bits
    relay bits
    scalar bits "u32" "BASE * 2u32" []
    scalar bits "u32" "x" ["P0271"]
    scalar bits "usize" "1usize" []
    scalar bits "i8" "-3i8" []
    scalar bits "char" "'a'" []
    arrayMethods bits "n" []
    arrayMethods bits "n" [] none "fn count(ts: ConstArray<Trait>) -> usize { ts.len() } "
    arrayMethods bits "n" ["P0271"] none "fn wrong() { let _x = Trait {}; } "
    let helper := "fn with(n: Name) -> Name { concat(\"with_\", n) } "
    arrayMethods bits "n" [] none (helper ++
      "macro fn test_name() -> Expr<bool> { let n: Name = with(\"x\"); " ++
      "if n == \"with_x\" && n != \"with_y\" { `true` } else { `false` } } " ++
      "fn t() -> bool { test_name!() } ")
    arrayMethods bits "n" ["P0271"] none (helper ++ "fn wrong() { let _x = with(\"x\"); } ")
    arrayMethods bits "n" ["P0271"] none "fn wrong() { let _x = Name {}; } "
    arrayMethods bits "n" ["P0200"] none "fn wrong() -> Name { 1u32 } "
    arrayMethods bits "n" [] none (
      "fn written(e: Expr<bool>) -> bool { let n = Name::of(e.source); " ++
      "e.source == \"true\" && n == \"true\" } " ++
      "macro fn spelling(e: Expr<bool>) -> Expr<bool> { if written(e) { `true` } else { `false` } } " ++
      "fn t() -> bool { spelling!( // outside\n true ) } ")
    arrayMethods bits "n" ["P0200"] none (
      "macro fn bad(n: u32) -> Expr<bool> { `$(n ^ 1u32)` } ")
    arrayMethods bits "n" ["P0200"] none (
      "macro fn bad(e: Expr<u32>, b: bool) -> Expr<bool> { `$if b { true } else { $e }` } ")
    arrayMethods bits "n" [] none (
      "fn one(x: Expr<u32>) -> Stmts { `let piece = $x; let _ = piece;` } " ++
      "fn pair(a: Stmts, b: Stmts) -> Stmts { `$a $b` } " ++
      "macro fn m(x: Expr<u32>) -> Expr<bool> { let s: Stmts = ``; " ++
      "let t = pair(s, one(x)); `{ $t true }` } ")
    arrayMethods bits "n" ["P0200"] none (
      "fn bad(x: Expr<u32>) -> Stmts { `let v: bool = $x;` } ")
    arrayMethods bits "n" ["P0271"] none (
      "macro fn bad() -> Expr<bool> { let s: Stmts = ``; `{ let _ = $s; true }` } ")
    arrayMethods bits "n" [] none (
      "fn read_slot(v: Var<u32>) -> Expr<u32> { `$v` } " ++
      "macro fn local(x: Expr<u32>) -> Expr<u32> { let v: Var<u32> = Var::new(\"slot\"); " ++
      "let r = read_slot(v); `{ let $v = $x; $r }` } ")
    arrayMethods bits "n" ["P0200"] none (
      "fn wrong(v: Var<u32>) -> Expr<bool> { `{ let $v = false; true }` } ")
    arrayMethods bits "n" ["P0200"] none "fn wrong(v: Var<u32>) -> Expr<bool> { `$v` } "
    arrayMethods bits "n" ["P0271"] none (
      "fn bad(v: Expr<u32>) -> Expr<bool> { `{ let $v = 1u32; true }` } ")
    arrayMethods bits "n" ["P0271"] none (
      "macro fn bad(v: Expr<u32>) -> Expr<bool> { `{ let $v = 1u32; true }` } ")
    arrayMethods bits "n" ["P0271"] none (
      "fn bad(v: Var<u32>) -> Expr<bool> { `{ let x = 1u32; let $v = &x; true }` } ")
    arrayMethods bits "n" [] none (
      "fn update(v: Var<u32>) -> Stmts { `$v = 1u32; $v |= 2u32;` } ")
    arrayMethods bits "n" ["P0200"] none (
      "fn wrong(v: Var<u32>) -> Stmts { `$v = false;` } ")
    arrayMethods bits "n" ["P0220"] none (
      "fn wrong(v: Expr<u32>) -> Stmts { `$v = 2u32;` } ")
    arrayMethods bits "n" ["P0271"] none "fn forge() -> Var<u32> { Var {} } "
    arrayMethods bits "n" ["P0271"] none "fn bad() { let _ = Var::new(\"slot\"); } "
    arrayMethods bits "n" ["P0271"] none "fn bad() { let _ = Stmts {}; } "
    arrayMethods bits "n" ["P0271"] none "fn bad() { let _ = Stmts::new(); } "
    arrayMethods bits "n" [] none (
      "fn join(mut a: Stmts, b: Stmts) -> Stmts { a += b; a + b } ")
    arrayMethods bits "n" [] none (
      "macro fn f(x: Expr<u32>) -> Expr<u32> { let mut s: Stmts = Stmts::new(); " ++
      "s = ``; s += `let item = $x;`; `{ $s 43u32 }` } ")
    arrayMethods bits "n" ["P0200"] none (
      "macro fn f(x: Expr<u32>) -> Expr<u32> { let mut s: Stmts = ``; " ++
      "s += `let item: bool = $x;`; `{ $s 43u32 }` } ")
    arrayMethods bits "n" ["P0200"] none (
      "fn bad(a: Stmts, b: Expr<bool>) -> Stmts { a + b } ")
    arrayMethods bits "n" ["P0206"] none (
      "fn bad(a: Expr<bool>, b: Expr<bool>) -> Expr<bool> { a + b } ")
    arrayMethods bits "n" [] none (
      "fn join(a: Stmts, b: Stmts) -> Stmts { `$a $b` } " ++
      "macro fn m(..xs: ConstArray<Expr<u32>>) -> Expr<u32> { " ++
      "let mut all: Stmts = Stmts::new(); for x in xs { " ++
      "let one: Stmts = `let piece = $x; let _ = piece;`; all = join(all, one); } " ++
      "`{ $all 40u32 }` } ")
    arrayMethods bits "n" [] none (
      "macro fn collect(..xs: ConstArray<Expr<u32>>) -> Expr<u32> { " ++
      "`{ let mut a = 0u32; $for x in xs { let v = $x; a = a | v; } a }` } " ++
      "fn go() -> u32 { collect!(43u32, 1u32) | collect!() } ")
    arrayMethods bits "n" ["P0200"] none (
      "macro fn bad(..xs: ConstArray<Expr<u32>>) -> Expr<u32> { " ++
      "`{ $for x in xs { let v: bool = $x; } 0u32 }` } fn go() -> u32 { bad!() } ")
    arrayMethods bits "n" ["P0271"] none (
      "macro fn bad(..xs: ConstArray<Expr<u32>>) -> Expr<u32> { " ++
      "`{ $for x in xs { let y = x; } 0u32 }` } ")
    arrayMethods bits "n" [] none (
      "macro fn merge_bits(..xs: ConstArray<Expr<u32>>) -> Expr<u32> { " ++
      "let mut out: Expr<u32> = `0u32`; for x in xs { out = `$out | $x`; } out } " ++
      "fn go() -> u32 { merge_bits!(8u32, 35u32) | merge_bits!() } ")
    arrayMethods bits "n" [] none (
      "macro fn choose(..xs: ConstArray<Expr<bool>>) -> Expr<bool> { " ++
      "for x in xs.rev() { return x; } `false` } ")
    arrayMethods bits "n" [] none (
      "macro fn bits(..xs: ConstArray<u32>) -> Expr<u32> { " ++
      "let mut n = 0u32; for x in xs { n = n | x; } `$n` } ")
    arrayMethods bits "n" ["P0200"] none (
      "macro fn bad(..xs: ConstArray<Expr<u32>>) -> Expr<bool> { " ++
      "for x in xs { return x; } `false` } ")
    let observed := "fn observed(e: Expr) -> bool { e.source == \"true\" } "
    arrayMethods bits "n" [] none (observed ++
      "macro fn written(e: Expr<bool>) -> Expr<bool> { if observed(e) { `true` } else { `false` } } " ++
      "macro fn several(e: Expr<Any>, ..xs: ConstArray<Expr>) -> Expr<usize> { " ++
      "if observed(e) { let n = xs.len(); `$n` } else { `0usize` } } " ++
      "fn t() -> usize { several!(written!(true), 5u32, true, (false, 3u32)) } ")
    arrayMethods bits "n" ["P0200"] none (
      "fn typed(e: Expr<u32>) -> Expr<u32> { e } macro fn bad(e: Expr) -> Expr<u32> { typed(e) } ")
    arrayMethods bits "n" ["P0272"] none "macro fn label(x: Name) -> Name { x } "
    arrayMethods bits "n" [] none "fn label(x: Name) -> Name { x } "
    arrayMethods bits "n" ["P0271"] none "macro fn bad(e: Expr<bool>) -> Expr { e } "
    arrayMethods bits "n" ["P0271"] none "macro fn bad(e: Expr) -> Expr<bool> { `$e` } "
    arrayMethods bits "n" ["P0271"] none (
      "fn fixed<T>(e: Expr<T>) -> Expr<bool> { `true` } " ++
      "macro fn bad(e: Expr) -> Expr<bool> { fixed(e) } ")
    arrayMethods bits "n" [] none (
      "fn fixed<T>(e: Expr<T>) -> Expr<bool> { `true` } " ++
      "macro fn ok(e: Expr<u32>) -> Expr<bool> { fixed(e) } ")
    let paired := "macro fn selected(pair: (bool, (u32, u32))) -> Expr<u32> { " ++
      "let (flag, (x, y)) = pair; if flag { `$x` } else { `$y` } } "
    arrayMethods bits "n" [] none (paired ++
      "fn chosen() -> u32 { selected!((false, (2u32, 43u32))) } ")
    arrayMethods bits "n" ["P0271"] none (paired ++
      "fn chosen(b: bool) -> u32 { selected!((b, (2u32, 43u32))) } ")
    arrayMethods bits "n" [] none (
      "macro fn opaque(x: Expr<(u32, bool)>) -> Expr<(u32, bool)> { `$x` } " ++
      "fn opaque_use(n: u32) -> (u32, bool) { opaque!((n, false)) } " ++
      "fn first_part(n: u32) -> u32 { let (x, _) = opaque!((n, false)); x } ")
    let declarations := "#[derive(Copy, Literal)] struct Pair { a: u32, b: bool } " ++
      "#[derive(Copy, Literal)] enum Flag { Off, On(Pair) } "
    arrayMethods bits "n" [] none (declarations ++
      "macro fn packed(n: u32) -> Expr<Flag> { let p = Pair { a: n, b: true }; " ++
      "let flag = Flag::On(p); `$flag` } fn packed_use() -> Flag { packed!(43u32) } ")
    arrayMethods bits "n" [] none (
      "macro fn both(n: u32) -> Expr<(bool, u32)> { let p = (false, n); `$p` } " ++
      "fn both_use() -> (bool, u32) { both!(43u32) } ")
    arrayMethods bits "n" ["P0271"] none (
      "#[derive(Copy)] struct Data { a: u32 } " ++
      "macro fn bad(n: u32) -> Expr<Data> { let d = Data { a: n }; `$d` } ")
    let fallible := "fn check(e: Expr<u32>, allow: bool) -> Result<Expr<u32>, Error> { " ++
      "let error = Error::at(e, \"expected an allowed argument\"); " ++
      "if allow { Result::Ok(e) } else { Result::Err(error) } } " ++
      "macro fn accept(e: Expr<u32>, allow: bool) -> Result<Expr<u32>, Error> { " ++
      "let value = check(e, allow)?; Result::Ok(value) } "
    arrayMethods bits "n" [] none (fallible ++ "fn t() -> u32 { accept!(3u32, true) } ")
    arrayMethods bits "n" ["P0200"] none (fallible ++ "fn t() -> u32 { accept!(true, true) } ")
    arrayMethods bits "n" ["P0271"] none "fn wrong() { let _x = Error {}; } "
    arrayMethods bits "true" ["P0200"]
    arrayMethods bits "n" [] (some "on = false")
    arrayMethods bits "n" [] (some "3u32, 4u32, alt = 42u32, on = true")
    arrayMethods bits "n" ["P0271"] (some "on = input")
    arrayMethods bits "n" ["P0271"] (some "alt = 42u32")
    arrayMethods bits "n" ["P0271"] (some "on = true, ghost = 0u32")
    arrayMethods bits "n" ["P0271"] (some "on = true, on = false")
    arrayMethods bits "n" ["P0271"] (some "on = true, 4u32")
    arrayMethods bits "n" ["P0200"] (some "on = 4u32")
    variadic bits "99u32" []
    variadic bits "false" ["P0200"]
    variadic bits "1u32, 2u32" [] true
    variadic bits "1u32, false" ["P0200"] true
    variadic bits "1u32, { let x = 4u32; x }" ["P0271"] true
    genericChoice bits "99u32" []
    genericChoice bits "99u32" [] "choose"
    genericChoice bits "99u32" [] "choose<T>"
    genericChoice bits "false" ["P0200"] "choose<T>"
    genericChoice bits "false" ["P0200"]
    choose "true" [] bits
    choose "false" [] bits
    choose "x" ["P0271"] bits
    choose "(!false && true)" [] bits
    choose "SWITCH || false" [] bits (extra := "const ON: bool = true; const SWITCH: bool = ON; ")
    let flags := "const ON: bool = true; const SWITCH: bool = ON; "
    choose "true" [] bits "if SWITCH { a } else { b }" flags
    choose "false" [] bits "`$(high && SWITCH)`" flags
    choose "false" [] bits "`$a`" (flags ++
      "macro fn tiny() -> Expr<bool> { `$SWITCH` } fn read() -> bool { tiny!() } ")
    choose "false && x" ["P0271"] bits
    choose "true || gate()" ["P0271"] bits (extra := "fn gate() -> bool { false } ")
    -- A call inside the builder is an ordinary computation. Exactly the
    -- same call at the use site still needs to be a scalar constant.
    let shared := "fn negate(b: bool) -> bool { !b } " ++
      "fn again(b: bool) -> bool { negate(b) } fn direct() -> bool { again(false) } "
    choose "true" [] bits "if again(high) { b } else { a }" shared
    choose "true" [] bits "`$(again(high)) && $a`" shared
    let grouped := "fn pair() -> (Expr<bool>, bool) { let t: Expr<bool> = `true`; (t, false) } " ++
      "fn select_pair(p: (Expr<bool>, bool)) -> Expr<bool> { let (t, _) = p; t } "
    choose "true" [] bits "select_pair(pair())" grouped
    choose "false" [] bits "let (e, flag) = (a, high); if flag { e } else { b }"
    choose "false" ["P0200", "P0200"] bits "select_pair((a, 1u32))" grouped
    choose "again(false)" ["P0271"] bits (extra := shared)
    choose "true" [] bits "`$if high { $a } else { $b }`"
    choose "true" [] bits
      "`{ let mut v = $b; $if high { let t = $a; v = t; } else $if false { } v }`"
    choose "false" [] bits "`{ $if high { let a = $a; } $b }`"
    choose "false" ["P0200"] bits "`{ $if high { let t: u32 = $a; } $b }`"
    choose "false" ["P0200"] bits "`{ $if high { $a } $b }`"
    choose "true" [] bits "`{ let v = $a; $if high { v } else { v && $b } }`"
    choose "false" [] bits
      "`{ let v = $a; $if high { true && $match high { true => v, false => $b } } else { v } }`"
    choose "true" ["P0271"] bits "`{ let v = $a; $if v { true } else { false } }`"
    choose "true" ["P0271"] bits "`{ let v = $a; $if high { $v } else { false } }`"
    choose "true" ["P0271"] bits "`{ let v = $a; $match high { k => k } }`"
    choose "true" [] bits "`true && $if high { $a } else { $b }`"
    choose "false" [] bits "`true && $match high { false => $a, true => $b }`"
    choose "true" ["P0200"] bits "`true && $if high { $a } else { 1u32 }`"
    choose "true" [] bits "`$match high { true => $a, false => $b }`"
    choose "false" [] bits
      "`{ let mut v = $b; $match high { true => { v = $a; } } v }`"
    choose "false" [] bits "`{ $match high {} $b }`"
    choose "true" [] bits "`{ $match high { _ => {} } $b }`"
    choose "false" ["P0200"] bits "`{ $match high { true => { let t: u32 = $a; } } $b }`"
    choose "false" ["P0214"] bits "`$match high { true => $a }`"
    choose "false" ["P0214"] bits "`true && $match high { true => $a }`"
    choose "true" ["P0214"] bits "`{ let v = $match high { true => $a }; v }`"
    choose "false" ["P0200"] bits "`$match high { true => 1u32, _ => $b }`"
    choose "true" [] bits "`$high && $a`"
    choose "true" [] bits "`$(!high) && $a`"
    choose "true" [] bits "if !high { a } else { b }"
    choose "false" [] bits "`$high`"
    choose "false" [] bits "`$if high { $a } else { $if false { $a } else { $b } }`"
    choose "false" [] bits "`$if high { $a } else $if !high { $b } else { false }`"
    choose "true" ["P0200"] bits "`$if high { $a } else $if false { 1u32 } else { $b }`"
    choose "true" ["P0200"] bits "`$if high { $a } else { 1u32 }`"
  -- Reading the same helper inside the splice is legal. In generated
  -- code it would require a compile-time value at runtime.
  let helper := "fn test(x: Expr<bool>) -> bool { true } "
  computed "`$(test(e))`" [] false helper
  computed "`test($e)`" ["P0271"] false helper
  computed "let t: Expr<bool> = `test($e)`; t" ["P0271"] false helper
  computed "e" ["P0272"] false "macro fn bad() -> bool { `true` } "
  computed "observe(e); `$(enabled(e, false)) && $e`" [] false
    ("fn observe(e: Expr<bool>) {} " ++
     "fn enabled(e: Expr<bool>, flag: bool) -> bool { let q: Expr<bool> = `$e`; !flag } ")
  computed "let mut all: Expr<bool> = e; let mut flag = true; while flag { all = `$all && $e`; flag = false; } all" [] false
  computed "let mut all = e; all = `$all && $e`; all" ["P0271"] false
  computed "if true { return `$e`; } e" [] false
  computed "twice(`$e`)" ["P0271"] false
  computed "let q: Expr<bool> = `$e`; twice(q)" [] false
  computed "let q = `$e`; twice(q)" ["P0271"] false
  computed "`$t && $t`" []
  computed "t" []
  computed "`$(true) && $e`" [] false
  computed "`$(twice(e)) && $(twice(e))`" [] false
  computed "`t && $t`" ["P0271"]
  computed "`1u32`" ["P0200"]
  crossPackage true
  crossPackage false
  check "{ impl Mark for u32 {} $x }" "1u32" ["P0271"] (preludeText := "trait Mark {}\n")
  check "$x" "" ["P0274"] (asValue := true)
  check "$x" "1u32" []
  check "$(x)" "true" ["P0200"]
  check "$x" "" ["P0201"]
  check "$x" "1u32, 2u32" ["P0201"]
  check "true" "1u32" ["P0200"]
  check "x" "1u32" ["P0271"]
  check "return $x" "1u32" ["P0273"]
  check "x" "1u32" ["P0271"] true 32
  check "return $x" "1u32" ["P0273"] true 32
  check "break" "1u32" ["P0273"]
  check "continue" "1u32" ["P0273"]
  check "$x" "1u32" ["P0274"] false
  check "{ let x = $x; x }" "1u32" []


#eval do
  for (second, expected) in [("Other", []), ("Tag", ["P0101"]), ("Alias", ["P0101"])] do
    let f ← parseSource "attrs.prvb" <|
      "struct Tag { n: u32 } type Alias = Tag; struct Other { n: u32 } " ++
      "struct Row { #[attr(Tag { n: 1u32 })] #[attr(" ++ second ++
      " { n: 2u32 })] x: u32, #[attr(Tag { n: 3u32 })] y: u32 }"
    let (files, missing) := Resolve.resolveAll #[⟨"app", false, #[f]⟩] #[]
    let #[result] := files | throw <| IO.userError "missing attribute test"
    unless missing.isEmpty && result.errors.toList.map Prod.fst == expected do
      throw <| IO.userError s!"field attributes: {result.errors}, {missing}"

end Reference.MacroTypeTests
