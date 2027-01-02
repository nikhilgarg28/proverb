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
  let fields ← tree "struct Row { #[attr(Tag { n: size(1, 2) })] x: u32 }"
  count fields "StructExpr" 1
  reject "struct Row { #[attr(Tag, Tag)] x: u32 }"
  let opts ← tree "#[derive(Model(derive(Eq)), table(slots = width(1, 2), enabled = true))] struct T {}"
  count opts "DeriveArg" 3
  let positional ← tree "#[derive(table(true, Limits { size: 4 }))] struct T {}"
  count positional "DeriveArg" 2
  count positional "StructExpr" 1
  reject "#[derive(table(slots = ))] struct T {}"
  reject "fn f() { macro fn m() -> Expr<u32> { `1u32` } }"
  reject "macro fn maker() -> Fn { `macro fn nested() -> u32 { 1u32 }` }"
  let registered ← tree "derive Label using make;
    macro fn make<S>(s: Struct<S>) -> Impl<S: Label> {
        `impl Label for S { fn id(&self) -> u32 { 4u32 } }` }
    fn derive() -> u32 { 3u32 }
    fn f() -> u32 { derive() }"
  count registered "DeriveItem" 1
  count registered "DeriveWord" 1
  count registered "WherePred" 1
  count registered "ImplItem" 1
  reject "derive Label using ;"
  reject "derive Label make;"
  reject "derive Label using make"
  let helper ← tree "fn build<S>(s: Struct<S>) -> Impl<S: Label> { `impl Label for S {}` }"
  count helper "WherePred" 1
  count helper "ImplItem" 1
  reject "fn make<S>() -> Impl<S: Label> {}"
  reject "fn f() { let a: X<S: Label> = v; }"
  let params ← tree "macro fn compare<S>(s: Struct<S>) -> Impl<S> {
    let me: Var<S> = Var::receiver();
    let other: Var<S> = Var::new(\"other\");
    `impl S {
        fn same(&$me, $other: &Self) -> bool { $me == $other }
        fn take(mut $me) -> Self { $me }
        fn swap(&mut $me, mut $(other): Self) {}
    }`
}"
  count params "SelfParam" 3
  count params "Param" 3
  count params "Splice" 8
  reject "macro fn m(s: Struct<S>) -> Impl<S> { `impl S { fn f(&$) {} }` }"
  let byMode ← tree "macro fn by_mode(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) {
      $for p in f.params {
        $match p.mode {
          Mode::Value => { note(\"value\"); },
          Mode::Ref => { note(\"ref\"); },
          Mode::RefMut => { note(\"mut\"); }
        }
      }
      $f($(f.arguments))
    }`
  }"
  count byMode "FnItem" 1
  count byMode "ForExpr" 1
  count byMode "MatchExpr" 1
  count byMode "Splice" 6
  reject "macro fn m(f: Fn) -> Fn { `fn copy $(f.signature) -> u32 { 0u32 }` }"
  reject "macro fn m(f: Fn) -> Fn { `fn copy $(f.signature);` }"

#eval do
  let fragments ← tree "macro fn builder<S>(s: Struct<S>) -> Items {
    let mut fields: Fields = ``;
    let mut setters: Items = ``;
    for f in s.fields {
        let slot: Field = `$(f.name): Option<$(f.ty)>,`;
        fields += slot;
        setters += `fn $(concat(\"with_\", f.name))(self, v: $(f.ty)) -> Self { let mut next = self; next.$slot = Some(v); next }`;
    }
    let b: Struct = `struct $(concat(s.name, \"Builder\")) { $fields }`;
    `$b impl $(b.ty) { $setters }`
}
fn many(name: Name, rest: Fields) -> Fields { `$name: bool, $rest x: u32,` }
fn more(name: Name, tail: Variants) -> Variants { `$name(u32), $tail None,` }
fn copy<S>(s: Struct<S>) -> Struct { `struct CopyOf { $for f in s.fields { $(f.name): $(f.ty), } }` }
fn tags<S>(s: Enum<S>) -> Enum { `enum Tags { $for v in s.variants { $(v.name)(u32), } }` }"
  count fragments "Field" 4
  count fragments "Variant" 3
  count fragments "ForExpr" 3
  reject "fn missing() -> Fields { `x: u32 y: bool` }"
  reject "fn broken() -> Variants { `Red Blue` }"
  reject "fn missing(n: Name) -> Fields { `$n: u32 y: bool` }"
  reject "fn wrong() -> Items { `struct A { $for f in fields x: u32 }` }"
  let generated ← tree "one!(1u32);
    macro fn one(x: u32) -> Fn { `fn answer() -> u32 { $x }` }
    macro fn view<S>(s: Struct<S>) -> Struct { `struct $(concat(s.name, \"View\")) {}` }
    fn group(name: Name) -> Items {
      let tag: Enum = `enum $name { On, Off }`;
      let none: Items = ``;
      `$tag $none pub struct Holder { value: u32 }`
    }
    fn use_expr() -> u32 { one!(2u32) }"
  count generated "MacroInvocation" 1
  count generated "BangExpr" 2
  count generated "StructItem" 2
  count generated "EnumItem" 1
  count generated "FnItem" 3
  count generated "Splice" 5
  reject "one!()"
  reject "macro fn m() -> Struct { `struct A {} struct B {}` }"
  reject "macro fn m() -> Items { `fn` }"
  let lists ← tree "fn part(x: Expr<u32>) -> Stmts { `let v = $x; emit(v);` }
    macro fn m(x: Expr<u32>) -> Expr<u32> {
      let empty: Stmts = ``;
      let all: Stmts = `$empty $(part(x))`;
      `{ $all 43u32 }`
    }"
  count lists "TemplateExpr" 4
  count lists "Splice" 4
  reject "fn part() -> Stmts { `1u32` }"
  reject "macro fn m() -> Expr<u32> { `1u32`; `2u32` }"
  reject "macro fn m() -> Items { for x in xs { `fn sample() {}`; } `` }"
  let kept ← tree "macro fn m() -> Items { for x in xs { let a: Items = `fn sample() {}`; } `` }"
  count kept "TemplateExpr" 2
  let assigned ← tree "macro fn collect(x: Expr<u32>) -> Expr<u32> {
            let mut steps: Stmts = Stmts::new();
            steps = ``;
            {
                let mut steps: Expr<u32> = `$x`;
                steps = `2u32`;
            }
            fn nested() -> Expr<u32> { steps = `3u32`; `1u32` }
            steps += `let value = $x;`;
            `{ $steps 43u32 }`
        }"
  count assigned "TemplateExpr" 7
  count assigned "AssignExpr" 4
  let decl ← tree "macro fn answer<S>(s: Struct<S>) -> Impl<S> {
    `impl S { pub fn answer(&self) -> u32 { value() } }` }
    #[derive(answer)] struct Boxed {}"
  count decl "ImplItem" 1
  count decl "TemplateExpr" 1
  count decl "FnItem" 1
  let getters ← tree "macro fn getters<S>(s: Struct<S>) -> Impl<S> {
    `impl S { $for f in s.fields { fn $(concat(\"get_\", f.name))(&self) -> &$(f.ty) { &self.$f } } }` }"
  count getters "Splice" 4
  count getters "ForExpr" 1
  count getters "ItemList" 2
  count getters "FnItem" 1
  let conditional ← tree "macro fn optional<S>(s: Struct<S>) -> Impl<S> {
    `impl S { $if enabled { fn read() {} } else $if fallback { fn other() {} } }` }"
  count conditional "IfExpr" 2
  count conditional "ItemList" 3
  count conditional "FnItem" 2
  reject "macro fn missing<S>(s: Struct<S>) -> Impl<S> { `impl S { $if on fn x() {} }` }"
  reject "macro fn wrong<S>(s: Struct<S>) -> Impl<S> { `impl S { $if on { 3u32 } }` }"

  reject "macro fn bad<S>(s: Struct<S>) -> Impl<S> { `impl S { $for f in s.fields fn f() {} }` }"
  reject "macro fn bad<S>(s: Struct<S>) -> Impl<S> { `struct Wrong {}` }"
  reject "macro fn bad<S>(s: Struct<S>) -> Impl<S> { `impl S {} impl S {}` }"
  let shapes ← tree "macro fn int_type() -> Type { let t: Type = `u32`; t }
    fn pair(t: Type) -> Type { `($t, [$(t); 2])` }
    macro fn yes() -> Pat<bool> { `true` }
    fn tagged(p: Pat<bool>) -> Pat { `Some($p)` }
    fn use_it(x: int_type!(), y: bool) -> u32 { match y { yes!() => x, _ => 0u32 } }"
  count shapes "TemplateExpr" 4
  count shapes "MacroType" 3
  count shapes "MacroPat" 2
  count shapes "BangExpr" 2
  count shapes "Splice" 3
  reject "fn bad() -> Type { `x + y` }"
  reject "fn bad() -> Pat { `1u32 + 2u32` }"
  reject "fn bad() -> Pat { `` }"
  let variables ← tree "fn m(v: Var<u32>) -> Expr<u32> {
    `{ let mut $v = 1u32; let $(v) = $v; $v }` }"
  count variables "Splice" 4
  reject "fn m(v: Var<u32>) -> Expr<u32> { `{ let $ = 1u32; $v }` }"
  reject "fn m() -> Expr<u32> { let mut s: Stmts = ``; s += `1u32`; `2u32` }"
  let nodes ← tree "macro fn twice(x: Expr<u32>) -> Expr<u32> { `$x + $x` }
    fn macro(n: u32) -> u32 { assert!(true); twice!(n) }"
  count nodes "MacroItem" 1
  count nodes "TemplateExpr" 1
  count nodes "Splice" 2
  count nodes "BangExpr" 1
  count nodes "AssertExpr" 1
  let rest ← tree "macro fn list<T>(..xs: ConstArray<Expr<T>>, opts: Flags) -> Expr<bool> { `true` }"
  count rest "MacroItem" 1
  count rest "Param" 2
  let opts ← tree "fn f() { run!({ flag = true; }, flag = false, width = 1u32 | 2u32); }"
  count opts "MacroOption" 2
  count opts "AssignExpr" 1
  reject "fn f() { run!(flag = ); }"
  let localCode ← tree "fn pair() -> (Expr<bool>, bool) { let t: Expr<bool> = `true`; let u = `false`; (t, false) }"
  count localCode "TemplateExpr" 2
  count localCode "Lit" 2
  reject "fn list(..xs: ConstArray<bool>) {}"
  reject "macro fn list(..: ConstArray<bool>) {}"
  reject "macro fn list(..self) {}"
  let pick := "macro fn pick(x: Expr<u32>, on: bool) -> Expr<u32> { `"
  let each := "macro fn each(..xs: ConstArray<Expr<u32>>) -> Expr<u32> { `"
  let partialMatch ← tree (pick ++ "{ $match on { true => { let v = $x; use_it(v); } } 0u32 }` }")
  count partialMatch "MatchExpr" 1
  count partialMatch "MatchArm" 1
  count partialMatch "Splice" 2
  let _ ← tree (pick ++ "{ $match on {} 0u32 }` }")
  reject (pick ++ "{ $match on { _ => $x } | $x 0u32 }` }")
  let opt ← tree (pick ++ "{ $if on { let v = $x; use_it(v); } else $if false { } 0u32 }` }")
  count opt "IfExpr" 2
  count opt "TemplateExpr" 3
  count opt "Splice" 2
  let _ ← tree (pick ++ "{ $if on { 1u32 } else { 2u32 } | $x }` }")
  reject (pick ++ "{ let n = $if on { $x }; 0u32 }` }")
  reject (pick ++ "{ $if on { $x } else { $x } | $x 0u32 }` }")
  let repeated ← tree (each ++ "{ $for x in xs.rev() { observe($x); } 43u32 }` }")
  count repeated "ForExpr" 1
  count repeated "Splice" 2
  count repeated "TemplateExpr" 2
  reject (each ++ "$for x in xs { $x }` }")
  reject (each ++ "{ let a = $for x in xs { $x }; a }` }")
  reject (each ++ "{ $for x in xs 43u32 }` }")
  let filled ← tree (pick ++ "$if on { $x } else { $if false { 1u32 } else { 2u32 } }` }")
  count filled "IfExpr" 2
  count filled "TemplateExpr" 3
  count filled "Splice" 1
  let chain ← tree (pick ++ "$if on { $x } else $if false { 1u32 } else { 2u32 }` }")
  count chain "IfExpr" 2
  count chain "TemplateExpr" 3
  reject (pick ++ "$if on { $x } else $if true { 0u32 }` }")
  reject (pick ++ "$if on { $x } else if true { 0u32 } else { 1u32 }` }")
  let inside ← tree (pick ++ "1u32 | $if on { $x } else { $match on { true => $x, false => 0u32 } }` }")
  count inside "TemplateExpr" 4
  count inside "Splice" 3
  count inside "MatchExpr" 1
  reject (pick ++ "1u32 | $if on { $x }` }")
  let matched ← tree (pick ++ "$match on { true => $x, _ => $if false { 1u32 } else { 2u32 } }` }")
  count matched "MatchExpr" 1
  count matched "MatchArm" 2
  count matched "IfExpr" 1
  count matched "TemplateExpr" 3
  count matched "Splice" 1
  reject (pick ++ "$if on { $x }` }")
  reject (pick ++ "$if on { $x } else { }` }")
  let nested ← tree "fn helper(x: Expr<u32>) -> Expr<u32> {
    `{ let t = $(helper(`$x`)); // ` $x )
        let s = \"$x ` )\"; t }` }"
  count nested "TemplateExpr" 2
  count nested "Splice" 2
  count nested "LetStmt" 2
  let elems ← tree "fn values(xs: Elems) -> Elems {
    let mut out: Elems = ``; out += `1u32, ($x, $y),`; `$for x in xs { $x, } $y,`
}
macro fn arr(..xs: ConstArray<Expr<u32>>) -> Expr<[u32; 2]> { `[$for x in xs { $x, }]` }
fn pair() -> Expr<(u32, u32)> { `(1u32, $for x in xs { $x, })` }"
  count elems "TupleExpr" 2
  count elems "ArrayExpr" 1
  count elems "ForExpr" 3
  reject "fn missing() -> Elems { `1u32 2u32` }"
  reject "fn broken() -> Expr<u32> { `[$for x in xs { $x, }; 2]` }"
  let inits ← tree "fn part(k: Field, v: Expr<u32>, rest: Inits) -> Inits {
    `$k: $v, $rest active: true,`
}
macro fn build<S>(s: Struct<S>) -> Impl<S> {
    let mut fields: Inits = ``;
    for f in s.fields { fields += `$f: self.$f,`; }
    `impl S { fn rebuilt(self) -> Self { S { $fields } } }`
}
fn more(xs: Inits) -> Inits { `$for f in fields { $f: value, } $xs` }"
  count inits "FieldInit" 7
  count inits "StructExpr" 1
  count inits "ForExpr" 2
  reject "fn broken() -> Inits { `$f: ,` }"
  reject "fn missing() -> Inits { `$f: a y: b` }"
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
  reject "macro fn m(..xs: ConstArray<Expr<u32>>) -> Expr<u32> { `$for x in xs { $x }` }"
  let (_, errors, _) := lex "`$(`".toUTF8
  unless errors == (#[⟨2, 0⟩, ⟨2, 3⟩] : Array LexError) do
    throw <| IO.userError s!"unclosed templates: {repr errors}"

#eval do
  let nodes ← tree "macro fn make<S>(s: Struct<S>) -> Impl<S: Same> {
      let mut gs: Generics = ``;
      for p in s.generics { gs += `$(p.name): Same,`; }
      `impl<$gs> Same for S {}`
  }"
  count nodes "Splice" 2
  count nodes "GenericParam" 2
  count nodes "Generics" 2
  let (_, errors, _) := lex "impl<$gs> Same for S {}".toUTF8
  unless errors == (#[⟨1, 5⟩] : Array LexError) do
    throw <| IO.userError s!"unquoted generic splice: {repr errors}"
  reject "macro fn bad() -> Generics { `$(n): ,` }"

end Reference.MacroParseTests
