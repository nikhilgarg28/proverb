# Building macros

- **Kind:** task
- **Status:** open
- **Rules:** macro.fn, macro.fn.code, macro.fn.no-macro, macro.value.code, macro.value.identity, macro.value.var, macro.template, macro.template.splice, macro.use.params, macro.use.call, macro.use.options, macro.use.expansion

## Goal

Build [RFC 0016](../design/rfcs/0016-macros.md) in the order of its implementation guide. The owner authorized building it before the RFC is accepted; it is accepted, or changed, once the build shows how it works.

## Required behavior

Chapter 19 of the specification (proposed) and the package cases in `litmus-packages/macros/`.

## Steps

1. Expression, pattern and type macros by expansion, before names are resolved: the grammar, templates, splices of parameters and `let`s, `Var`, hygiene for the variables a template declares and for the names it uses, the typing of an `Expr<T>` argument where `T` is known, diagnostics shown in the written text. Done: see the log.
2. The compile-time evaluator (step 0 of the guide), then ordinary code in macros: computed splices, `ConstArray`, variadic parameters, options, `Literal`, helper functions.
3. Declaration subjects and results: attribute macros, `derive X using m;`, `&mut Fn`, the two stages, readiness and collisions, `require` and `Error`. The retirement of `derive impl`, in the code and in the examples and documents.
4. Uses of a macro from another package; cached expansions.

## Out of scope

Changes to `spec/` and `design/`: what the build finds that the rules do not answer goes to a `decision` issue.

## Verification

`cargo test -p proverb-macros`, whose cases in `compiler/crates/macros/tests/ui` record the expansion and what every later stage reports; `cargo xtask check`, which runs the examples on the pages of P0400 to P0409; `proverb expand <path>` prints a package as expanded.

## Log

### 2026-12-03, step 1

`compiler/crates/macros` expands the uses of macros in a package before its names are resolved, in rounds, until no use is left (at most 32). The syntax crate reads `macro fn`, templates (one token each), and `name!( .. )` in expressions, types, patterns and items, keeping the arguments as tokens; what an argument is depends on the macro. Resolution runs expansion first and keeps, for each file it changed, the text as written and a map from the expanded text to it ([`Shown`](../compiler/crates/syntax/src/shown.rs)). Every rendering of a diagnostic goes through that map: a span in generated code is shown at the use, with a note naming the macro; a span in an argument is shown where the argument is written.

What this step runs: parameters `Expr<T>`, `Pat<T>`, `Type<T>`, `Prop` and literals of `str`, `bool` and the integer types; results `Expr<T>`, `Pat<T>`, `Type`; bodies of `let`s of `Var::new`, `Var::exposed`, `Var::receiver` and typed templates, ending in a template or the name of one. Anything else is P0400 where the macro is declared, once.

Implementation choices for the owner to review:

- **Expansion before resolution, as text.** A use is replaced by its code, the file is parsed again, and the stages after see ordinary Proverb. `macro.use.expansion` allows a compiler to check less at a use; this one checks everything by expanding.
- **Hygiene by names no program can write.** A variable a template declares is renamed `x` + U+A78F + a number per use; a file that uses macros may not contain U+A78F (P0407). Messages print the name without the suffix. A name a template binds anywhere is treated as the template's variable everywhere in it; a template that both binds `x` and means an outer `x` is not told apart yet.
- **Definition-site names through imports.** A name a template uses that its module declares, or its file imports, is written as a generated import, `use app::base as base` + U+A78F + `d` + a hash, appended to the file where the macro is used. A declaration visible only in the macro's file cannot be named this way from another file; that needs a resolver that knows where a template came from.
- **An `Expr<T>` argument with `T` known is checked at its own place.** Each placement is `{ let e: T = (arg); e }`, so an argument of the wrong type is reported at the argument, and it is evaluated once per placement, as `macro.use.expansion` says. An argument that is a place (a name, then fields) is placed as `(arg)`, so a template may borrow it. When `T` is a type parameter of the macro, the argument is placed as `(arg)` and checked by the code around it.
- **A failed use stands as a name that resolves to nothing**, so what is reported inside it is dropped and the stages after report nothing that follows from it.
- **P0400 is temporary.** It is retired when the evaluator runs every macro of chapter 21.

What is left of the rules this step touches: scope checks of `Var`s where the macro is declared (`macro.template.scope`, `escapes-scope`, `var-never-declared`); a `Var`'s type at its declaration (`var-wrong-type`); the message for a template that declares a macro when its backticks nest.

Tests: 32 recorded cases in `compiler/crates/macros/tests/ui`, every new code among them. The package cases that now parse lost their `unparsed` marks; their verdicts are not run by a checker yet, and the ones within this step that use `i64` or `Option` stop at elaboration's P0300, which is not about macros.

### 2026-12-03, the owner's review of step 1

The owner rejected two choices of step 1. Checking every use by its expansion is replaced, now, by the cheap path: a template is checked once where the macro is declared, and a use checks its arguments and what a summary of the template says about them, falling back to expansion only where the summary cannot speak. This reorders the RFC's guide, which put that last (steps 5 and 6); the owner's decision. Expansion stays as the oracle, in the Lean model, where being slow is no risk. Generated imports for definition-site names are replaced by hygiene by identity (M22): a template's names are resolved where the macro is declared and carried as references, so visibility is judged there.

The Lean model comes first: `lean/Proverb/Macro.lean` and `MacroLitmus.lean`. Templates and arguments are core statements; the oracle is the core checker on the expansion; the cheap check is the definition check, a check of the arguments alone in the order the template places them, and a summary (placements, whether each is under a branch or loop, whether the template can leave the caller). On 20,000 random macros and uses it accepted nothing the expansion rejects. Its first version did: it let a template that can leave the caller (`return`) through the cheap path when no argument touched the caller's places, but leaving ends the caller with its own linear values unspent, whatever the arguments are. Every template that can leave now goes to expansion, as the RFC's table already said ("exits" are checked at every use).

Every use the cheap check rejects and expansion accepts passes an argument of the wrong type for a parameter the template never places. The rules disagree there: `macro.use.call` checks a use as a call (reject), `macro.use.expansion` says a use is accepted exactly when its expansion is (accept). See [macro-unplaced-argument](macro-unplaced-argument.md).

### 2026-12-03, the cheap path in Rust

Each macro the step runs has a definition check: a function in the macro's module whose body is the template, with one parameter per placement in order. Names in it resolve where the macro is declared, so a template reaches the declarations of its module, private ones included, from any file of the package, without imports; the function is reachable from the package's uses whatever its visibility, and what it names is judged at the definition.

A use the template's summary speaks for is checked by the front end as a call of that function, with the use's arguments in placement order: each argument is checked at its own place against its parameter's type, and the template is not checked again. Elaboration lowers each argument on its own and places its code where the template places it, in the core of the definition check renamed for the use (`compiler/crates/elab/src/inline.rs`, the counterpart of `expandT` in `lean/Proverb/Macro.lean`). The core checker checks the result.

The summary, from the definition check's parse: each placement is evaluated once whenever the template is, or is not (under a branch, a loop, a closure, the right of `&&` or `||`); and whether the template can leave its caller. A use goes to expansion when the template can leave, when an argument that names anything is placed other than once and unconditionally, and, in this step, when the macro is generic, places a literal parameter, a pattern, a type or a proposition, uses `Var::exposed`, or places a value of `()` (which has no place in the core to put the argument's code at). 12 of the 33 recorded cases take the cheap path.

### 2026-12-03, profiling

`perf/macros/` has a generated benchmark and its first numbers. Type checking a package of 10,000 functions with 50,000 macro uses costs no more than the same code written out, since the template is checked once and the uses as calls. Expansion costs about 133 ms (2.7 µs a use), most of it the second parse of each expanded file; the next saving is to splice uses into the tree, as the RFC's guide has it, rather than text. Profiling it found the lexer spending a fifth of its time comparing every punctuation mark in turn and looking up keywords for every name: finding marks by their first bytes, skipping the keyword lookup for words that cannot be one, and reading ASCII names a byte at a time cut the instructions of resolving the benchmark by 27% (callgrind: 573M to 419M), for every program, macros or not. `cargo xtask bench`'s parse benchmark fails before and after this change, because some litmus programs are rejected examples (`interface` for P0017).

### 2026-12-03, splicing instead of parsing again

A round no longer parses the expanded file again. The old tree is spliced: each node a use replaced is replaced by the tree of its code, and everything after it moves (`Tree::splice`, one walk with a stack of open nodes). A use checked as a call needs no parsing at all: the parser now reads an argument that is an expression as one, kept inside its `MacroArg`, and the call is built around those nodes (`Tree::call_part`). Code that goes to expansion is parsed in one batch per round. With `PROVERB_VERIFY_SPLICES` set, as this crate's tests set it, every spliced tree is compared with a parse of its text; no build pays for it otherwise. The comparison found the bugs this work had.

The benchmark's expansion is back to 132 ms (2.6 µs a use) from 233 ms for the first splice: building calls without parsing removed most of it, and two of its five uses per function still go to expansion. Instructions to resolve the 2,000-function benchmark: 573M at the start of the day, 431M now.

Literal parameters of `bool` and integer types now take the cheap path, as parameters of the definition check (14 of 33 recorded cases take it). A template that uses its own macro is reported at the macro (P0408), found when the definition checks are placed. `cargo xtask check` now takes the examples of P0400 to P0499 through elaboration, as it does those of P0300 to P0399.

### 2026-12-04, after merging main

A placement of an argument of type `()` is now a read of its parameter in the definition check's core (elaboration keeps it, in definition checks only), so `inline` has a place to put the argument's code: such uses take the cheap path. Strings from main work through expansion; a `str` parameter placed by value stays on expansion, as `str` is unsized and no core parameter or local holds one. 17 of 34 recorded cases take the cheap path.

### 2026-12-04, the Lean reference and generic macros

`cargo xtask lean-compare` gives the reference what the compiler's resolution reads: each file after its macro uses are expanded, and the case's macro names. The Lean resolver (`lean/Reference/Resolve.lean`) has the macro rules: a definition check is visible in its package, a name made for a failed use is not reported again, a macro named as a value is P0403. The macro crate's cases are in the corpus. Resolution: 657 programs compared, 0 disagree; types: 658, 0 disagree. Expansion reports its own codes for a duplicate macro (P0410) and a name `macros` does not declare (P0411).

The Lean model's cheap check now uses the compiler's rule (an argument that names anything is placed once, unconditionally); 5,000 random macros and uses, nothing accepted that expansion rejects.

Generic macros take the cheap path: elaboration lowers a generic macro's definition check at each use's type arguments (`Types::instance`: a type parameter is seen as its argument), and places the use's code in that instance. This is the part of [elab-instance-lowering](elab-instance-lowering.md) macros need, for type arguments that are global types with no parameter in them; a use at types made while checking its function is reported (P0300). The front end checks the use as a generic call, so a template that discards a `T` is reported at a use whose `T` is not `Discard` (P0225), before any core is made. 18 of 36 recorded cases take the cheap path.

### 2026-12-04, the compile-time evaluator (step 0)

`compiler/crates/eval` runs checked core: a port of the Lean model's interpreter (`lean/Proverb/Dyn.lean`) with the same values and outcomes, under the budget [macro-evaluator](macro-evaluator.md) fixes (10 million steps, one per statement or right-hand side evaluated; 256 MiB of live values, counted in cells; 512 frames). Running out of any of them is the model's "out of fuel". A run that does not return names the functions on the stack, for reporting a macro's chain of calls. Integers are `i128`, with a second variant for the `u128` values above `i128::MAX`; every operation is the model's `integerEval` and range check. Generic entries are resolved by the core's `runtime::template`, as erasure does.

A place reached through a reference is a path (a root and steps of fields, elements and ranges), so a field of a reference to a field works; the model's places have one step and the model is stuck on it. The statements the model does not have follow erasure: `ite`; `assert` aborts when false; `prove` does nothing; `lend` binds the address of its local, `store` and `deref` write and read through it.

Agreement: all 594 runnable litmus programs (a rejected program that resolves a generic entry is skipped, as resolution needs a checked program; the one rejected program with a literal outside every integer type is refused by the evaluator and kept by the model), and 20,000 random programs, give the model's outcome. Every program `proverb-testkit` compiles to C now also runs in the evaluator, which must give the native result: 854 runs, from Lean fixtures and from source through elaboration, agree. The cost is about 30 ns a step in a release build.

### 2026-12-04, ordinary code in macros: the first slice

The owner decided two things for ordinary code: a round finds the code it can run in the package's *ready* items (those that use no macro and are none, and, to a fixed point, those that name no item that is not ready), checked through every stage; and the values of `macros` exist in the core as plain types with the evaluator supplying their operations, so the core checker and the Lean model are unchanged.

`compiler/crates/macros/src/code.rs` builds the *code package*: the package as written, with every item that is not ready blanked (offsets kept, so what is said about it maps back to the written file), and each macro whose body is ordinary code turned into a plain function of the same name (`macro` blanked). A template in its body becomes `ꞏt<n>(id, (splice), ..)`, a call of a function declared in a file of `macros` declarations the code package adds to the macro's module; `Var::new("x")` becomes `ꞏvar(id)`. The declarations are `Copy` structs holding a handle, and generic functions whose types the checker infers, so the template's category and each splice's type reach the evaluator as the call's type arguments. `compiler/crates/comptime` checks the code package (resolution, types, elaboration, the core checker) once per package, and runs a macro's function for a use with the evaluator; its host keeps the code values in a table. A use gets a template of its own: the evaluated code flattened to text, with `$p` for the use's arguments, constants as the literals that build them (`15u32`), and a `let` of `Var::new` for each variable; it is read and expanded as the template of a macro written as one, so hygiene, spans and the rest of expansion are shared. Such uses go through expansion, not the cheap path.

Errors in a macro's code are reported where they are written, with the codes of the stage that finds them. A use whose evaluation panics or exceeds the budget is P0412, naming the limit and the chain of calls. The driver, `cargo xtask check` and the macro tests run macros with `proverb_comptime::resolve`; `proverb_resolve::resolve` still reports such a macro as not yet runnable (P0400).

The RFC's package cases now run in `cargo test -p proverb-macros` (`tests/litmus.txt` records each one's state): 20 pass, 76 are reported as not yet built, 12 fail, 20 await syntax. `unbounded` passes. `assume-index` and `forget-index` moved from "not yet" to "fails": their macros now run, but their helpers use templates outside a macro and `Expr` with no index, which need helper functions in the code package and the `Any` default (a prerequisite of the RFC). `expr-structure` is rejected for its reason, worded with the index (`Expr<i64> has no field operands`).

Profiling the first slice (`perf/macros/README.md`, `gen.py N code`): building the code package was quadratic in the items of a file, and a thread per evaluation spent about 40 µs a use handing over. Expansion with a runner now runs on one thread with a 256 MiB stack (`proverb_comptime::resolve`, `resolve_parsed`), and the evaluator keeps what runs of one program share (`eval::Prepared`). At 2,000 uses, checking the code package costs 58M instructions once and evaluation 25k a use.

### 2026-12-04, variadic macros, fragments and loops in macro code

A macro with ordinary code may take a variadic parameter (`..xs: ConstArray<Expr<T>>`, the last positional one, or P0402 says so), be generic, build fragments with `+=`, and loop with `for`. In the code package a variadic parameter is a `ConstArray`, whose elements the evaluator's host keeps; `for x in xs` is a loop over its indices and `for i in a..b` one over the integers, since elaboration does not lower `for` yet; `f += `..`` on a fragment is `f = ꞏappend(f, ..)`. A generic macro runs once at types that are none of the program's (`ꞏAny`): no type decides what a macro generates (`macro.value.type`). A splice's value reaches its template function by `&`, so a value placed twice is not moved twice: the core does not count `Expr<T>` as `Copy` while `T` is a parameter, though its one field is a handle. A template whose fragment type is written (`let a: Arms = ..`, or `+=` to such a local) is parsed as that fragment where it is written, so `wrong-sequence` is reported at the macro; other templates of ordinary code are read when a use has evaluated them. `require` is reported as not yet built.

The package-case runner compared a case's reason with the whole rendered output, so a reason that appears in a source line shown under an error counted as reported; it now compares with what diagnostics say (message, labels, notes). That corrected `requirement-message`, which was passing on its own source line. Cases: 22 pass, 74 not yet, 12 fail, 20 await syntax. The `vec` cases run their macro code but stop in elaboration, which does not translate `Vec` yet (P0300, in the macro's own `Expr<Vec<T>>`).

### 2026-12-04, which code a macro may run

The owner's direction: build what is specific to macros and leave what the rest of the language does not have yet; cases blocked on it will pass as it lands.

Macro code is now checked against `macro.fn.code` on the checked core, where the macro is declared (P0413, `compiler/crates/comptime/src/eligible.rs`): the functions its code reaches, however deep, are not `trusted` or foreign, take or give no permission, and read no mutable static. The lending scopes and accessors are allowed, since they are how ordinary code holds `&`. A call through a function pointer is decided when it runs: the evaluator, prepared for macros, refuses a trusted function instead of running the model's primitive (P0412). Source cannot reach either yet (statics and `trusted` declarations are not elaborated), so the check is tested on hand-built core and its page is planned.

### 2026-12-04, macros used on items

A macro whose first parameter is a declaration type (`Struct<S>`, `Enum<S>`, ..) is used as an attribute (`#[getters] struct P { .. }`). Expansion reads the item as written into a declaration value (`compiler/crates/macros/src/decl.rs`: its name, fields or variants with their types as written, and each `#[attr(v)]`), runs the macro, and puts the item, less the attribute, followed by the declarations the macro gives. One attribute is applied a round, in the order written, once the uses inside the item are expanded. Using a macro on an item of another kind is P0404. In the code package the declaration values are plain structs (`Struct<S> { name, ty, fields, attrs }`, `Field<S> { name, ty, attrs }`, and so for enums and variants) whose fields macro code reads; `attrs.has<A>()`, `attrs.get<A>()`, `ConstArray::len` and `is_empty` are supplied by the evaluator's host. In a template the subject's type parameter (`S` of `Struct<S>`) is the item's type. A name placed in a template is an identifier where a name is expected and a string literal where an expression is (`macro.template.splice`), decided by parsing the template with the name marked.

`str` in macro code (`macro.fn.code`: values of `str` are evaluator values): the type checker now defines `+` on two `str`s; elaboration of macro code (`proverb_elab::elaborate_macro_code`) takes `str` to a struct of the code package that holds a handle, a literal to a call that makes one from the literal's static, and `+`, `==` and `!=` to calls the evaluator's host supplies; there a `str` is copied, as a `Literal`. Code that runs keeps rejecting `+` on `str` in elaboration.

The code package now keeps, of the ready items, only those macros' code reaches (by the paths it names, its splices included, less what it binds; implementations of kept items), so an error elsewhere stops no macro. When the code a macro needs has an error outside macros, a use names it (P0412). Package cases: 24 pass, 36 not yet, 48 fail, 20 await syntax; most failures now run the macro and stop on what the language does not have yet (`mut self`, closures, `Option` methods, accessors, tuples) or on parts of the RFC not built here (`add_impl`, `Fn` subjects, `bind`, `Literal`, options, collisions).

### 2026-12-04, generated declarations and derives

A template whose type is `Struct` or `Enum` gives a declaration value read from its text (`macro.value.generated`): its name, its type (`b.ty`) and its parts, holding the code by a handle; `b.add_impl(i)` attaches an implementation, and returning `b` gives both. `Expr`, `Struct` and the other indexed values written with no index are `<Any>` in the code package (the RFC's prerequisite 3 allows the `macros` module this until the language has defaults). The builder runs (`tests/ui/generated-declaration.accept`).

`derive X using m;` parses (a new `DeriveItem`, in `GRAMMAR.md`) and makes `m` the derive macro of `X` (`macro.derive`); `#[derive(.., X, ..)]` then uses `m` on the item and removes `X` from the list. Reported as P0414 (new page): a derive macro declared outside the trait's package, a second one for a trait, one whose result is not `TraitImpl<S, X>`, a derive of a trait of the package that has none, and a derive on an item of a kind the macro does not take. In the code package `TraitImpl<S, X>` is `TraitImpl<S>`, since a trait is no type argument in the language. The cases whose only unparsed syntax was the derive item lost their paper marks. Package cases: 29 pass, 44 not yet, 48 fail, 7 await syntax.

### 2026-12-04, `derive impl` retired in the compiler

The parser reports `derive impl` at the word `derive` (P0017, whose page now says why), naming the trait in the form that replaces it; the case `derive-impl-retired` is a syntax rejection with the parser's message. `derive-for-classes` and `rust-spellings-choices` have log entries. Nothing in `std/` or the examples used the form. Left for a pull request of its own, since implementation pull requests do not change `spec/` or `design/`: chapter 7's two revised rules and the note at its head, and `design/derivation.md`'s sections on `derive impl`.

### 2026-12-04, collisions and readiness (step 3)

A name a use generates, for an item or for a function of a type's inherent implementation, must not be written in the module or generated by another use of the file (`macro.collision`, P0415); the use is rejected and adds nothing. Generated names are read from the generated text, a use's import alias (`Pꞏd123`) standing for the declaration's own name. Not yet: a collision between uses in two files of one module.

Readiness (`macro.ready`): when the code package reports a name that is not declared inside a macro, the macro waits, and so does an item outside macros that names one, with the macros that call it. The code package is checked again without them; the macros that can run are run on their uses, and what they generate is put after the file it belongs to, in its scope, for the next try. This repeats until nothing waits or nothing new is generated; a macro still waiting is P0416, naming what it needs, and its uses add nothing. A package whose macros need nothing generated is checked once, as before. `needs-generated-name`'s scenario runs (in `tests/ui/needs-generated-name.reject`, with `needs-own-output`'s). Package cases: 35 pass, 42 not yet, 44 fail, 7 await syntax.

`#[attr(v)]` (`macro.attr`): expansion reads every file with attributes, and reports (P0417) an attribute whose type is not declared, a second value of one type on a part, and a macro written on a field or variant. The code package blanks attributes and derive items, which mean nothing to the code that runs macros. Package cases: 38 pass.

### 2026-12-04, requirements (`macro.require`)

`t.require(X)` and `t.require(X, m)` in macro code record that the type `t` must implement `X`. After the use is expanded, each requirement becomes a pair of generated functions placed after the use: one with the bound `T: X`, and one that calls it with a value of the type. The type is copied from where the field writes it, so the type checker reports a missing implementation at that field (P0225). The message is said as a note: "`m` requires `T: X`: message". For a part of a declaration the macro generated, the type has no place in a file, so the use is shown instead. A requirement that holds generates checks that pass.

P0225 for a generated check has no function name and no signature to show. `Var::receiver()` and `Var::exposed(n)` are variables named `self` and `n`.

Along the way:
- The subject's type parameter in a template (`S` of `Struct<S>`) is now the type of the subject value given to the macro, not the item of the use. A macro called from another macro with a generated declaration (`same(b)` in `mirror`) now implements the trait for `b`.
- Declaration values are copied, as `macro.value.array` asks of the values of macro code.
- In macro code, `TraitImpl<S, X>` is `Impl<S>`, so `add_impl` takes either.
- The code package keeps an implementation only for a type it keeps, so a user's `impl Same for u32` no longer stops `same`.
- The runner finds the macro's function by its path in the package. Before this, a package whose files are in a module (any `tests/ui` case run through the driver) failed every code macro.
- A macro whose code uses a part of the `macros` library this compiler does not declare yet (`Generics`, `Literal`, `Error`, `Fn`, ..) is P0400 naming it, not P0416.

Package cases: 41 pass, 41 not yet, 39 fail, 7 await syntax. Not done:
- `requirement-message` needs `Expr.ty`, the type of an argument expression, which expansion does not know: an open question for the owner.
- `requirement-met`, `macro-on-generated` and `shared-var` pass a `&P` parameter as `a.same(b)`, which the language's argument modes reject (P0202): the cases, not macros.
- A field whose type lacks the trait also gets the error from the generated method body (P0203) beside the requirement's.

### 2026-12-04, function subjects, `Literal` and options

The owner, on `Expr.ty`: a `typeof`-like construct, at least for expressions. Its questions are in `macro-expression-types`.

Functions (`macro.value.sig`, `macro.use.subject-mut`):
- A macro may now be used on a function. Its declaration value is an `Fn` with its name, its parameters (each `Param` with a name, the type alone and attributes), its attributes, its signature (`sig`) and its body (`body`).
- A macro that takes the function by `&mut` runs on a copy, through a function the code package adds for it, and gives back the copy. Its body replaces the function's, and the old body, placed in the new one, is the use's argument.
- A macro that takes the function by value adds what it gives beside it. If it places the body anywhere, it is rejected: "the body of `f` is placed outside `f`".
- `f.sig.named(n)` is the signature under another name. `s.args()` passes its parameters on, each with its mode (`&mut p, by`). A signature placed anywhere but after `fn` is rejected.

Not done for functions:
- `f.body.source`, and the rule that what is generated cannot depend on a body (`names-from-body`).
- `Mode` (`param-mode`): the spec names no such type.
- `Result` results.

Literals and options (`macro.literal`, `macro.use.params`, `macro.use.options`):
- Expansion reads the package's `#[derive(Literal)]` types. A type whose field is not a member is rejected where the field is written (P0418, new page). Then `Literal` is taken out of the list, as the compiler derives it.
- A macro parameter of another named type is a literal of that type. It must be a member (P0418: "`Opts` is not `Literal`", or "a macro parameter cannot have type `Vec<u32>`").
- A use writes such a value as a literal: integers, `bool`, `str` with no escapes, `()`, arrays for `ConstArray`, `Some`/`None`, and struct literals and variants of `Literal` types. Macro code gets the value as a struct or enum of the code package.
- A macro's last parameter of a `Literal` struct is its options. A use gives each option by name, after a variadic parameter too. A field not given takes its default when the struct derives `Default`; otherwise it is rejected ("the option `schema` of `table` must be given"). Also rejected: an unknown key, a key given twice, and options given by position.
- A value of a `Literal` struct or enum placed in a template is the literal that builds it (`Limits { lo: 1u32, .. }`, `Side::Right`, `Some(..)`), its names meaning what they mean where the macro is declared.
- Attribute uses now take arguments: they are read where they are written, as the arguments of a call. A code argument in an attribute is not built yet.
- `str` parameters now run in macros with ordinary code. A macro with a declaration result and a body of templates alone runs as ordinary code (`plain-fn-in-template`).

The language does not have:
- `Default` (`derive(Default)` is "nothing named `Default`"). That decides `options`, `literal-struct`, `same-package` and `options-after-variadic`, whose macros run.
- `ConstArray` and `Option` fields in ordinary code.

The core, to run these (it now agrees with `Check.lean`):
- **Copy and plain:** a generic type is Copy and plain as its declaration and its arguments make it (`isCopy` of `.apply`). It was never Copy.
- **Shapes:** the private preparation of generic checking now also gives the types in the program's own structs, enums and statics their shapes, as it already did for functions. Before, a field of type `H<u32>` and a local of that type were two types, so `let x = f.a` was rejected. `diff-core`: 20000 random questions, 0 disagreements; its Lean certificates need `lean`, which is not installed here.

Also:
- The runner names macros as they are written.
- Misuse of a value in macro code is the macro's error, not "went wrong in the compiler".
- `lean-compare types` disagrees on `derive.accept` (and the same program in P0414's page): the Lean reference does not find `P::count`, which a derive generates. That program's macros did not run in the driver before.

Package cases: 53 pass, 26 not yet, 42 fail, 7 await syntax.

### 2026-12-04, the type of an expression argument

As decided in `macro-expression-types`, an `Expr` argument now has a type, `a.ty`.
- **What it is.** Placed in a template, it is `ꞏtypeof(a)`: a type that only generated code can write. It is the type of `a` alone, with literals taking their default types, at the use. `a` is not evaluated for it.
- **Parsing and names.** It parses as a path type with a value argument. Resolution walks only the expression, in its scope.
- **Type checking.** The checker types the expression where a type written in a function body is read.
- **Outside a function.** Anywhere else, such as a declaration an item macro gives, it is P0239 (new page).
- **Requirements.** `a.ty.require(X, m)` is checked at the use. The use's code becomes `{ fn ꞏneeds<T: X>() {} ꞏneeds<ꞏtypeof(a)>(); .. }`, and the macro's message is shown there. `requirement-message` passes.
- **Where the type is unknown.** An expression the macro made has no type that can be named yet, and placing or requiring its type is the macro's error. `typed<T>()` is left out (`typed-check` stays not yet).

Fixes along the way:
- A template no longer reads every reserved character as a splice.
- The code package keeps no implementations on primitive types.
- The case runner matches reasons against the notes a rendering adds.
- The Lean references for resolution and types read `ꞏtypeof(e)`: in `Cst.lean`, and in `let` annotations in `Check.lean`; in Lean a nested `ꞏtypeof` is not read yet. Both comparisons agree on the new cases. `lean-compare types` still disagrees only on `derive.accept` (above).

Package cases: 54 pass, 26 not yet, 41 fail, 7 await syntax.

### 2026-12-04, rebased onto main

The branch's 51 commits were squashed into one and rebased onto main's generics and proofs work.
- **Elaboration.** Lowering a function now gives its uses of macros beside the rest (`LoweredFunction::uses`). The arguments of a use, taken out of the body, take their private source markers with them.
- **Placement.** A macro's definition check has its markers stripped before its uses are placed, and so does a generic macro's instance. Uses are placed after the functions' source fact scopes are made.
- **Placed code.** A block that ends a definition check's body is read as its statements.
- **Generic types.** The core's classes of generic types and the shapes of plain declarations needed no change against main's: main had not touched them.

Package cases: 54 pass, 26 not yet, 41 fail, 7 await syntax, as before the rebase. Main's work elaborates the program's own generic enums and `i64`. The cases' blockers are the standard library's `Option`, `Result` and `Vec`, which elaboration does not translate yet (P0300). Checks:
- Every workspace test passes but those that need libLLVM 19.
- Lean: `lake build` and the litmus suite pass. On macros, the cheap check is never accepted where expansion rejects.
- `lean-compare resolve`: 0 disagreements.
- `lean-compare types`: `derive.accept` (above), and `types/tests/ui/let-divergence`, which this branch does not touch.
- `diff-core`: 0 disagreements on 20000 random questions. Its signed-model export fails here.

### 2026-12-04, rules of macro code, and more of the `macros` library

**Checked where the macro is declared (P0419, new page):**
- Assigning a part of a declaration value; for a function taken by `&mut`, its body may be assigned.
- Comparing types: the types checker's P0206 on `Type` is said as `macro.stage` says it.
- Reading a function's body (`f.body.source`, `f.body.ty`).
- Reading code's structure: P0203 on `Expr`, `Pat`, `Type` or `Prop`.
- A name a template uses as a variable that it does not declare and that is not declared where the macro is. A template declares a name with `let`, a parameter or a pattern.

**Checked when the macro runs, from the value placed and the text around the splice (`place.rs`)** — each is the macro's error (P0412):
- a type where an expression is expected;
- a fragment in a sequence of another kind ("`Fields` cannot be placed where statements are expected");
- a string that is not an identifier, placed as a name;
- a `Var<T>` placed as a parameter of another type;
- an implementation given to `add_impl` for another declaration.

**Variables and their templates:**
- A variable placed where no template declaring it reaches is said as such, both where the macro is declared (a template check's P0100 on a `ꞏv` name) and when the macro runs (when code is flattened).
- A declaration of one statement reaches the statements after it in the same sequence.

**Parts of the library added:**
- `generics`, on structs, enums and functions: `ConstArray<Type>`.
- The `Generics` fragment.
- A generic item's `ty` with its parameters.
- Requirements, checked under the bounds of the generated implementation's head. Without one, under the item's parameters alone.
- `Variant::bind()`: `pat`, and `fields` as expressions.
- `Any` written in macro code.
- Code arguments of attribute uses.
- `Expr.source`. The source of code the macro made is not known.
- `ConstArray::new` and `concat`.

`Generics` and the type of `generics` are this build's reading of the RFC's fragment table; the spec's chapter does not name them yet.

The case runner now matches messages as they are shown: a resolution or type error in generated code, after it is mapped back.

Package cases: 69 pass, 23 not yet, 29 fail, 7 await syntax. The cases still failing for a macro reason:
- `assume-index`: a template in a plain function that a macro calls.
- `placed-twice`: wording of the core's ownership error.
- `size-*`: `Type::size`.

Those `ConstArray::map`/`filter` and `Attrs::get(..).map` need wait on closures and `Option`, which elaboration does not translate yet.

### 2026-12-04, macros calling macros; two cases changed

The owner: templates are written only in a `macro fn`, and a helper with templates is a `macro fn` too.
- **Calling a macro from macro code.** A macro that another macro's code calls as a function is now read as ordinary code too, even when its body is templates alone, so the code package declares it. `assume-index` now calls a `macro fn` helper, and gets "expected `Expr<i64>`, found `Expr`".
- **`Expr<Any>` in messages.** Macro code's messages write it `Expr`.
- **`placed-twice`.** By the owner's decision, it now expects the core's wording of its ownership error ("use of a place that is not whole: t").
- **New ui case:** `macro-helper`.

Package cases: 71 pass, 23 not yet, 27 fail, 7 await syntax.

### 2026-12-05, rebased on main's 233 commits

- **Resolution.** Main split resolution into `resolve_world`, which `resolve_parsed` and `resolve_organized` share. Expansion now runs ahead of both. Manifest packages expand their macros too (`resolve_organized_with`; the driver calls `proverb_comptime::resolve_organized`).
- **Driver.** `proverb expand` is a stage of main's `source_command`. The frontend cache keeps no frontend whose files a macro expanded, because that frontend's locations are in the expanded text.
- **Elaboration.** The lowered-body cache skips macro definitions and functions with macro uses. `run` carries the macro-code flag.
- **New core statements:** `CasePlace`, `ReturnPlace`, `EliminateFalse`, `HoldCallInstance` and `EnterInstance`.
  - Inlining renames them.
  - `Macro.lean` covers them.
  - The evaluator runs place cases and place returns. It reports scopes and accessors as "outside this model", and the Lean comparison and testkit skip those programs.
  - The Lean comparison also skips a rejected program the model finds stuck, because the evaluator relies on the checker.
  - An index read through a hold now reads the held place.
- **Core.** Main's `check.rs`, `decls.rs` and `generics/prepare.rs` replaced this build's generic `Copy` and field-shape fixes, and no case regressed.

Package cases: 72 pass, 21 not yet, 28 fail, 7 await syntax.
- Newly passing: `argument-returns` and `pattern-argument`.
- `derive-list` is now "not yet": `PartialEq`/`Eq` reach main's `std/cmp`, whose logical `gives` elaboration does not translate.
- `field-of-other-type` is now "fails": it no longer stops at a "not yet". The program is accepted, because a placed `Field` is placed by its name and not as that member of its own type (`macro.value.identity`).

### 2026-12-06, owner decisions: bang names, RFC number, member identity

- **Bang names.** The owner: `name!` is for the compiler's bang forms or for macros.
  - A use with a bang form's name (`proverb_syntax::BANG_FORMS`) is never read as a macro. The ones not built yet (`assert!`, `debug!` ..) stay unparsed, as on main.
  - A `macro fn` with such a name is P0420.
  - Any other `name!( .. )` is a macro use. With no such macro it is P0401, which now notes that the name is not a bang form either.
  - `code-organization/bang-namespace.reject` now parses and expects P0401's message. Chapter 20's `builtin.syntax` still says no macro facility exists; the spec PR is to make the exception.
- **RFC number.** The macros RFC is now 0016. Main has 0006 (code organization), and open PRs claim 0012–0015. References on this branch's lines and the `rfc` of each macro case follow; code organization's own references stay 0006. PR #61 still has the file as 0006.
- **Member identity (`macro.value.identity`).**
  - A struct's `Field` carries its struct (`ꞏowner`: package, file, name). Placed after `.`, it is a member by identity.
  - `flatten` marks it, the template reads it as `Seg::Member`, and expansion records where each lands in the expanded text (`FileOut::members`, forwarded through rounds). Resolution turns the file into its id (`File::members`).
  - The type checker checks a field access at such a place against the struct: P0240, "`x` is a field of `P`, not of `PView`".
  - Not yet: a field placed in a struct literal (`S { $f: e }`) or a pattern, and a `Variant` placed as a constructor.
- **Evaluator.** Main's newest cases bind a payload by reference in a place case. The evaluator runs a moved payload, and reports a payload by reference and a function that returns a place as outside its model.

Package cases: 73 pass, 21 not yet, 27 fail, 7 await syntax (`field-of-other-type` now passes).
