<!-- claude-projects-attribution: {"github_login":"nikhilgarg28"} -->
_Requested by **Nikhil** · [project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAH2Usbq25AU6WVbkGx5oJGNf)_

Closes a soundness hole on main: a declaration could name a variable that it never declares. It was first found in a function's signature. The name then means one thing in the function's body, which may bind it, and another where the function is called. In Rust-like pseudocode:

```rust
fn bad() -> (r: bool, pf: @(Z == true)) {   // nothing declares Z
    let Z = true;
    return (true, refl);                    // proves `true == true`
}
fn main() -> (r: bool, pf: @(false == true)) {
    let Z = false;
    let (_, q) = bad();                     // `q` now says `false == true`
    return (false, q);
}
```

The review of #1326 found it ([details](https://github.com/nikhilgarg28/proverb/pull/1326#issuecomment-8289740011)). Both the Lean model and the compiler's core checker accepted it. The type of the result has the same problem, as in `bad() -> Tag<N>`.

**The fix.** Each signature is checked once, where it is declared, whether or not anything calls it. Its types may name only:

- its type parameters and what belongs to them, such as a parameter's model type;
- the logical parameters, parameters and `needs` before that type;
- `final x` of each `&mut x`, in what the function gives and returns;
- the logical results, and the result itself in the later `gives` entries.

Members of traits and functions without a body get the same check.

**Structs, enums and implementations had the same hole.** The [review](https://github.com/nikhilgarg28/proverb/pull/1349#issuecomment-8293568564) of the first version proved `false === true` with a struct whose field names an undeclared `Z`, and with an enum the same way. An implementation's associated type could turn a `Tag<1>` into a `Tag<2>`. So the check now covers every declaration:

- a struct's fields, each of which may also name the fields before it;
- the payloads of enums and unions, and the types of statics;
- a trait's supertraits, bounds and the parameters of its associated types. A bound on an associated type may name that type's own parameters;
- an implementation's receiver, arguments, trait indices, associated types and evidence. An associated type may also name the parameters that it binds itself.

It also covers undeclared type names and the evidence inside types, and a logical binder of a trait value type may name only the ones before it.

**A body could take a name that belongs to a type parameter.** The [second review](https://github.com/nikhilgarg28/proverb/pull/1349#issuecomment-8295790154) proved `false === true` with `let T::Flag = true` in a generic function, where `T::Flag` is what `T`'s implementation of `Flag` gives to proofs. Now a body gives no value the name of a type in its scope, or a name that belongs to one, such as `T::Flag`. No declaration binds a name with `::` or one that starts with `%any`, and no body opens a type by one. The names that a call gives to its logical results were not checked for kept names at all; they are now.

The rule asks for a type *in scope* because the elaborator itself defines names such as `$some0::model` in a body, for a type that isn't in scope there. An earlier version of this PR (80e4264ddb) refused those, and with them four valid programs that use `Some<|T: Trait| -> T>`.

**An implementation could bind one name twice.** The [third review](https://github.com/nikhilgarg28/proverb/pull/1349#issuecomment-8297360332) proved `false === true` with `impl<k> Family for Own<k> { type A<k> = Pf<k>; }`, where the two `k` are mixed up. A trait or an implementation now binds each name once, an associated type's own parameters included. The patch is the reviewer's, and so is the fix for a bug at the same place: a valid source program was refused with P0907 when an associated type's own parameter was in the type of a field. `source-runs/associated-type-own-parameter.prvb` is that program.

The elaborator spelled one parameter of a hidden associated type with `::`. It uses `.` there now, which is the only change outside the core.

**A body could still give a type a false model.** The [fourth review](https://github.com/nikhilgarg28/proverb/pull/1349#issuecomment-8299774332) proved `false === true` after the rule above was limited to types in scope:

```rust
fn bad<; A: Type, x: A, y: A>() -> (bool; pf: @(model(x, Nat) === y)) {
    let A::model_of = |_: A| y;      // `A` is a logical parameter here, not a type parameter
    (false; refl(y))                 // `model(x, Nat)` was `x`, and is `y` now
}
```

Both checkers looked up `A::model_of` by its name alone. Now they read a model through it only where `A` is a type in scope, or an associated type of one, which is what chapter 13 says. In Rust, the lowered context that judgements share also keeps an entry only as what it was, a type parameter's or the judgement's own. The same review found three malformed programs for which Lean and Rust reported different errors. They agree now.

**From source:** I know of no program that reaches the hole. The declarations that the elaborator makes in the tests listed below pass the new check. I also wrote programs whose later results name earlier ones, where a name could be left over, and the compiler refuses all of them before the core checker. This is not a proof.

**Not closed here:** a trait's interface may still name an undeclared variable, and that proves `2 = 1` in a hand-written core program. The next PR, on top of this one, fixes it.

## Kind

Build: a soundness fix.

## What authorizes it

`core.syntax.functions` in chapter 13, which says what the types in `gives` may mention. The chapter doesn't say it for the other parts or for other declarations. RFC 0254 (draft, #1353) writes that down, and needs Nikhil's decision.

## Expectation and trust changes

**This changes what is trusted:** both core checkers refuse programs they accepted before (`partsScoped`, `tyScoped` and `evScoped`, `checkFn` and the check of names bound twice in `Kernel.lean`, `anyBound`, `reservedName` and `belongsToType` in `Syntax.lean`; `parts_scoped`, `own_bind_once` and `check_job` in `check.rs`, `free_names` in `any.rs`, `names.rs`). They also accept one kind of program that they refused: an associated type whose definition needs its own parameter for its level.

46 new programs in `litmus-chapter13`, 40 of them refused, so `CORPUS_SIZE` goes from 2149 to 2195. The reviewer's three programs are among them. Three stored programs had signatures with undeclared names. All three were refused before too:

- `a default body that does not take Self first`, and `an implementation's function that does not take its indices first`: I changed the programs so that they still test what their names say.
- `a returned borrow whose type mentions the opened type` is now refused by `core.syntax.functions` instead of `core.any.exit`.

## Verification

On this commit, with today's main joined:

- `lake exe export chapter13`: 2,195 programs, which are the stored ones. Apart from the three above, no older program changed its verdict or message.
- `cargo test -p proverb-core`: passed, including agreement with Lean on all 2,195 programs. Clippy on core and elab with `-D warnings`: clean.
- `cargo xtask check`: 0 errors, 3 warnings.
- `lean/rule_inventory.py --base origin/main`: clean.

On the commit before the last merge of main (4a527949eb), all passed: `cargo test` of `proverb-testkit`, `proverb-elab`, `proverb-erase` and `proverb-types`.

Left to CI: the driver's tests. The reviewer measured the cost at 80e4264ddb: +0.2% instructions on the two benchmark programs. It isn't measured for the later changes.

Not run: the full Lean kernel test and the full type comparison.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
