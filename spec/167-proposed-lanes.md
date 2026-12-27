# 167. Proposed: loops across lanes (RFC 0167)

**Every rule in this chapter is a proposal of [RFC 0167](../design/rfcs/0167-lanes.md). It binds nothing until the
owner accepts that RFC, and none of it is implemented.** It uses `Has(F)` from
[chapter 121](121-proposed-asm-code.md) and constants of traits from [chapter 138](138-proposed-constants.md). The
revisions at the end say what changes in other chapters.

A *vector* is an ordinary array of numbers, such as `[u8; 32]`, and a *mask* is an ordinary `[bool; 32]`. There is no
vector type. Three words before and after an ordinary `for` make vector code of it, each with one meaning:

| Part | Meaning |
|---|---|
| `for k in 0..32 { .. }` | which steps there are |
| `pack for ..` | every step gives a value or a proof, and the loop collects them |
| `for .. across lanes` | no step sees what another writes, and the steps become vector code |

A *lane* is one step of a loop across lanes. `N` below is the number of steps.

## The loop

r[syntax.pack]
`pack`, `across` and `lanes` are words in one position each, and names elsewhere: `pack` directly before `for`,
`across` after the complete head of a `for`, and `lanes` directly after that `across`.

```
for         = `for` pattern `in` head across? gives? block (`else` block)?
pack        = `pack` `for` pattern `in` head across? block
across      = `across` `lanes`
```

`pack` is one more `block-like` form. A `for` with `pack` or `across`, a *packed* loop or a loop *across* lanes, has
no label, no `gives` and no `else`. It runs, so it is an error in logical code, and it is no constant expression.
Anything but `lanes` after `across` is an error that says that only `lanes` can stand there yet.

```
let sum = pack for k in 0..8 across lanes { a[k].wrapping_add(b[k]) };       // [u32; 8]
for k in 0..text.len() across lanes { text[k] = upper(text[k]); }
```

r[ops.for.array]
`for x in a { .. }`, where `a` has a type `[T; N]` and `T` is `Copy`, runs the body once for each element, in order. `a`
is evaluated once, before the first step, and `x` is a copy of the element that this value has. So it means
`let hidden = a; for k in 0..N { let x = hidden[k]; .. }` with names `hidden` and `k` that the body cannot use. An array
whose elements are not `Copy` still needs a call, as in `ops.for.consume`.

r[pack.steps]
The head of a loop with `pack` or `across` is a range `a..b` of type `usize`, written in the head itself, or an array
as in `ops.for.array`. The pattern is a plain name or `_`. In the body `a <= k && k < b` is known of a range's
variable `k`. The body cannot assign the loop's variable. With `across`, the elements of an array in the head have a
lane type (`lanes.type`).

A packed loop that collects values has a number of steps that is an array length: `b` as
[types.arg.const](138-proposed-constants.md) allows, where `a` is the literal 0, and `b - a` where both are constant
expressions that name no generic parameter. There it is an error if `a` is larger. Any other loop here may compute `a`
and `b` as it runs. It evaluates each once, `a` first. It has `b - a` steps, or none where `a` is not less than `b`.

r[pack.value]
The body of a packed loop gives a value at the end of each step. The type of that value decides what the loop gives:

| The body gives | The loop gives |
|---|---|
| `T`, not a tuple | `[T; N]`, in the order of the steps |
| a proof `@(P)` | `@(forall \|j: Nat\| j < N ==> P)`, where `P` speaks of step `j` |
| a tuple | a tuple with as many parts, each made from its part by this table |

A type parameter is no tuple, whatever type it stands for. A body that gives `()` is an error that proposes to leave out
`pack`. A step's value gets its type as any expression does. So the statement of a proof comes from the result of a
function, or from a `let` with a type.

`P` may name only what means something after the loop:

- the loop's variable. For step `j` a range's `k` stands for `a + j`, and an array's `x` for its element `j`;
- a part of the tuple that stands before the proof, as in `(r: T, @(P))`. It stands for element `j` of that array;
- what the body finds outside and the loop doesn't change, such as `let before = model!(xs);` from before the loop;
- the step's own element `p[e]` (`across.own`). It stands for what `p` holds there after the loop, so the fact must
  hold when the step ends;
- `p.len()` of an array or slice whose own elements the step changes, which is the length before the loop and after it;
- a local of the body that never changes, if the step gives it as a part before the proof, or ends with it in an own
  element after `p[e] = u`. It stands for that element. If there are several, it is the first such part, or else the
  own element that the step assigned first.

Any other name in `P`, such as another local or a total, is an error that proposes a `let` with a statement about the
element. Nothing else that a step finds out is known after the loop, also not the value of a simple body.

```
let (low, h) = pack for k in 0..32 across lanes { digit(xs[k]) };
// `digit` gives (r: u8, @(r < 16)), so h: @(forall |j: Nat| j < 32 ==> low[j] < 16)
let h3 = h(3, _);                                             // low[3] < 16
```

r[pack.body]
Without `across`, a packed loop runs its steps in order, and its body is any code that the body of a `for` may be:
it may loop, call, allocate and change variables outside. A step may abort. It cannot leave the loop in another way: a
`break` or `continue` of this loop, and a `return` or `?` that would leave the loop, are errors. The array exists once
the loop has ended. No step can name it.

`T` is any type that an array can have as its element.

```
let squares = pack for k in 0..256 { slow_square(k) };        // [u32; 256], without a first value for each element
```

## Steps that don't see each other

r[across.apart]
With `across`, a step reads variables outside the body as they were before the loop, and changes only

- variables that its own body declares;
- its own elements (`across.own`);
- totals (`across.total`).

A write to anything else is an error that names the place. No permission of the code around the loop is in reach.

So no step can tell whether another has run. The loop means the plain loop without `across`, and no program can see in
which order the steps ran, or that some ran at the same time.

r[across.own]
In a loop over a range, a step may read and assign `p[e]`, where

- `p` is an array or a slice outside the body that the code there could assign, or a part of one. Every index in it
  is even (`lanes.read`), and it names no local of the body. Its elements have a lane type (`lanes.type`);
- `e` is `k`, or a sum of `k` and numbers that are even (`lanes.read`).

This is the step's *own element* of `p`. The body then reaches `p` only by this same `e`, or as `p.len()`, its length
before the loop. A place that may overlap `p` is out of reach, by the rules for two borrows that are held at the same
time: a proof of `i !== j` keeps `m[i]` and `m[j]` apart. No two steps have the same own element.

`e` is in bounds in every step. The proof uses what is known before the loop, and no test in the body. The error for
a proof that needs an even test proposes to put the `if` around the loop. Reading `p[e]` after an assignment gives
the new value. After the loop, the length of `p` and its other elements are as before. What was known of the old
elements stays known of the old ones only. If the type of another field of the same struct mentions `p`, the
assignment is an error.

```
for k in 0..32 across lanes { a[i + k] = a[i + k].wrapping_add(b[k]); }      // accept
for k in 1..32 across lanes { a[k] = a[k - 1].wrapping_add(b[k]); }          // reject: across.own
let h = pack for k in 0..n across lanes { let (u, up) = upper_ok(xs[k]); xs[k] = u; up };
// h: every element of `xs` is upper case now
```

r[across.total]
A *total* is a `let mut` variable outside the body, of an integer type or `bool`, that the steps only add to. Every
mention of a total `t` in the body is in an assignment of one of these forms, all with the same operation, where `e`
doesn't name `t`:

- `t = t.wrapping_add(e)`, `t = t.wrapping_mul(e)`, `t = t.min(e)`, `t = t.max(e)`;
- `t = t & e`, `t = t | e`, `t = t ^ e`, or with `t` on the right, or as `t &= e`, `t |= e`, `t ^= e`.

An assignment may stand under an `if`. In each of these operations the order of the steps does not change the result,
so `t` has the value that the plain loop gives it. Any other assignment to a variable outside is an error that lists
these forms. For `t + e` it proposes `wrapping_add`, for `t || e` it proposes `|`, and for `saturating_add` and for
floats it says that the order of the steps would show. Nothing is known of `t` after the loop but its type.

## The body of a lane

r[lanes.body]
All lanes run the same instructions, and only their data differs. The body of a loop across lanes is made of these
forms:

- literals, names, blocks, `let` and `let mut`, and assignments that `across.apart` allows;
- reads as `lanes.read` allows;
- operators and `as` on lane types (`lanes.type`). The right operand of `/` and `%` on integers is a constant
  expression, which may name const parameters;
- `if`, and `match` on a number or a `bool`;
- tuples and *plain structs*: `Copy` structs whose fields that exist at run time have lane types, or are plain structs
  or tuples of them;
- `for r in c..d { .. }`, without `break` and `continue`, where `c` and `d` are even (`lanes.read`), and `for c in cs`
  over an array that is even;
- `xs.len()` of a slice or an array;
- calls of `#[lane]` functions (`lanes.mark`);
- logical code, proofs, and calls of erased functions.

Any other form is an error that names it and says why the lanes can't do it together: a `while`, a `loop`, a `return`
or `?`, a closure, an `asm` block, a `using`, another loop across lanes, a borrow with `&mut`, a move out of a variable
outside. The error for a division by a number that differs per lane says that CPUs have no instruction for it.

Every value that exists at run time and is not even has a lane type, or is a plain struct or a tuple of them. In a
packed loop across lanes the body gives a lane type, a proof, or a tuple of these. A plain struct is an error at
first: its fields would have to be interleaved in memory.

A variable outside the body cannot change while the loop runs, but for own elements and totals. So a tuple type in
the body may name it even if it is a `mut` local or a `&mut` parameter (`types.tuple.dependent`). It may not name an
own element. A proof about one is a value of its own, as in `let h: @(xs[k] < 16) = _;`.

So a lane allocates nothing, waits for nothing and never aborts.

r[lanes.read]
A value in the body is

- *even* if it is the same in every lane: an expression that names neither the loop's variable, an own element, nor a
  local that is not even. The variable of an inner `for` is even, and a `let mut` is not;
- *fixed* if it is made of literals, constants, const parameters and the variable `k` of a range between constants
  alone, so that the compiler knows it for each lane.

A local of the body that has only the value of its `let` counts as that value, here and in `across.own`.

What the body reads through indexes has a lane type. A read whose indexes are all even may also give a plain struct.
The place has one of these forms:

- every index is even. All lanes read one element;
- every index is even but the last one, no field follows that one, and it is a sum or difference of even numbers and
  one `p`, or `p` alone, where `p` is `k`, `k` times 2, 3 or 4, or `k` divided by a constant, for the variable `k` of
  a range. The lanes read elements that lie close together;
- every index is fixed, no field follows the last one, and the place is part of an array, not of a slice;
- the last index is anything, no field follows it, and it is an index into an array whose type alone says that it has at
  most 64 elements. The indexes before it are even.

An `as usize` changes nothing here. In a loop over an array, its variable `x` is an element and none of the numbers
above. Any other read is an error that says that each lane would read its own place in memory, and names
`lanes::gather`. A read through a method, as of a `Vec`, is an error that proposes to borrow it as a slice before the
loop.

r[lanes.reach]
A read is *partial* if only some lanes may reach it: it stands in a branch of an `if` or a `match`, or in the right
operand of `&&` or `||`, and the test is not even. A vector load covers all lanes. So a partial read in one of the first
two forms of `lanes.read` must be right in every lane: its index is in bounds, and each proof that computing the index
needs, such as `1 <= k` for `k - 1`, holds. These proofs use what is known before the outermost such test around the
read, with the values of the locals in the index, and not what the tests give. The error says so, and proposes
`lanes::load_part`.

If the index names the variable of an inner `for`, that loop stands around the outermost such test. The error proposes
to put the `if` inside the loop.

A read in one of the last two forms is not affected. The compiler knows how long that array is, and loads nothing
outside it. Neither is an own element, which is in bounds in every step by `across.own`.

In the core a partial read of the first two forms stands before that test, and so do its proofs. A partial assignment to
an own element becomes an assignment in every lane, which writes back the old value where the lane doesn't assign. No
other thread can see that, since `p` is held exclusively.

```
fn some(want: &[bool; 32], xs: &[u8], i: usize) -> [u8; 32] needs(@(i + 32 <= xs.len())) {
    pack for k in 0..32 across lanes { if want[k] { xs[i + k] } else { 0 } }                  // accept
}
fn tail(xs: &[u8], i: usize) -> [u8; 32] needs(@(i <= xs.len())) {
    pack for k in 0..32 across lanes { if k < xs.len() - i { xs[i + k] } else { 0 } }         // reject: lanes.reach
}
```

r[lanes.mark]
`#[lane]` before a function that runs lets a loop across lanes call it. The function works on the numbers of one lane:

- its parameters and its result have lane types, or are tuples or plain structs of them, passed by value. Logical
  parameters and proofs may stand among them;
- its `needs` and `gives` list propositions only;
- its body has the forms of `lanes.body`. Its parameters are not even. It reads no slice, and an array only as the
  last two forms of `lanes.read` say, so also a constant;
- `return` is allowed outside an inner loop, where it is another way to write an `if` with an `else`;
- it does not call itself, also not through other functions. A call of a method on a type parameter counts as a call of
  that method in every implementation.

It is checked where it is written, so an error in it is reported there and not at a call. It is an ordinary function
otherwise, and any code may call it. A loop across lanes, and a `#[lane]` function, call only functions that have the
attribute, also within one package. The error for one without it proposes to add it.

On a trait's method the attribute asks the same of every implementation, whose method has the attribute too. So a lane
may call the method on a type parameter.

A trusted declaration of `foundation` may have the attribute. std gives it to the methods of the integers that
compute without aborting, such as those that wrap or saturate, `min`, `max`, `abs_diff`, the rotations and the bit
counts. For an operation that CPUs do in one instruction and that a compiler doesn't recognize when it is written
out, such as a multiplication that rounds, std has a function too.

## What the compiler makes of it

r[lanes.code]
Every build accepts the same loops, whatever its backend, its target and its optimization.

An optimizing build for an architecture with vector registers turns each operation of the body into operations on
whole registers. An `if` whose test is not even becomes a choice between the values of its branches. A read of the
first two forms of `lanes.read` that the core has in such a branch is made only for the lanes that reach it, and is
never widened. Own elements, and reads of the last two forms, may be loaded whole. A loop with more steps than a
register has lanes runs in pieces of one register or a few. Steps that are left over at the end run in smaller
pieces, or one after another. A total is kept in one register or a few and put together after the last step. Where
the CPU has no instruction for an operation, the compiler uses several, and a report that the build can write lists
the place and the operation, and also a number of steps that doesn't fill its registers. That a loop is accepted
never depends on this.

Any other build may run the steps one after another. A packed loop without `across` may become vector code too,
without a promise.

r[fn.features]
A function whose `needs` has `@Has(F)` in this instance, where `F` is a feature of the build's architecture, is compiled
for CPUs that have `F` and the features that `F` includes. `@Has(F)` is an entry, or a part of one
(`perm.tuple.parts`), once associated types of known implementations are reduced. So `needs(F::Needs)` counts
(`lanes.width`). A closure that lists such a fact is compiled in the same way. The
compiler uses an instruction that not every CPU of the target has only in such a function and in asm code. It moves no
such instruction to a place where the fact is not proved.

How a function is called doesn't depend on its features.

```
fn sum_avx2(xs: &[u32]) -> u32 needs(@Has(Avx2)) { .. }       // compiled for AVX2
fn sum(xs: &[u32]) -> u32 { sum_avx2(&xs) }                   // reject: nothing proves `Has(Avx2)`
```

## The library

r[lanes.type]
`foundation::lanes::Lane: Copy` is a trait without members. The integer types of up to 64 bits, `usize`, `isize`,
`bool` and, once they are built, the float types of [RFC 0060](../design/rfcs/0060-floats.md) implement it. No other
type does, and a program cannot add one. A *lane type* is one that implements it, so generic code uses `T: Lane`.
`Number: Lane` is implemented by the same types but `bool`. It has the traits of `+`, `-` and `*` as supertraits.
`Bits: Lane` is implemented by the integers and `bool`, and has those of `&`, `|`, `^` and `!`. On operands of a type
`T: Number` or `T: Bits` these operators are operations of a lane, as on the numbers themselves.

r[lanes.width]
A *width* is a type that stands for the vector registers of some CPUs. `std::lanes` has two traits for it. One says
which proofs code of that width needs, and the other how many lanes one register holds:

```
trait Width { type Needs: Fungible; }

trait Vectors<T: Lane>: Width {
    const LANES: usize;
    logic fn some() -> @(0 < Self::LANES && Self::LANES <= 256);
}
```

Each feature type for which the registers get wider implements them. `Avx2` has `type Needs = @Has(Avx2)` and 32 lanes
of `u8`. `Needs` is a tuple of proofs where a width uses several features. `std::lanes` also has the type `Baseline`,
which stands for what every CPU of the architecture has. Its `Needs` is `()`, as an instruction that every CPU has asks
for no `Has` (`asm.arch.has`). Its `LANES` depends on the architecture alone, and not on the CPUs that a build is for:
16 lanes of `u8` on x86-64 and AArch64, and 1 where the architecture promises no vector registers.

A function that works with every width lists `F::Needs`, and names no architecture. Any type may implement the two
traits. A `LANES` that the features don't match gives slower code and not wrong code (`lanes.code`).

`for_cpu!(F => e)`, a macro of `std::lanes`, is a chain of `if`s: for each feature type that std lists for the
architecture, widest first, it calls `has_f()` and is `e` with that type in place of `F`, and at the end it is `e` with
`Baseline`. Every branch proves what `e` needs and gives, as in an `if` that the program writes. On an architecture
without such a list it is the last one alone.

```
fn find<F: Vectors<u8>>(xs: &[u8], b: u8) -> usize needs(F::Needs) { .. }

fn find_fast(xs: &[u8], b: u8) -> usize {
    for_cpu!(F => find<F>(&xs, b))              // if has_avx2() { find<Avx2>(&xs, b) } else { find<Baseline>(&xs, b) }
}

fn wide(xs: &[u8], b: u8) -> usize { find<Avx2>(&xs, b) }                    // reject: nothing proves `Has(Avx2)`
```

r[lanes.fn]
What needs several lanes at once is an ordinary function of `std::lanes`, called outside the loop. The first ones are:

| Function | Value |
|---|---|
| `any(m)`, `all(m)`, `count(m)` | Whether some lane of the mask is true, whether every one is, how many are |
| `first(m)`, `last(m)` | `Some(k)` of the first or last true lane, or `None`. A `match` on it knows `k < N` and `m[k]` |
| `bits(m)` | A `u64` whose bit `k` is lane `k`, for at most 64 lanes |
| `sum(v)`, `min(v)`, `max(v)` | Over all lanes, which are numbers. The sum of integers wraps. `min` and `max` need `0 < N` |
| `eq(a, b)`, `ne`, `lt`, `le`, `gt`, `ge` | The mask that compares lane by lane |
| `interleave(a, b)`, `split(c, d)` | Two arrays that hold `a[0], b[0], a[1], b[1], ..` one after the other, and back to `(a, b)`. `N` is even |
| `transpose(m)` | Rows as columns |
| `gather(xs, idx)` | `xs[idx[k]]` in lane `k`. It needs a proof that every index is in bounds |
| `scatter(xs, idx, v)` | Writes `v[k]` to `xs[idx[k]]` for each `k` in order, so the last one stays where two are equal. It needs the same proof |
| `store(xs, i, v)` | Writes `v` to the slice `xs` from `i` on, and nothing else |
| `load_part(xs, i, d)` | `xs[i + k]` where that exists, and `d` in the other lanes |

Each has a body in Proverb that is checked against its contract. An optimizing build may use instructions chosen for
the function in place of its body. That these give what the body gives is trusted (`trusted.lanes`). A sum of floats
adds in the order of its body, which depends on `N` alone and not on the CPU.

r[lanes.ops]
std implements operators between two arrays `[T; N]`, element by element: `+`, `-` and `*` for `T: Number`, and `&`,
`|`, `^` and `!` for `T: Bits`. It uses the traits that any type can implement, such as `Add` (`std::ops`). `a + b`
needs a proof of `forall |k: Nat| k < N ==> T::add_ok(a[k], b[k])`, which says that no element overflows, and `r[k]`
is known to be the sum for every `k`. The methods of the integers that wrap, saturate or take the smaller or larger
number have versions for such arrays too. All of them are written with `pack for .. across lanes`.

`a == b` asks whether two arrays are equal, and gives one `bool`. `lanes::eq` compares lane by lane. No operator
takes an array and a number: `a * [3; 8]` says what is meant.

## The core

r[core.pack.syntax]

```
s ::= pack H (d..) [k < n; h] as (P..) { s }; s        one step for each k; d.. are its destinations; P.. as gives
    | yield (o..; u..) using (t..)                     end a step; u.. are the next arguments of a loop's header
H ::= [p -> v, ..](y: A := t, ..)                      steps in order, with the header of a loop
    | across                                           steps that don't see each other
d ::= p: [T; n] as r                                   a new array: o is its element, r its name in P..
    | q[i + k] by b as x -> r                          the step's own element of q: the place x during the step
    | t with op                                        a total: o is added to t with op
```

`n` is a number that is known before the statement. Elaboration makes it `if a < b { b - a } else { 0 }` for a range
from `a` to `b`, and `k` counts from 0. A loop over an array binds the element first.

r[core.pack.check]
At `pack across (d..) [k < n; h] as (P..) { s1 }; s2`:

- *The destinations.* Each `p` is a moved-out place. Each `q` and each `t` is held by `&mut` until the statement
  ends, as by a `hold` (`core.check.hold`). So it is whole, no type of a sibling field depends on what it holds, and
  it is out of reach with every place that overlaps it. Elaboration writes a read of a place that a proof keeps apart
  from `q` through a `hold` by `&`, which carries that proof. All `q` and `t` are pairwise apart, with the proofs of
  `core.check.apart`. `b` proves `forall k: Nat, k < n -> i + k < len q`. The type of `t` and `op` are among those of
  `across.total`.
- *A step.* `s1` is checked once with a fresh `k: usize` and `h: k < n`. It may read every place around it that is
  not out of reach. `x` is a whole place that holds element `i + k` of what `q` held before the statement. `s1`
  assigns, takes from, holds by `&mut` and ends no other place that it did not declare. The permissions of the
  context are not in scope.
- *Its end.* Each path of `s1` ends in `yield` or `absurd`. No jump, `return` or `abort` leaves it. At
  `yield (o..) using (t..)` the conditions of `core.check.return` hold: every local of `s1` can end, each linear
  variable that `s1` introduced is used, and none that it found is, and no hold of `s1` is in force. There is one `o`
  for each new array and each total, of its element's type or its type. A step that adds nothing to a total gives the
  value that `op` leaves alone, such as 0 for `wrapping_add`. Each `x` is whole. `t..` prove `P..`, with `o` for the
  `r` of a new array, and what `x` holds for the `r` of an own element. `P..` name no total.
- *After it.* Each `p` is whole at a fresh logical variable `p'`, and each `q` and `t` at a fresh `q'` and `t'`. What
  was known of the old contents of `q` and `t` stays known of those old values only. New in `L` are, for each `P`,
  the fact `forall k: Nat, k < n -> P` with element `k` of `p'` and element `i + k` of `q'` for the `r`s, and for
  each `q` that `q'` has the length of `q`, and its elements outside `i..i + n`.

With a loop's header in place of `across`, `s1` is checked as the body of a loop is (`core.check.loop`), with
permissions, and `yield` checks `u..` as a `continue` checks its arguments. Each path still ends in `yield` or
`absurd`, or in an `abort`: a `return` or a jump out would lose the elements that earlier steps have made. Its
destinations are new arrays only, and `T` is any type. An `o` is moved into its array. `P..` name no place that the
header lists and none of its parameters. After the statement each listed place is whole at a fresh variable, with
nothing known of it but what the parameters say at the places' new contents.

The core does not check `lanes.body` and `lanes.read`, and nor does it need to: they decide what code is fast, not
what is safe. A backend that cannot turn a statement into vector instructions runs its steps one after another.

## Revised rules

Accepting the RFC changes these rules in their own chapters:

- `syntax.lex.contextual`: `pack`, `across` and `lanes` join the words, in the positions of `syntax.pack`.
- `syntax.expr`: the row of `for` is the one of `syntax.pack`. `syntax.stmt`: `block-like` gains `pack`.
- `syntax.attr`: `#[lane]`, before a function or a method, joins the table.
- `ops.for.consume`: an array of `Copy` elements is the one head that needs no `Iterator` (`ops.for.array`).
- `core.syntax.statements`: the statements of `core.pack.syntax` join the list.
- `asm.code`: a packed loop and a loop across lanes join the code that is an error in asm code.
- `types.tuple.dependent`: a `mut` local or a `&mut` parameter may be named where `lanes.body` says so.
- `trust.base`: `trusted.lanes` joins what is trusted: the instructions chosen for a function of `std::lanes`.
