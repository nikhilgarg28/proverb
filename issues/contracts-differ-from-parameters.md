# Where `needs` and `gives` differ from parameters and results

- **Kind:** decision
- **Status:** open
- **Blocks:** marking the principle of [chapter 4](../spec/04-functions.md) as a rule
- **Rules:** `fn.contract.explicit`, `fn.contract.final`, `fn.accessor.one`, `fn.pointer.from`, `fn.closure.type`, `syntax.fn`, `fn.entry.roots`

## Question

The owner decided that `needs` and `gives` are sugar for a longer parameter
and result list, and that `Fungible` is the only extra requirement
([needs-gives-are-sugar](../design/decisions/needs-gives-are-sugar.md)). The
rules below differ. For each one, does it change, or is it an exception?

The owner answered on 2026-12-25: D1 to D5 change as recommended, and D6 stays
as an exception
([decision](../design/decisions/needs-gives-differences-settled.md)).
[RFC 0135](../design/rfcs/0135-contracts-as-parameters.md) has the rules for D1
to D5. For D4 the owner chose later that day that a pointer type has its own `needs`
and `gives`, option b without the closure types
([decision](../design/decisions/pointer-types-have-contracts.md)). The owner accepted that
text on the same day ([decision](../design/decisions/rfc-0135-accepted.md)). The issue stays open until it is
built.

Every program here was run through `proverb check` of the compiler at
`3265657fe`, unless it says otherwise. `L` is a `Fungible` type that is
`!Discard`, and `Abort` is the permission to end the process.

## Rules that differ

### D1. What a call gives does not leave a block or an `if`

```
fn f(l: L) -> u32 gives(L) { 1 }
fn g(l: L) -> u32 gives(L) { let r = { f(l) }; r }      // P0311: `L` would be discarded

fn f(l: L) -> (u32, L) { (1, l) }
fn g(l: L) -> (u32, L) { let r = { f(l) }; r }          // accepted
```

The entry enters the scope of the block that contains the call and ends with
it. `if c { f(l) } else { f(l) }` is the same, also as the last expression of a
function, where `f(l)` alone is accepted. A type that is `Discard`, such as
`Abort`, is dropped at the end of the block, and the error comes later, where
the permission is missed. An unnamed fact does survive an `if` when every
branch proves it, but `let r # h = if ..` is P0201.

- **a.** A block, an `if` or a `match` hands on what its last call gives, as
  it hands on the value. Where branches meet, each gives the same entries.
- **b.** Keep it: a call's entries belong to the block that contains the call.

Recommended: a.

### D2. `final!` is only allowed in `gives`

```
fn f(n: &mut u32) gives(@(final!(n) === 3)) { n = 3; }            // accepted
fn f(n: &mut u32) -> (h: @(final!(n) === 3)) { n = 3; _ }         // P0202
```

- **a.** Allow it in the type of a result.
- **b.** Keep it.

Recommended: a.

### D3. A result list holds places or values, and `gives` may add to a place

```
fn f(p: &P) -> (x: &u32) gives(@(x === p.x)) { p.x }              // accepted
fn f(p: &P) -> (x: &u32, h: @(x === p.x)) { (p.x, _) }            // P0211
```

`fn.accessor.one` refuses a result list that mixes the two. No rule refuses
the first form. With an owned permission in `gives` beside a place, the
compiler says that it is not supported yet (P0300).

- **a.** Allow a result list to mix places and owned values.
- **b.** Keep it, and state that `gives` is the way to return a value beside
  a place.

Recommended: a. A proof beside a place costs nothing in Core. An owned value
needs one new component in the result, and no new trust (RFC 0135).

### D4. A function with a contract has no function pointer

```
fn f(a: &Abort) -> u32 { 1 }
let p: fn(&Abort) -> u32 = f;                                     // accepted

fn f() -> u32 needs(&Abort) { 1 }
let p: fn(&Abort) -> u32 = f;                                     // P0226
```

A closure's type likewise has parameters and no `needs` (`fn.closure.type`).

- **a.** A function's entries count as its last parameters and results when
  its address is taken, so the second program is accepted. The pointer type
  still writes them as parameters.
- **b.** As a, and pointer and closure types may also write `needs` and
  `gives`.
- **c.** Keep it.

Recommended: a. An entry that a parameter of that type could not state stays
refused, as it is for a parameter.

### D5. An entry may have a condition

The grammar has `gives(T if c)` (`syntax.fn`). A parameter or a result has no
such form (P0010). The compiler parses the entry and says that it is not
supported yet (P0300).

- **a.** Remove the form. A function that may or may not hand something back
  returns an `Option`.
- **b.** Allow it on parameters and results as well.
- **c.** Keep it on entries only.

Recommended: a. Chapter 3 uses the form in one example, `acquire`.

### D6. `main` receives the roots only through `needs`

```
fn main() -> u32 needs(a: Abort) { 1 }                            // accepted
fn main(a: Abort) -> u32 { 1 }                                    // P0902, from `proverb run`
```

- **a.** Accept both.
- **b.** Keep it.

Recommended: a. The owner chose b, because `main` is where many of these
permissions originate.

## Where only the compiler differs

The rules already treat these alike, or say nothing against it. They need a
fix and no decision.

| # | Program | Now | With a parameter or result |
|---|---|---|---|
| C1 | Two `Abort` locals `a` and `b`, with `b` held by an alias; `need()` looks for one | P0307: it takes `b`, the newest. `fn.contract.find.choice` says that only an available value is eligible | `need(&mut a)` is accepted |
| C2 | `need(&b)`, where `need` also has `needs(Abort)` and `a` is free | P0307: it takes `b`. The same rule reserves what the call writes first | `need(&b, a)` is accepted |
| C3 | `let h = &x; need() # (&h)` | P0224 | `need(&h)` is accepted |
| C4 | `need() # (mk(a))`, `need() # (&p.a)`, `need() # (p.a)` | P0300: only a local may be passed | Accepted |
| C5 | `gives(&Abort)` | P0300. `fn.contract.entries` allows a reference in both blocks | `-> (x: &u32, a: &Abort)` is accepted |
| C6 | `needs(mut a: Abort)`, then `a = b` in the body | P0210, and the fix it suggests is `mut mut a`. Borrowing `a` by `&mut` works. The grammar of chapter 30 has no `mut` on an entry, and `GRAMMAR.md` does | Accepted |
| C7 | `fn f<n: Nat>(x: u32) needs(@(x === n))`, called as `f(x) # (h)` | P0300: `n` is not inferred | `f(x, h)` infers `n` |

C1 is part of the build of RFC 0123, whose lookup skips a borrowed value.

## What is not a difference

- A call passes parameters in parentheses and entries after `#`, and neither
  in the other's place (P0201). The owner confirmed this on 2026-12-25: the two
  forms are consistent, not identical.
- A call never takes a generic argument from a value that it finds by type
  ([call-never-infers-generics-from-needs](../design/decisions/call-never-infers-generics-from-needs.md)).
  The caller wrote nothing to infer from. In `f() # (&a)` the entry fixes a
  lifetime or a type as an argument does.
- `extern fn` refuses a proof both as a parameter and as an entry.
- An implementation repeats the order and types of its trait's parameters
  and of its entries alike.
- A closure that takes `&Abort` from around it lists it as it lists any other
  value (RFC 0123).

A loop's `gives` and a label's `needs` are not a function's, and are not
covered here.

## Log

### 2026-12-25

Raised with the decision, from a comparison of the specification, the accepted
RFCs and the compiler by pairs of small programs.

The owner took the recommendations on D1 to D5 and kept D6 as it is. RFC 0135
drafts the rules.
