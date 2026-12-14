# Naming a place

- **Status:** accepted

A study of a binding that gives a name to a place for the rest of a block.
The rules are in chapter 3 of the specification (`values.alias`).

## The need

A place expression can be used only where it is written. Two programs want
more.

**Several statements on one sub-place.**

```
v[1..].sort();
v[1..].reverse();
let m = v[1..].len();           // the slice expression three times; each is a separate access
```

**A proof about a yielded place.** An accessor's result has no name inside
the function that returns it, so no lemma can be applied to it.

```
fn get(&self, h: &Handle<a>) -> (r: &T)
    gives(@(r === self[h.idx]))
{
    ..
    self.slots[i].get()         // what is known: slots[i] === Some(r) and slots[i] === Some(vals[i])
}                               // what is needed: r === vals[i], one lemma away, with nowhere to call it
```

## The proposal

```
let s = &mut v[1..];            // s names the place v[1..] until the end of this block
let r = &self.slots[i].get();   // r names the place the accessor yields
```

`let x = &p;` and `let x = &mut p;` bind `x` as an *alias* of the place `p`.
The place expression is evaluated once. From the binding to the end of the
enclosing block, `x` is used exactly as a parameter of that mode is used
inside a function: read it, call methods on it, pass it on as `&x` or
`&mut x`, and for `&mut` assign to it and to its parts.

**The meaning is a call.** The rest of the block behaves as the body of a
function that takes `p` by that mode, called right there. Every rule below
is the existing rule for an argument held by `&` or `&mut` for the duration
of a call; none is new.

## Rules

| # | Rule | Where it comes from |
|---|---|---|
| A1 | The alias lasts from its binding to the end of the enclosing block. It cannot be ended earlier and its extent is not inferred | A call lasts until it returns |
| A2 | While a `&mut` alias lasts, no place that overlaps `p` may be used except through the alias. While a `&` alias lasts, overlapping places may be read and not written | Arguments do not overlap unless both are `&` |
| A3 | Distinct fields are distinct places: `let a = &mut s.x;` leaves `s.y` usable | Distinct fields borrow independently |
| A4 | A `&mut` alias must be whole when the block ends, and on every early exit from it | A place held by `&mut` is whole when the borrow ends |
| A5 | An alias is fixed. `x = e;` writes through a `&mut` alias; it never makes `x` name another place | A parameter does not change which argument it is |
| A6 | An alias is not a value, and no expression has an alias as its value: mentioning `x` where a value is wanted reads or moves the value at the place, as mentioning a parameter does. So an alias cannot be stored in a field, a tuple, an array or an enum, and it cannot be captured by a closure that outlives the block | No value contains a reference |
| A7 | An alias may be the result of an accessor function when its place is rooted as an accessor's result must be | The accessor origin rule |
| A8 | Binding an alias of a field that a sibling's type mentions opens the struct, as assigning or borrowing that field does | Dependent fields |

## Why this is not a borrow checker

- **No lifetimes.** The extent is a block, known from the syntax. Nothing is
  inferred and nothing is named.
- **No reference type.** An alias has the type of its place and a mode. It
  cannot appear in a field, a parameter type, a result type or a generic
  argument, so it cannot flow.
- **One check.** The only question the compiler answers is "is `p`, or a
  place overlapping it, used in this block after this line?", which is the
  overlap check it already performs across the arguments of one call.

If stating a rule had needed a region or a lifetime variable, the design
would have failed this test. None does.

## In the core

An accessor call in place position already holds its arguments "until the
enclosing statement ends" (`core.check.accessor`), and for a `&mut` result
connects `final` at that point. An alias changes one phrase: the arguments
are held until the enclosing block ends, and `final` is connected there.
For a place that is not an accessor call, an alias is the path itself and
the symbolic store needs nothing.

The soundness argument for accessors does not depend on the extent being
one statement, only on its being a region of the program with a single
entry and known exits.

## The two programs, with aliases

```
{
    let s = &mut v[1..];
    s.sort();
    s.reverse();
    let m = s.len();
}                               // v is usable again here
```

```
fn get(&self, h: &Handle<a>) -> (r: &T)
    gives(@(r === self[h.idx]))
{
    let here = auth_has() # (&self.auth, &h.deed);
    let (inb, some) = self.live(h.idx, Map::keys_has(self.vals, h.idx, here));
    let r = &self.slots[h.idx as usize].get();          // gives slots[idx] === Some(r)
    prove(r === self.vals[h.idx]) by Option::some_inj(trans(sym(_), some));
    r
}
```

`Option::get` keeps its natural contract; the caller's proof is the
caller's business.

## Programs that must be rejected

```
let s = &mut v[1..];
v.push(0);                      // A2: v overlaps s, and s lasts to the end of the block
s[0] = 1;
```

```
let a = &mut v[0];
let b = &mut v[0];              // A2: overlaps a
```

```
struct Holder { r: &u32 }       // A6: there is no such field type
```

```
fn local() -> &u32 {
    let n = 5;
    let r = &n;
    r                           // A7: a local is not a root
}
```

```
let mut cur = &mut list.head;
loop {
    cur = &mut cur.next;        // A5: an alias is fixed; this would be an assignment through cur
}
```

```
let r = &mut self.slot;
let old = r;                    // moves the value out through the alias
return old;                     // A4: r's place is moved-out at this exit
```

## Programs that must be accepted

```
let a = &mut p.x;
let b = &mut p.y;               // A3
a = b + 1;
```

```
let total = {
    let row = &grid[i];         // & alias: grid stays readable
    row[0] + row[1] + grid[0][0]
};
grid[i][0] = total;             // the alias ended with the block
```

```
for i in 0..n {
    let cell = &mut cells[i];   // one alias per iteration
    cell.count += 1;
    cell.seen = true;
}
```

## What it costs

- **Blocks to end an alias early.** With no inferred extent, using the root
  again later in the same block means wrapping the alias and its uses in
  braces. Rust had the same cost before its checker learned to end borrows
  at last use, and people found it irritating. The alternative is to infer
  the extent, which is the first step of a borrow checker.
- **No cursors.** A5 rules out walking a structure by re-pointing an alias.
  That stays where it is today: ownership passed through the loop, handles,
  or the lifetime library.

## Decisions

| # | Decision |
|---|---|
| P1 | `let x = &p;` and `let x = &mut p;` bind an alias with rules A1 to A8 |
| P2 | Extent is the enclosing block, never inferred |
| P3 | An alias may be an accessor's result (A7) |
| P4 | `Arena::get` and `Option::get` have their natural contracts |

## Cases examined after the rules were fixed

- **A `match` place expression.** `let r = &mut match &mut e { A(x) => x, B(y) => y };`
  holds the scrutinee `e` for the block. Nothing new is needed.
- **A union payload.** The variant must be known at the binding. Changing
  the variant means assigning the union as a whole, which overlaps the
  alias and is rejected while it lasts.
- **Facts about the root.** A `&` alias leaves the root readable and
  unwritten, so facts about it stand. Under a `&mut` alias of an accessor's
  result, the root's value is not determined until the access ends, so the
  root is unreadable in logical code as well as runtime code; facts are
  stated about the alias, or about a model captured before the binding.
- **A tuple of places.** An accessor that yields two places is bound with a
  tuple pattern.

## Not done

- Nothing has been checked mechanically.
