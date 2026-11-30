# A place, or nothing

- **Status:** superseded

Superseded. A lookup that may fail returns `Option<Ref<k, V>>` under a
`using` scope (chapter 10, Lookups); the language has no optional place.
The text below is kept for its reasoning.
A study of how Proverb writes what Rust writes as `Option<&T>` and
`Result<&T, E>`. Nothing here is in the specification, and none of the code
has been checked.

## The problem

A borrow in Proverb is not a value. It is a mode on a parameter, a mode on
an accessor's result, or a name for a place. An accessor can yield a place,
or a tuple of places. It cannot yield "a place or nothing", because that
would be a value with a reference inside it.

Three ways to write it are compared on six pieces of code.

| | Variant | Language change |
|---|---|---|
| A | **Closure.** The function takes a closure and runs it on the place if there is one | None |
| B | **Check, then access.** One call answers the question and gives a fact or a handle; a second, which cannot fail, yields the place | None |
| C | **A result form for "place or else".** Written `-> ?&T` or `-> &T else E`, usable only where the call is written | A new result form and three ways to consume it |

For C, the consuming forms are `let x = &f() else { .. };` where the block
must leave, `if let x = &f() { .. } else { .. }`, and `let x = &f()?;`.

## 1. The first element, leaving early if there is none

```rust
// Rust
let Some(x) = v.first() else { return 0 };
score(x) + bonus
```

```
// A: closure
match v.first(|x| score(x)) {             // Option<u32>
    Some(s) => s + bonus,
    None => 0,
}
```

```
// B: check, then access
if v.len() == 0 { return 0; }
score(&v[0]) + bonus                      // the bound follows from the test
```

```
// C: place or else
let x = &v.first() else { return 0 };
score(x) + bonus
```

A turns the early exit inside out: whatever uses `x` must be inside the
closure, and the function's own `return` is not available there. B is the
shortest and is how Proverb code already reads.

## 2. A lookup that is an error when it misses

```rust
// Rust
let user = users.get(&id).ok_or(Error::NoUser(id))?;
audit(user);
send(user, msg)
```

```
// A: closure
match users.with(&id, |user, here| { audit(user); send(user, msg) }) {
    Some(r) => r,
    None => Err(Error::NoUser(id)),
}
```

```
// B: check, then access
let slot = users.find(&id).ok_or(Error::NoUser(id))?;     // Option<Slot>, a plain value
let user = &users[slot];                                  // no search and no failure
audit(user);
send(user, msg)
```

```
// C: place or else
let user = &users.get(&id) else { return Err(Error::NoUser(id)) };
audit(user);
send(user, msg)
```

`find` gives a handle and the fact that it is valid for this map as it is
now. `users[slot]` needs that fact. If the map is changed in between, the
fact is about an old version and the access is rejected, which is the
right answer.

In A the proof that `user` is the entry for `id` has to be passed as a
second closure argument, `here`, because a closure type has no contract.

## 3. Changing an entry, or inserting it

```rust
// Rust
if let Some(c) = counts.get_mut(&word) { *c += 1 } else { counts.insert(word, 1); }
```

```
// A: closure
if !counts.with_mut(&word, |c| { c += 1; }) { counts.insert(word, 1); }
```

```
// B: check, then access
match counts.find(&word) {
    Some(slot) => counts[slot] += 1,
    None => counts.insert(word, 1),
}
```

```
// C: place or else
if let c = &mut counts.get_mut(&word) { c += 1; } else { counts.insert(word, 1); }
```

All three are fine. Nothing leaves early, so the closure costs nothing
here. In each, the map is free again in the "missing" branch.

## 4. A result with an error

```rust
// Rust
let text = std::str::from_utf8(bytes)?;
parse(text)
```

```
// A: closure
str::from_utf8(bytes, |text| parse(text))?          // Result<R, Utf8Error>; `?` cannot be used inside
```

```
// B: check, then access
utf8_check(bytes)?;                                 // Result<(), Utf8Error>; success gives @(utf8(bytes))
let text = &str::from(bytes);                       // needs that fact; cannot fail
parse(text)
```

```
// C: place or else
let text = &str::from_utf8(bytes)?;                 // fn from_utf8(b: &[u8]) -> &str else Utf8Error
parse(text)
```

B is the natural form in a language with proofs: validation is a function
whose success is a fact, and the conversion is then unconditional. The
check and the use are separate, so one check serves many uses.

## 5. Text after a prefix

```rust
// Rust
if let Some(rest) = line.strip_prefix("GET ") { route(rest) } else { reject() }
```

```
// A: closure
line.strip_prefix("GET ", |rest| route(rest)).unwrap_or_else(|| reject())
```

```
// B: check, then access
if line.starts_with("GET ") { route(&line[4..]) } else { reject() }
```

```
// C: place or else
if let rest = &line.strip_prefix("GET ") { route(rest) } else { reject() }
```

`starts_with` gives the fact that position 4 is a character boundary, so
the slice in B needs no `assert`. The `4` repeats the literal's length; a
library form that returns the offset avoids that.

## 6. Going through a collection, stopping early

```rust
// Rust
for user in &users { if user.expired() { return Err(Error::Expired(user.id)); } }
```

```
// A: closure
users.each(|user| { if user.expired() { /* cannot return from the function here */ } });
```

```
// B: walk by handle
let mut at = users.first_slot();                    // Option<Slot>
while let Some(slot) = at {
    let user = &users[slot];
    if user.expired() { return Err(Error::Expired(user.id)); }
    at = users.next_slot(slot);
}
```

```
// C: place or else
// No form. An iterator that hands out `?&T` would have to hold a borrow of the collection.
```

Only B iterates by reference with ordinary control flow, and it is verbose.
But it is a fixed pattern, so it can be what `for x in &xs` means:

```
interface Walk {
    type Slot: Copy;
    type Item;
    fn first_slot(&self) -> Option<Slot>;
    fn next_slot(&self, s: Slot) -> Option<Slot>;
    fn at(&self, s: Slot) -> &Item;
}

for user in &users { if user.expired() { return Err(Error::Expired(user.id)); } }
```

The loop borrows the collection by `&` for its whole extent, so the facts
that keep each slot valid survive from one step to the next with nothing
written. This would answer the open question about `for x in &xs`.

## Findings

| | A: closure | B: check, then access | C: place or else |
|---|---|---|---|
| Language change | None | None | A result form, two spellings, three consuming forms |
| `return`, `break`, `?` in the "found" code | Not available | Ordinary | Ordinary |
| Facts about the place | An extra closure argument | From the check, as any fact | From the result's contract |
| Lines against Rust | More when leaving early; equal otherwise | One more in cases 2 and 4; fewer in case 1 | Equal |
| Cost at run time | None | None where the handle makes access direct; a repeated test if a library offers only a predicate | None |
| Iteration by reference | Without early exit | Yes, and can back `for x in &xs` | No |
| Reads like Rust | No | Partly | Yes |
| Risk of confusion | Low | Low | The result looks like a value and is not one |

1. **B covers every case with no language change.** It leans on what
   Proverb already does well: a check produces a fact, and the access that
   needs the fact cannot fail. Its cost is a second line where Rust has
   one, and the library work of giving each collection a handle type.
2. **A is the weakest where code leaves early**, which is the most common
   shape, and is fine for a short computation or an update in place.
3. **C is the closest to Rust and buys the least.** Everything it does, B
   does in at most one more line, and it does not reach iteration.
4. **Iteration needs handles whichever is chosen.**
5. **None of them stores a borrow.** A struct that keeps borrowed text or
   borrowed elements uses `Ref<k, T>` from the lifetime library.

A handle here is not a bare index. It is a `Copy` value whose validity is a
fact about one collection at one version. Using it needs no `assert`, and
using it after the collection changed is rejected. For a vector or a
string the handle is an offset; for a map it is a typed slot.

## Recommendation

Make B the convention of the standard library: a function that would
return `Option<&T>` in Rust returns a handle or a fact, and a second
accessor yields the place. Offer A beside it where a closure reads well
(`with_mut`, `each`). Do not add C. Define `for x in &xs` over a handle
interface.

## Not done

- How a map's slot stays valid, and what its validity fact says, is not
  written.
- `Walk` for a collection whose handles are not `Copy` values is not
  considered.
- Whether `utf8_check(bytes)?` leaves its fact in scope after `?` relies on
  `ops.try.fact` and is not checked against that rule's wording.
