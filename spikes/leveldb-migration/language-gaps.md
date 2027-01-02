# LevelDB language gaps on Proverb main

The compiler and standard library are from `b0113a652a`. The Linux verification snapshot was based on draft PR #1380 at `2cf24b0c78` and added only the temporary probes. [Verification run](https://github.com/nikhilgarg28/proverb/actions/runs/53264242770)

Run each Proverb probe separately with `proverb check <file>`. For a probe with `main`, use `proverb run <file> --backend c` to reach code generation.

## Constant tables work

This checked, built, and exited with 5.

```proverb
static TABLE: [u32; 4] = [2, 3, 5, 7];
fn main() -> u32 { TABLE[2] }
```

## Byte literals work as slices. Text still has no byte conversion.

This checked, built, and exited with 0.

```proverb
fn main() -> u32 {
    let log: Static<[u8]> = b"LOG";
    if log[0] == 76 { 0 } else { 1 }
}
```

Using `static LOG: [u8; 3] = b"LOG";` gives P0200 because the literal has slice type `[u8]`. Conversion from a run-time string still gives P0203.

```proverb
fn bytes(s: &str) -> &[u8] { s.as_bytes() }
```

## An if can return a borrow. A local if value still cannot hold one.

This checked.

```proverb
fn tail(c: bool, s: &[u8]) -> &[u8] {
    if c && s.len() >= 1 { &s[1..] } else { &s }
}
```

Binding the result of the same conditional gives P0211 on both branches.

```proverb
fn len(c: bool, s: &[u8]) -> usize {
    let tail = if c && s.len() >= 1 { &s[1..] } else { &s };
    tail.len()
}
```

## Unsigned checked multiplication works. Checked addition still has a pending body.

The port parses into `u64`. The addition probe checks but fails to build with P0300. The multiply probe built and exited with 0, testing both representable and overflowing results. The signed multiply declaration still has a placeholder in the source. Separate drafts supply both bodies. [Primitive template](https://github.com/nikhilgarg28/proverb/blob/b0113a652ac83cf8e0c95b5750f149f9c5998198/std/prim.template) [`u64::checked_add` draft](https://github.com/nikhilgarg28/proverb/pull/1395) [Signed `checked_mul` draft](https://github.com/nikhilgarg28/proverb/pull/1401)

```proverb
fn main() -> u32 {
    match 2u64.checked_add(3u64) {
        Some(5) => 0,
        _ => 1,
    }
}
```

```proverb
fn main() -> u32 {
    match (2u64.checked_mul(3u64), 0xffffffffffffffffu64.checked_mul(2u64)) {
        (Some(6), None) => 0,
        _ => 1,
    }
}
```

## C exports can borrow permissions. C callers still cannot supply proofs.

The permission control checked. The proof precondition gave P0221. [Foreign boundary rules](https://github.com/nikhilgarg28/proverb/blob/b0113a652ac83cf8e0c95b5750f149f9c5998198/spec/115-proposed-foreign-boundary.md#rights)

```proverb
pub extern fn count(s: &[u8]) -> usize needs(&Abort) { s.len() }
```

```proverb
pub extern fn first(s: &[u8]) -> u8 needs(@(s.len() > 0)) { s[0] }
```

## C++ namespace collisions remain

The LevelDB build emitted the Proverb C header successfully. The following C++ consumer of the actual port header failed syntax checking because `BlockBuilder` was ambiguous. Qualifying it as `::BlockBuilder` or `leveldb::BlockBuilder` passed. The syntax-only check used a forward declaration of `leveldb::Slice` to avoid compiling the rest of LevelDB.

```cpp
#include "table/block_builder.h"
using namespace leveldb;
BlockBuilder* builder;
```

The separate loose-file `Entry` probe checked as Proverb. Its attempt to emit a library header gave P0903 because no package library target was selected. The collision above uses the port's actual header.

## Vector length facts

The mixed-field regression from PR 1107 checks on main. It derives a bound
stated with `length(model!(v))` from a runtime `v.len()` check even when an
element field has its own model. [Regression program](https://github.com/nikhilgarg28/proverb/blob/92f9f2b0a3d3138e8f05e0862a60cebeeb05929a/compiler/crates/driver/tests/element-model-of-mixed-fields.prvb)

The old logical-length gap also has a positive control. The bound from
`v.len()` in this contract proves the runtime indexing operation.

```proverb
use std::alloc::Malloc;
use std::vec::Vec;
fn at(v: &Vec<u32, Malloc>, i: usize) -> u32 needs(@(i < v.len())) { v[i] }
```

## A linear vector drained through pop

The following checks on main at `2d7da28b3e`. The `Some(ticket)` binding
moves the payload out of the linear option. The `None` arm still knows
the vector is empty, so it can deinitialize it there.

```proverb
use std::alloc::Malloc;
use std::vec::Vec;

#[derive(!Discard)]
struct Ticket { value: u32 }

fn consume(ticket: Ticket) {
    let Ticket { value } = ticket;
}

fn drain(input: Vec<Ticket, Malloc>) {
    let mut pending = input;
    loop {
        match pending.pop() {
            Some(ticket) => consume(ticket),
            None => {
                pending.deinit();
                return;
            },
        }
    }
}
```

A `let Some(ticket) = pending.pop() else { pending.deinit(); return; };`
followed by `consume(ticket);` also checks. In the original probe,
`Some(Ticket { value: _ }) => {}` leaves the linear value unconsumed and
P0311 reports it when the empty arm exits. With `Some(ticket) =>
consume(ticket)`, replacing the empty arm with `None => break` and
moving `pending.deinit()` after the loop instead gives P0312 at the call.
The emptiness proof is unavailable there under `logic.facts.exits`,
which limits facts from calls to the block that established them.
[Drain probe run](https://github.com/nikhilgarg28/proverb/actions/runs/53277390899)

## C++ filling a Proverb vector

This import gives P0290 because only `std::vec` can declare a trusted change
to `Vec`. An opaque pointer does not give C++ access to the vector's private
length or allocation.

```proverb
use std::alloc::Malloc;
use std::vec::Vec;
import c "fill-vec.h" {
    trusted "fills the supplied vector"
    fn fill(v: &mut Vec<u8, Malloc>);
}
```

Follow-up probe results are from the [version-picking Linux job](https://github.com/nikhilgarg28/proverb/actions/runs/53270048114).

## Other blockers mentioned in the spike

### A loop can carry a fact out through its only break

This checked. It exercises the exit fact with a fixed slice rather than the moving index in the hash routine.

```proverb
fn head(s: &[u8], stop: bool) -> u8 {
    loop {
        if s.len() > 0 && stop { break; }
        if !stop || s.len() == 0 { return 0; }
    }
    s[0]
}
```

### An owned foreign handle can cross the boundary

This checked. The matching C header declares `struct handle;` and `void destroy(struct handle *h);`.

```proverb
use std::ffi::Foreign;
import c "handle.h" {
    pub trusted "can be used on any thread" struct handle;
    trusted "frees the owned handle"
    fn destroy(h: Foreign<handle>);
}
pub extern fn take(h: Foreign<handle>) { destroy(h); }
```

This follow-up probe checked. Removing its `needs` clause and thread
parameter gave P0221 because `Doc` lacks `Send`.

```proverb
use std::marker::OneThread;
use std::thread::{Current, ThreadId};

pub struct Doc { local: OneThread, count: u32 }
pub extern fn doc_parts<t: ThreadId>(d: &Doc) -> u32 needs(&Current<t>) { d.count }
```

### An opaque C++ Status still cannot cross by value

This gave P0263 and P0221. The C header forward-declares `struct status;`.

```proverb
import c "status.h" { pub trusted "an opaque C++ status" struct status; }
pub extern fn forward(s: status) -> status { s }
```

### A hand-written C import still cannot return a borrowed slice

This gave P0221. Proverb exports can return slices to C.

```proverb
import c "slice.h" {
    pub trusted "returns a view of the supplied bytes"
    fn bytes(input: &[u8]) -> &[u8];
}
```

### Primitive atomics work. Mutex, lock_when, and atomic reference links remain pending.

The primitive atomic load checked. Both lock probes gave P0103 at the missing `Mutex` import, and main has no `lock_when` declaration. The atomic-link probe gave P0300 for the unmet bounds on `Atomic`. Main already has threads and `Cell`.

```proverb
use std::sync::{Atomic, Relaxed};
fn read() -> u32 {
    let counter = Atomic::new(7u32);
    counter.load(Relaxed {})
}
```

```proverb
use std::sync::Mutex;
fn wrap(n: u32) -> Mutex<u32> { Mutex::new(n) }
```

```proverb
use std::lifetime::{Alive, Lifetime, Ref};
use std::sync::Mutex;
fn wait<k: Lifetime>(m: Ref<k, Mutex<bool>>) needs(&Alive<k>, &mut Suspend) {
    let w = m.lock_when(|v| *v);
    using w as guard {}
}
```

```proverb
use std::lifetime::{Lifetime, Ref};
use std::sync::Atomic;
struct Node<k: Lifetime> { next: Atomic<Option<Ref<k, Node<k>>>> }
```
