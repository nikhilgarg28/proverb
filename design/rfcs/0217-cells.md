# RFC 0217: Cells, values that change behind `&`

- **Status:** accepted
- **Issue:** issues/cells.md
- **Supersedes:** none

## Summary

This RFC adds one type that the compiler knows, `PrimitiveCell<T>`. It has the place that `UnsafeCell<T>` has in Rust: the
bytes in it may change while the value around it is lent with `&`. Unlike in Rust, using it takes no `unsafe`. It takes
a *right*, a value without bytes that names the cell, and proofs check that nobody uses the cell without it.

On top of it std gets the types that a Rust programmer expects, stored in place and with no heap block of their own:

| Type | In Rust | Who may use it through `&` | Gives |
|---|---|---|---|
| `PrimitiveCell<T>` | `UnsafeCell<T>` | whoever has its right | a place |
| `Cell<T>` | the same | code on one thread | copies and swaps of the whole value |
| `LocalMutex<T>` | none | the fibers of one thread | a reference inside a block, nothing counted |
| `Atomic<T>` | `AtomicU64`, `AtomicPtr`, .. | every thread | atomic steps |
| `Mutex<T>` | the same | every thread | a reference while the lock is held |
| `Once<T>`, `Lazy<T>` | `OnceLock`, `LazyLock` | every thread | a value that is set once |

It changes accepted decisions. RFC 0134 says that nothing changes behind `&` and that no type is an exception, and it
keeps each `Atomic` and `Mutex` in a heap block for that reason. Here `&` promises that everything *outside the cells*
stays the same, and that everything a proof can say about the value stays true.

**State of this draft.** It is to be read and commented on. A fresh reader has reviewed the first version, found the
idea sound and eight places where the text was too weak or said too little. A second reading found three more, and a
third one five, two of which allowed a data race. A fourth checked those repairs and asked for two changes to what a
load and a store may do. This version has them all. It has no `RefCell`, which is left for later. Four small Lean models
are proved, and a skip list with stand-ins for the trusted parts has run (see *What has been tried*). A `Mutex` made of
two cells has run on three backends.

## Motivation

A node of LevelDB's skip list is one block with a key that never changes and links that do, while other threads read:

```proverb
struct Node<k: Lifetime> {
    key: u64,
    next: Atomic<Option<Ref<k, Node<k>>>>,
}
```

Under RFC 0134 an `Atomic<T>` is a handle to a heap block, so each link of this struct is a block of its own. In a C
test, lookups took 2.1 to 2.8 times as long that way. The same rule has other costs:

- A struct that C or C++ shares with us often has atomics and locks as plain fields. We cannot declare its layout.
- `Atomic::new` and `Mutex::new` can fail, need `&Heap`, and don't work where there is no heap.
- `Arc<Mutex<T>>` is two blocks.
- A lazily computed field, such as a hash, needs a block of its own to be set through `&self`.

A special type for nodes would solve the first case and none of the others.

## Design

### A cell and its right

```proverb
use std::cell::{CellId, PrimitiveCell, Right};

let (c, mut right) = PrimitiveCell::new(5u32);   // right: Right<id, u32>, which has no bytes
let a = c.get(&right);                           // a place, as with `&c`
c.get_mut(&mut right) = 6;                       // `c` itself is only lent with `&`
```

```proverb
impl<T: ?Discard> PrimitiveCell<T> {
    logic fn id(self) -> CellId;                              // all that proofs see of it
    fn new(v: T) -> (c: PrimitiveCell<T>, r: Right<i, T>) ..; // `i` is c.id(), and r.value is v
    fn get<i: CellId>(&self, r: &Right<i, T>) -> &T           needs(@(self.id() === i));
    fn get_mut<i: CellId>(&self, r: &mut Right<i, T>) -> &mut T needs(@(self.id() === i));
    fn into_inner(self) -> T;
}
```

**Why a cell has an id.** If proofs saw nothing at all of a cell, any two `PrimitiveCell<u32>` would be equal to them. The
right to one would then pass for the right to the other: lock `a`, and use its right to write what `b` guards. So a cell
has an id, a logical value of which nothing is known except that no other cell has the same one. It has no bytes.
"No other cell" takes care: in `f(&c, &c)` both parameters are the same cell. That two ids differ follows only for two
cells of which one has each by value or with `&mut`.

**A cell is never copied.** Two cells with one id would both open with one right. `Copy` is refused, and the
memory model may not count a stored cell as copyable either, although a `PrimitiveCell<u32>` holds nothing linear.
Today one word, *copyable*, stands for "may be copied" and for "may be overwritten or lost". A cell is only the second,
and so are the rights below, so the model needs two words.

**Nor is it seen as bytes.** Someone with `&mut c` could otherwise write the bytes without the right, and `right.value` would
then be wrong. `into_inner` and `new` are the ways out of a cell and into one.

**The id is no address.** It stays the same when the struct around the cell moves. So a cell can be in a local, a field, a
`Vec` or a static. What `get` and `get_mut` give keeps the cell itself borrowed, so nothing moves while someone uses it.

**The right tells the content.** `right.value` is the snapshot of what is in the cell. A proof about the content is made
with the right in hand, never from the cell alone.

**The cell owns its content.** The right only says who may use it. So a struct with a cell holds a `T` as one with a
plain field does: the cell is linear if `T` is, it is dropped by dropping the `T`, and a right can be dropped at any time.
Whoever has the cell by value has nobody beside them who could use it, so `into_inner` needs no right.

### Four ways to hold a right

A type that is used through `&` can't just keep a `Right` in a field. From `&self` it would only get a `&Right`, which can
read but not write. And a `&Right` promises that the content stays the same. So a right can be given away to a
*protocol*, which is a rule that says what may be done with the cell and by whom:

| Held as | Allows through `&` | Known of the content |
|---|---|---|
| `Right<i, T>` | plain reads with `&`, plain writes with `&mut` | all of it |
| `AtomicRight<i, P>` | atomic steps, from any thread | what `P` says |
| `LocalRight<i, P>` | plain steps, on one thread | what `P` says |
| `FrozenRight<i, T>`, which is `Copy` | plain reads, from any thread, forever | all of it |

```proverb
pub trait Protocol<T> {
    type Deposit: ?Send;                                      // what may lie with a value, has no bytes
    type Shown: Copy;                                         // what a load may bring back of it, has no bytes
    logic fn brings(v: Snap<T>, d: Self::Deposit) -> Prop;    // which deposit goes with which value
    fn show(d: &Self::Deposit) -> Self::Shown;                // erased
    ..                                                        // the proofs of `mach.atomic.step`
}
```

A protocol says which values may be there and what lies with each of them, as a Corp does for a location in
`mach.atomic.step`. `Free` allows every value and leaves nothing with it. Five rules keep this sound:

- While others may make steps on a cell, nobody has its `Right`, because giving it to the protocol uses it up. So a protocol
  can hand out rights to other cells, as a lock does, and never to its own.
- A deposit is moved, not copied. A step that reads and writes takes out the old one and puts in a new one. A load only
  looks. It brings back what the protocol shows of the deposit, which is `Copy`: nothing for a lock, so loading "free"
  gives no right. That isn't up to the caller, since a load may see an older write whose deposit somebody has taken
  since.
- The value at the cell has limits of its own. `load` needs `T: Copy`, `store` a `T` for which being dropped does
  nothing, and links need orders that acquire and release. These hold for every step with a claim, not only for std's
  `Atomic`.
- `AtomicRight<i, P>` has `Send` only if the deposit has. Otherwise a `LocalRight` left at a word would reach another thread.
- A deposit holds nothing that must be ended, because a cell and its claims can be dropped at any time. A lock doesn't
  need that: the value belongs to its cell, and only the right to it, which may be dropped, lies at the word. `Arc` does
  need it, and stays with a claim to its heap block.

Whoever has the claim by value can turn it back into the `Right`, and gets the deposit too. With only `&mut` of the
claim that would be wrong: the claim would still be there after the loan, beside a `Right` to the same cell. For
`Atomic::get_mut` and `Cell::get_mut` there is a smaller step. Under `Free`, `&mut` of the cell and of the claim lend
the content as a place, and give no right.

An atomic step needs a place that is aligned to its size. On 32-bit x86 a `u64` has an alignment of 4. So an `AtomicRight` is
only made for a type whose alignment is its size, and `Atomic<T>` puts its `T` in a wrapper that is aligned that way.

A `FrozenRight` is for a value that is set once and then read by many. It is made from a `Right`, which it uses up, and
nothing turns it back. So what it says of the content stays true, and it can be copied freely.

A step with a `LocalRight` is the same as an atomic one, but made of plain instructions. Nothing else runs on the thread
between its read and its write, since it calls no code. A `LocalRight` lacks `Send`, and so does every type that has one.

These two rights already exist in another form. They are the claims of RFC 0134 with a heap address where the id is now.

### `Atomic<T>`

```proverb
pub struct Atomic<T: Atom> { cell: PrimitiveCell<Aligned<T>>, i: CellId, is: @(cell.id() === i), right: AtomicRight<i, Free> }

static NEXT: Atomic<u64> = 0;
let id = NEXT.fetch_add(1, Relaxed);
```

`Atomic::new(v)` gives an `Atomic<T>`: no `Result`, no `&Heap`. The methods and orders are those of RFC 0134, and
`into_inner(self)` and `get_mut(&mut self)` are those of Rust.

`T: Atom` holds of integers, of `bool`, of *pointer-like* types and of an `Option` of one. Pointer-like are `Ptr`, `Ref` and
`Static`, and a struct with one pointer-like field and nothing else that has bytes. The target needs an atomic step for the
size, as today. Rust has one type for each case instead. Two bounds go beyond Rust, because here `T` can carry rights. They
belong to the steps themselves, so they also hold for a protocol of one's own:

- `load` needs `T: Copy`. `store` needs a `T` for which being dropped does nothing, since it overwrites one that nobody
  sees. `swap` needs neither.
- If `T` isn't a plain number, `load` and `swap` need an order that acquires, and `store` and `swap` one that releases.
  Otherwise a thread could follow a `Ref` to a node whose key it can't see yet, which is a data race. So
  `next.load(Relaxed)` of a link is an error in the types of the call. LevelDB's writer uses relaxed loads of links it
  wrote itself. On x86-64 the stronger load is the same instruction, on ARM it is one that costs a little more.

`compare_exchange` compares bytes. It is there for integers, `bool` and pointers. Two pointers with equal bytes can still
differ to a proof, so on success it gives back the `expected` that it was called with, as today's does.

### `Cell<T>`

```proverb
let hits = Cell::new(0u32);
hits.set(hits.get().wrapping_add(1));
let old = hits.replace(7);
```

The same as in Rust: `get` for a `Copy` type, `set`, `replace`, `take`, `swap`, `into_inner`, `get_mut`, and never a
reference to the inside. No permission is needed, so `set` is there only for a `T` whose `drop` needs none. For others there
is `replace`. `swap` works on two cells at once and is a step of its own, which does nothing when both are the same cell.

One thing differs. Rust's `Cell` can move to another thread but not be shared between threads (`Send`, not `Sync`). We have
no `Sync`: a type that may be sent may also be lent to other threads. So `Cell<T>` lacks `Send`, and a struct with one
stays on its thread. To move the value, take it out with `into_inner`. A counter or a cache in a struct that does travel is
an `Atomic` or a `Mutex`.

### `LocalMutex<T>`, and no `RefCell` yet

`LocalMutex<T>` stays as RFC 0150 has it, for data that the fibers of one thread share. Its block holds the fiber's
`&mut Suspend`, so nothing in it can wait or open a second one, and nothing is counted. What changes is that it is stored
in place. For data that a task keeps while it waits, there is `Mutex` with `acquire()`.

This RFC has no `RefCell`. Rust's version counts borrows when the program runs and panics when two clash. A version that is
checked when compiled was designed and tried, and is left for later. It needs nothing from this RFC that isn't here, so it
can be added on its own. The design, the trials and what they showed are in [issues/refcell.md](../../issues/refcell.md).

### `Mutex<T>`

```proverb
pub struct Mutex<T: ?Discard> {
    word: PrimitiveCell<u32>,     // free, taken, or taken with others asleep
    value: PrimitiveCell<T>,
    ..                            // the ids, and AtomicRight<word's, LockOf<value's, T>>
}
```

While the word says "free", the right to `value` lies there. `lock` takes it along with the step that writes "taken", and
unlocking puts it back. The word can't be an `Atomic<u32>`: anyone may store any number into one of those, and "free" with
the lock held would give the right out twice.

`Mutex::new(v)` gives a `Mutex<T>`. `lock`, `try_lock`, `lock_when`, guards and lock order stay as they are in RFC 0134. A
`Mutex` can now be a local that joined threads borrow, a field, or the value of an `Arc`, which is then one block:

```proverb
fn total(parts: &[Part]) -> u64 needs(&Spawn, &mut Suspend, &Abort) {
    let sum = Mutex::new(0u64);            // on this stack
    // .. threads that are joined below borrow `sum`
    sum.into_inner()
}
```

`Mutex<T>` holds a `T` in the ordinary sense, so it needs no `Drop` of its own and no proof of what it leads to.

`get_mut(&mut self)` gives a `&mut T` without locking, as in Rust. That nobody holds the lock then is true, because a holder
keeps the `Mutex` borrowed. The protocol can't know it, so `get_mut` is trusted.

### `Arc<T>`, `Rc<T>`, `Once<T>`, `Lazy<T>` and channels

`Arc` and `Rc` stay as they are. Sharing a block by count is what they are for, and nobody has a `&` to the count, so it
needs no cell. The last owner also gets something that must be ended, the block, which a cell's protocol can't keep.
A channel keeps its block.

`Once` and `Lazy` are stored in place. The right to the value lies at the word while the word says "empty". Whoever
changes it to "running" takes the right out, sets the value, freezes the right, and leaves the `FrozenRight` there with
"set". Every
`get` that loads "set" with `Acquire` is shown a copy, and reads the value with it.

`RwLock` is not covered. Its word counts readers who each need a part of the right, and a deposit can't say that. It keeps a
block of its own until there is a claim that can be divided.

### Statics

`static NEXT: Atomic<u64> = 0;` stays as it is written, with the starting value after `=`, because nothing runs when the
program is compiled. What changes is below: the static *is* an `Atomic<u64>` in writable memory and no longer a place that
a handle leads to. So `NAME` is an ordinary place that can only be lent with `&`, and `Global` loses `Storage` and `at`.

### A row of links whose length is known at run time

A fixed number of links needs nothing new: `next: [Atomic<Option<Ref<k, Node<k>>>>; 4]`. LevelDB gives each node a height
of its own, and keeps only that many links. That takes a struct with a tail whose length is known at run time, reached by a
pointer of one word, and a rule by which a node with five links may be used as one with three. The trial has both as
stand-ins. This RFC leaves them out, since they are about sizes and not about cells. They get an RFC of their own, and the
skip list needs both RFCs.

### What `&` still promises

- Every byte of `x` outside its cells stays the same while `x` is lent with `&`.
- Every fact about `x` stays true, because the snapshot of a cell is its id, which doesn't change.
- For a type without a cell nothing changes at all, and whether a type has one shows in its declaration.

Rust must also keep a `Cell<&'a T>` from being used as a `Cell<&'b T>` with a shorter `'b`. We need no such rule, since
a lifetime is an index of the type and never gets shorter. A conversion that shortens one, if it is ever added, has to
skip cells.

What is lost: `a === b` for two structs with cells says that the ids are equal, and nothing of the contents. So two
different `Atomic`s are never equal to a proof, and a contract about a content has to name a right.

### What changes elsewhere

A type *holds a cell* if it is a `PrimitiveCell`, or a part of it holds one: a field, a payload, a component or an
element. What a pointer, a `Ref`, a `Box` or a `Vec` leads to is not a part. Nobody can tell this of the hidden type of
a trait value, so it counts as holding one. A call through `&Any<..>` then loses what LLVM gains from `readonly`.

| Where | Today | With this RFC |
|---|---|---|
| `values.modes.meaning` | It can't be observed whether `&` passes a pointer or a copy | For a type that holds a cell, `&` is always the place itself |
| `types.borrow.still` (0134) | No byte changes behind `&`, and no type is an exception | Cells are the exception |
| `types.logical.snapshot` | A struct's snapshot has all its fields' | That of a cell is its id |
| `types.class.copy` | All fields must be `Copy` | The same. A cell never is |
| Derived `==`, `Hash`, `Clone` | From the fields | The same. Cells implement none of them, so the derive is an error |
| `types.class.send` (0134) | "Nothing changes behind `&`" is the reason why there is no `Sync` | The reason is now that a cell's content is only reached by a right, and rights follow `corp.apart` |
| `mach.model`, `foundation::typed::copyable`, `corp.owns` | One word for what may be copied and what may be lost | Two. A cell may be lost if its content may, its right and claims always, and none of them is ever copied |
| `types.logical.held` | Has no case for a cell | A cell holds what its content holds |
| `mach.type` (0166) | Lists the built-in forms | One more, `PrimitiveCell<T>`, with the argument `T` |
| `corp.apart` (0134) | Two stakes at a location in a block that is born and not retired | The same law for two parts of the claim to an id. An id isn't retired. The loan of the cell keeps its bytes |
| `mach.atomic.step` (0134) | A deposit is a stake, and may own something if another stake owns the location | At an id it is a value of the type `P::Deposit`, which a step moves, and it owns nothing |
| `corp.send` (0134) | A Corp vouches for what its claims lead to | An `AtomicRight` has `Send` where the content and the deposit have |
| `mach.atomic` | A step is on an integer, a `bool` or a `Ptr<T>` | On any `T: Atom` |
| `static.shared` (0134) | A static is a handle to its storage | A static is the value |
| `std.sync.own` (0134) | `Mutex` and `Atomic` take memory, and may fail | They are stored in place |
| `types.owner` (0134) | `Mutex<T>` is an *open* claim to a `T` | A part inside a cell is *open*. The check for circles stays |
| `fiber.local` (0150) | `LocalMutex` is made with a claim to memory | It is made with a cell. Its use stays the same |
| `layout.spare` (0212) | A struct has the spare values of a field | A cell has none, whatever it holds. Otherwise reading the variant of an `Option` around it would read bytes that another thread may be writing |
| Constants (0138), literal types | | A type that holds a cell can't be the type of a constant or a const parameter |
| Transmute and byte views (0111, not accepted yet) | | A type that holds a cell has none of the byte classes, by value, with `&` or with `&mut` |
| Trait values (0012) | | The hidden type counts as holding a cell |
| `foreign.borrow` (0115) | A C function doesn't write through `&` | It may use what lies in a cell as a right in its declaration allows, also with `&mut`. `_Atomic int` in a header matches `Atomic<i32>` |
| Memory operands in asm (0142) | `&x` is read-only | An operand for a cell takes the right for what it does |

In the compiler:

- `&T` for a `T` that holds a cell is passed as an address, however small `T` is (RFC 0129 passes small values in
  registers).
- LLVM is told `noalias`, `readonly` and `dereferenceable` of a `&` only where `T` holds no cell. The last one matters too:
  the last owner of an `Arc` may free the block right after another one's step on the count.
- No backend may keep a value that it loaded from a cell and use it again later, or load from a cell where the program
  doesn't.
- Whether a type holds a cell is worked out once for each instantiation, like `Send`.

Rust learned each of these the hard way, so each gets a test that fails if it is left out.

## Rules

The proposed text is in [spec/217-proposed-cells.md](../../spec/217-proposed-cells.md). The examples
are on paper, since nothing of this is built.

| Rule | Examples |
|---|---|
| `cell.primitive` | `litmus-packages/cells/cell-without-a-right.reject.json`, `litmus-packages/cells/copy-of-a-struct-with-a-cell.reject.json`, `litmus-packages/cells/write-through-a-shared-loan.accept.json` |
| `cell.id` | `litmus-packages/cells/cell-that-moves.accept.json`, `litmus-packages/cells/content-from-the-cell-alone.reject.json`, `litmus-packages/cells/right-of-another-cell.reject.json`, `litmus-packages/cells/static-array-of-atomics.accept.json`, `litmus-packages/cells/two-loans-of-one-cell.reject.json` |
| `cell.right` | `litmus-packages/cells/cell-without-a-right.reject.json`, `litmus-packages/cells/mutex-moved-while-locked.reject.json`, `litmus-packages/cells/right-of-another-cell.reject.json`, `litmus-packages/cells/write-through-a-shared-loan.accept.json`, `litmus-packages/cells/write-with-a-shared-right.reject.json` |
| `cell.right.shared` | `litmus-packages/cells/atomic-field.accept.json`, `litmus-packages/cells/cell-counts.accept.json`, `litmus-packages/cells/cell-in-two-threads.reject.json`, `litmus-packages/cells/claim-back-from-a-loan.reject.json`, `litmus-packages/cells/claim-given-back.accept.json`, `litmus-packages/cells/deposit-that-stays-on-its-thread.reject.json`, `litmus-packages/cells/get-mut-of-an-atomic.accept.json`, `litmus-packages/cells/right-after-giving-it-away.reject.json` |
| `cell.right.step` | `litmus-packages/cells/content-after-a-relaxed-load.reject.json`, `litmus-packages/cells/load-of-a-free-lock.reject.json`, `litmus-packages/cells/load-of-what-is-not-copy.reject.json`, `litmus-packages/cells/local-word-that-shares-a-value.accept.json`, `litmus-packages/cells/relaxed-load-of-a-link.reject.json` |
| `cell.right.frozen` | `litmus-packages/cells/frozen-value-read-by-many.accept.json`, `litmus-packages/cells/local-word-that-shares-a-value.accept.json`, `litmus-packages/cells/write-after-freezing.reject.json` |
| `cell.holds` | `litmus-packages/cells/content-from-the-cell-alone.reject.json`, `litmus-packages/cells/field-beside-a-cell.accept.json`, `litmus-packages/cells/insert-behind-a-node.accept.json`, `litmus-packages/cells/write-through-a-shared-loan.accept.json` |
| `cell.bytes` | `litmus-packages/cells/bytes-of-a-cell-behind-mut.reject.json`, `litmus-packages/cells/cell-turned-into-its-bytes.reject.json`, `litmus-packages/cells/constant-with-a-cell.reject.json`, `litmus-packages/cells/static-array-of-atomics.accept.json`, `litmus-packages/cells/static-with-a-cell.accept.json` |
| `std.cell.atomic` | `litmus-packages/cells/atomic-field.accept.json`, `litmus-packages/cells/get-mut-of-an-atomic.accept.json`, `litmus-packages/cells/insert-behind-a-node.accept.json`, `litmus-packages/cells/relaxed-load-of-a-link.reject.json` |
| `std.cell.local` | `litmus-packages/cells/cell-counts.accept.json`, `litmus-packages/cells/cell-in-two-threads.reject.json` |
| `types.borrow.still` | `litmus-packages/cells/field-beside-a-cell.accept.json`, `litmus-packages/cells/content-from-the-cell-alone.reject.json` |
| `std.cell.lock` | `litmus-packages/cells/mutex-moved-while-locked.reject.json`, `litmus-packages/cells/mutex-on-the-stack.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One type known to the compiler. A public type that gets a cell loses `Copy` and may lose `Send`, which an interface shows |
| Contracts, logic and proofs | A cell is its id. Facts about a content need a right. No generic code needs a new bound |
| Ownership and permissions | The cell owns the content, the right allows its use |
| Erasure and runtime behavior | Ids and rights have no bytes. `PrimitiveCell<T>` has the size and alignment of `T`, `Atomic<T>` is aligned to its size |
| Modules, compilation and caching | One more property of a type for each instantiation |
| C interoperability | Structs with atomics or locks as fields can be declared |
| Diagnostics | "`Stats` holds a cell, in `hits`, so it can't be `Copy`" |
| Trust model and Lean model | See below |

**Trusted by this RFC:** the operations of `PrimitiveCell`; that a new cell's id is new; the atomic steps, as today; the
swap of two `Cell`s; `Mutex::get_mut`; and that a step with a `LocalRight` is not interrupted by other code of the
thread that has the same cell. A signal handler could interrupt it, but reaches a cell only through a static, and what a
static holds has `Send`.

**No longer trusted or proved:** the block of each `Atomic` and `Mutex`, its size, alignment and end.

**What has been tried:**

- Lean, `CellRights.lean`: what may be held at the same time never allows a data race, for cells of any size and for cells
  inside a cell's content. Without ids this fails.
- Lean, `CellFrozen.lean`: a `FrozenRight` may be made while others have whatever they may have, may be copied, and can
  never be there beside a `Right` or a claim. Turning back a whole claim is sound by value and not from a loan.
- Lean, `CellLock.lean`: `lock` and `unlock` hand the right over soundly, and the right to one cell doesn't free another's
  lock.
- Lean, `CellCount.lean`: a count as a cell beside its value also works for an `Arc`. With a rule that lets anyone store, it
  fails. This draft leaves `Arc` as it is all the same, since the model says nothing of how the last owner gets the block.
- A skip list with its links inside an ordinary struct ran correctly on the C, Cranelift and LLVM backends, on one thread.
  With LLVM, lookups and scans took about as long as LevelDB's layout in C, inserts about 10% longer. It uses relaxed
  loads in some places, which this RFC refuses.
- A `Mutex` with its word and its value inside the struct ran correctly on the three backends: moved between two uses,
  lent twice at once, and locked by four threads. It reuses the proofs of the present lock, with stand-ins for the
  cells' id and first rights. With LLVM, 50 million locks took 0.72 s against 0.68 s for the one in a heap block, and
  four threads with 2 million each 0.36 s against 0.30 s. Each is one run on a busy machine, so they show no more than
  that neither is far off.
- A cell type whose snapshot has only an id, in the core and the backends. A proof learned the content through the right
  and followed a write through another `&` to the same cell. Refused were using the right of another cell, claiming that
  a value read before a write is still there after it, and a claim about the content that the right doesn't make.
- A `Mutex` made of two such cells gave the right results too: moved, lent twice at once, and locked by four threads, on
  the C, Cranelift and LLVM backends. With LLVM it was as fast as the one in a heap block, within what the machine
  varies: 0.72 s against 0.73 s on one thread, and 0.44 to 0.46 s for both with four threads.
- Both programs compiled with `readonly` on `&`, as for other types, gave wrong results in a release build. In the first
  of them the right result was proven, so leaving out that mark is part of what has to be trusted.
- `Copy` for a struct with a cell or a `Mutex` in it, `==` on either, and a constant of a `Mutex` type were refused.

Stand-ins in that trial: that a cell lies where its right says, and the claims to the lock's word, which this RFC makes
from the word's right. Its cells can't be dropped yet, only taken apart. Not tried: transmute and byte views, which have
no accepted rule yet.

The one spare value that is built today is null, for `Option<Ptr<T>>`. Without a rule for cells, the trial compiler stored
an `Option<PrimitiveCell<Ptr<T>>>` in 8 bytes, with its tag in the content of the cell. With the rule it takes 16 bytes, in
shared and in specialized code, and gave the right results on the three backends. The other spare values of RFC 0212
aren't built yet.

These are models of the rules, not proofs about the compiler, and they don't cover the C++ memory model's weak orders.

## Alternatives

- **Keep RFC 0134 and add a special node type.** `&x` keeps its simple meaning. It solves the skip list, but not C layouts,
  locks without a heap, or the next data structure.
- **Rights per field, without a cell type.** One could borrow only some fields of a struct with `&`, and share the others by
  other rights. Underneath it is the same thing. But every function that takes `&Node` would have to say which fields it
  means.
- **A cell with an empty snapshot and no id.** Unsound, as shown above.
- **`Cell<t, T>` with the thread in its type, and `&Current<t>` for each use.** Such a cell could have `Send`. But every
  struct with one would have the parameter `t`, and a cell that did move to another thread could only be taken apart there.
- **A `Sync` class as in Rust.** Then `Cell` could be sent but not shared. It would add a second class to every generic
  signature that shares something, for the sake of a few types.
- **`UnsafeCell` as the name.** Rust programmers would know it, but nothing about it is unsafe here.

## Prior art

- **Rust:** `UnsafeCell`, and `Cell`, `RefCell`, `Mutex` and atomics on top of it. The compiler tracks which types contain
  one (`Freeze`), turns off `readonly`, `noalias` and spare values for them, and refuses them in some constants.
- **Verus:** `PCell<T>` with a separate `PointsTo` permission that names the cell's id. It is the closest relative of
  `PrimitiveCell`. Its atomics keep a permission by an invariant, as our protocols do.
- **GhostCell** (Yanovski and others, 2021) and the crate `qcell`: one token without bytes for a group of cells. It is the
  model for the `RefCell` that is left for later.
- **RustBelt** (Jung and others, 2018): proves types with interior mutability sound by giving each its own rule for sharing.

## Unresolved questions

None that has to be settled before the RFC is accepted. The two choices that were open are decided:
[a `Cell` stays on its thread](../decisions/cell-stays-on-its-thread.md), and
[a link is not loaded with `Relaxed`](../decisions/links-are-not-loaded-relaxed.md).

Left for the build: tests for transmute and byte views once RFC 0111 has rules, and for the other spare values once
RFC 0212 is built.

The build: the cell and its rights in the Lean model, the core and the backends; `Atomic` and `Cell`; `Mutex` in its new
form, before the present one is merged; statics; the rest.
