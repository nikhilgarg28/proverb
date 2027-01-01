# A `RefCell` whose borrows are checked when compiled

- **Kind:** decision
- **Status:** later
- **Blocks:** nothing known. Data that several places lead to and change can use `LocalMutex`, `Mutex` or indexes
- **Rules:** `fiber.local`, `std.cell.local`

## Question

Does std get a `RefCell`, and in which form? [RFC 0217](../design/rfcs/0217-cells.md) adds `Cell`, `Atomic` and `Mutex`
without it. Rust's `RefCell` counts borrows when the program runs and panics when two clash. The aim here was a version
where a clash is a compile error.

There are two uses, and they need different tools:

1. **Tasks of one thread that share data.** Which task runs next isn't known when the program is compiled, so the others have
   to be kept out while it runs. `LocalMutex` does that where nothing waits inside, and `Mutex` with `acquire()` where a task
   keeps the data while it waits. `RefCell` adds nothing here.
2. **A structure whose nodes are reached by several ways,** such as a graph of nodes that hold a `Ref` to each other. This is
   the use for a `RefCell`, also in code with one thread and no tasks.

**Recommendation:** wait for a program that needs it. If one comes, take the group form below.

## The group form

Each `RefCell` belongs to a *group*, and a borrow needs the group's key, a permission without bytes. It is the idea of
GhostCell and of `QCell` in the crate `qcell`.

```proverb
fn group() -> (g: GroupId, key: Group<g>);

impl<g: GroupId, T: ?Discard> RefCell<g, T> {
    fn new(value: T) -> RefCell<g, T>;
    fn borrow(&self) -> &T needs(&Group<g>);
    fn borrow_mut(&self) -> &mut T needs(&mut Group<g>);
    fn into_inner(self) -> T;
    fn get_mut(&mut self) -> &mut T;
}

struct Graph<k: Lifetime, g: GroupId> { key: Group<g>, start: Ref<k, Node<k, g>> }
```

- One key opens every cell of its group. Many shared borrows may exist at once, or one with `&mut`. Nothing is counted and
  nothing can fail when the program runs.
- The key is an ordinary value. Whoever has it by value may keep a borrow while waiting. It can be a field of the struct
  that owns the data, so that a method with `&mut self` has it. If tasks share the structure, all of it with its key goes
  into a lock.
- `RefCell<g, T>` has `Send` where `T` has. `into_inner` and `get_mut` need no key.
- `freeze()` uses the key up and gives a `ReadOnly<g>` that may be duplicated. After it nobody can write to the group.

The price: a group is borrowed as a whole, so writing to one cell while reading another one of the group is refused, also
when they are different cells. And `g` is written in every type that holds such a cell.

It would have to be trusted that a new group is new, that its key opens its own cells and no others, and `get_mut`.

Wanted outcomes:

```proverb
fn settle<g: GroupId>(s: &Stats<g>) -> u64 needs(&mut Group<g>) {
    let total = {
        let a = &s.reads.borrow();
        let b = &s.writes.borrow();        // accepted: two shared borrows
        a.wrapping_add(b)
    };
    let reads = &mut s.reads.borrow_mut();
    reads = 0;
    total
}

fn copy<g: GroupId>(from: &RefCell<g, u64>, to: &RefCell<g, u64>) needs(key: &mut Group<g>) {
    let a = &from.borrow() # (&key);
    let b = &mut to.borrow_mut() # (&mut key);     // error P0307: `a` is still used
    b = a;
}

fn peek<g: GroupId, h: GroupId>(c: &RefCell<g, u64>, key: &Group<h>) -> u64 {
    let v = &c.borrow() # (&key);                  // error P0200: the key of another group
    v
}

fn late<g: GroupId>(c: &RefCell<g, u64>, mut key: Group<g>) {
    let _all = key.freeze();
    let v = &mut c.borrow_mut() # (&mut key);      // error P0224: the key is used up
    v = 1;
}
```

## Other forms that were looked at

| Form | For it | Against it |
|---|---|---|
| Counts borrows, as in Rust | No name in types, and two cells can be borrowed independently | A clash ends the program when it runs |
| One key for each thread | No name in types | All cells of the thread exclude each other |
| The key is the fiber's `Suspend` | Tasks can share it | Nothing can wait while a borrow lives, which `LocalMutex` already offers. The owner turned down a shared group key of this kind |
| The key is `Alive<k>`, the lifetime of the nodes | No name besides the lifetime that a graph has anyway | While a cell is written, no `Ref<k, _>` at all can be used. The cell must lack `Send`, since a scoped thread gets an `&Alive<k>` of its own. A structure can hardly own its `Alive<k>`, by reading the rules |
| Keys that users write, as a trait | More kinds of key | Each key type must prove that two of its values never exist side by side. No use was found that a group doesn't cover |
| One type for `Cell` and `RefCell` | One name | The two have different methods |
| Messages to an owner | No sharing | It is what channels are for |

## What the trials showed

With stand-ins for the trusted parts, on a busy machine with 4 cores, so small differences mean nothing.

| Program, with LLVM | Group | Plain fields or indexes into a `Vec` | C with pointers |
|---|---|---|---|
| Key-value store with a group for each table, 200 million writes with a read each | 0.45 s | 0.44 s | |
| LRU list, one move, small and large list | 2.9 and 22 to 24 ns | 3.6 and 24 to 27 ns | 2.5 and 23 ns |
| Graph with 4 neighbours for each node, one step, 1,024 nodes | 5.0 to 5.3 ns | 5.4 ns | 5.0 to 5.2 ns |
| The same with 1,048,576 nodes | 69 to 79 ns | 50 to 52 ns | 70 to 79 ns |

- The indexes of the graph have 4 bytes and the pointers 8, which explains the last row. With Cranelift, one step of the
  graph took 185 ns with groups and 220 ns with indexes for the small one, and one move in the LRU list 200 ns against 148.
- The graph with `Alive<k>` as the key was as fast as the one with a group.
- None of the three programs got faster by enough to matter, and the store and the list were simpler without cells.
- A nested borrow, a key of another group and a write after `freeze` were refused with the errors above.
- Lean, in small models: if one key of a group can be used at a time, or many to read, no two borrows of its cells clash,
  also after a group was frozen. They are models of the rules, not of the compiler, and the form with `Alive<k>` has none.

## Log

### 2026-12-31, while RFC 0217 was written
The group form was chosen first. Tasks that share a group then needed either a key that holds `Suspend`, which was turned
down, or a lock around everything, which needs no `RefCell`. The owner decided to leave `RefCell` out for now and to settle
it later (`design/decisions/refcell-is-left-for-later.md`).
