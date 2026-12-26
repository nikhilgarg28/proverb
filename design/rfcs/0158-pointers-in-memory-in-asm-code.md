# RFC 0158: Pointers in memory in asm code

- **Status:** draft
- **Issue:** issues/asm-pointers-core.md
- **Supersedes:** none

## Summary

In asm code `mov(&mut rax, rdi.mem(&p))`, where `p` holds a pointer, puts the pointer's address into `rax`,
and `rax.ptr(q)` takes a pointer out again. RFC 0121 says what both mean, and the core can write neither.
This RFC adds the two missing forms. The owner decided on 2026-12-26 that a pointer in memory gets this rule
of its own, and that a `bool` and a `char` in memory wait for `transmute` (RFC 0111).

## Motivation

Lists, trees and arrays of pointers can't be read without it.

```
fn first(ps: &[Ptr<u8>]) -> (r: Ptr<u8>)
    needs(@(0 < ps.len()))
    gives(@(r === ps[0]))
{
    asm x86_64 [rdi = ps.ptr()] {
        mov(&mut rax, rdi.mem(&ps[0]));    // rax === Set(ps[0].addr())
        rax.ptr(snap!(ps[0]))
    }
}
```

`transmute` will never cover this. RFC 0111 refuses to turn a pointer into a number or back, because a
number says nothing about which allocation a pointer belongs to.

## Design

### Loading

The instruction reads a `u64`, and what it reads is `q.addr()`, for `q` the pointer in memory. This is a
number like any other. To use it as a base, `rax.mem(&place)`, a program still has to lend the place and to
prove that its address is `rax`. So a loaded pointer gives no right, as everywhere in Proverb.

For an `Option<Ptr<T>>` the number is 0 for `None`, which is how a list ends:

```
mov(&mut rax, rdi.mem(&node.next));
test(rax, rax);
jz('end);
```

### Taking a pointer out

`rax.ptr(q)` needs a proof that `rax` is `q.addr()`, for a `q` that the program can already name in a proof.
So a number that nothing is known of can't become a pointer, and the result is `q` itself, about which the
program knows what it knew.

Two pointers can have one address: memory is freed and its address used again. If `p.addr() === q.addr()`,
then `rax` with that number may be given out as `p` or as `q`. That is harmless, since neither gives a right
to memory. What a program can't get is `p === q`.

### Left out

Storing a pointer from a register, `rdi.mem(&mut p).ptr(q)` in RFC 0121. What the place holds afterwards
follows from the contract of the instruction, so its proof comes after the call, and an argument has no
place for it. Such a store is an ordinary assignment outside the block until then.

## Rules

| Rule | Examples |
|---|---|
| `core.asm.mem.ptr` | `litmus-packages/asm-code/pointer-from-memory.accept.json`, `litmus-packages/asm-code/pointer-or-null-from-memory.accept.json`, `litmus-packages/asm-code/loaded-pointer-gives-no-right.reject.json` |
| `core.rval.ptr` | `litmus-packages/asm-code/pointer-through-a-register.accept.json`, `litmus-packages/asm-code/two-pointers-of-one-address.accept.json`, `litmus-packages/asm-code/number-as-pointer.reject.json`, `litmus-packages/asm-code/one-address-is-not-one-pointer.reject.json` |
| `core.asm.ptr.code` | `litmus-packages/asm-code/pointer-from-memory.accept.json`, `litmus-packages/asm-code/address-as-pointer.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | What a load gives is stated with `q.addr()`. |
| Ownership and permissions | None. Neither form gives a right to memory. |
| Erasure and runtime behavior | A load is the one instruction. `ptr` is at most a move. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | `rax.ptr(q)` without a proof names the fact that is missing, `rax === Set(q.addr())`. |
| Trust model and Lean model | The Lean core gains both forms. Newly trusted: that the eight bytes of a `Ptr` in memory are its address, that those of `None` are 0, and that each backend keeps the promise about pointers made of numbers in `core.asm.ptr.code`. |

## Alternatives

**Waiting for `transmute`.** It would never come, as said above.

**The whole pointer in a register**, with a register type that can hold one. Then `rax` would remember which
pointer it holds, and no proof would be needed on the way out. But instructions compute with numbers, and a
register would need a third state that each contract speaks of. The owner chose one register type that holds
bits (RFC 0121).

**`rax.ptr()` without naming a pointer**, giving a new pointer of which only the address is known. It would
make pointers of any number, so `types.ptr` would have to go, and a proof would learn nothing from it.

## Prior art

Rust's `asm!` takes and gives pointers as operands and says that the block may do to them what other code
could do that the compiler can't see. Rust otherwise separates `ptr.addr()`, which is a number, from
`with_addr`, which needs a pointer to go with the number. `rax.ptr(q)` is that second step with a proof.

## Unresolved questions

[The issue](../../issues/asm-pointers-core.md) asks whether these rules are what the owner meant. Nothing here
is built, and the examples have not been run.
