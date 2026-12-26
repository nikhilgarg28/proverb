# RFC 0158: Pointers in memory in asm code

- **Status:** proposed
- **Issue:** issues/asm-pointers-core.md
- **Supersedes:** none

## Summary

In asm code `mov(&mut rax, rdi.mem(&p))`, where `p` holds a pointer, puts the pointer's address into `rax`,
and `rax.ptr(q)` takes a pointer out again. RFC 0121 says what both mean, and the core can write neither.
This RFC adds a form for each. The owner decided on 2026-12-26 that a pointer in memory gets this rule
of its own, and that a `bool` and a `char` in memory wait for `transmute` (RFC 0111).

## Motivation

Asm code can't read an array of pointers, or a pointer in a struct, without it.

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

`transmute` will never cover this. RFC 0111 leaves pointers out, as `types.ptr` says that no integer becomes
a pointer. A number doesn't say which allocation a pointer belongs to, so the way back needs a proof.

## Design

### Loading

The instruction reads a `u64`, and what it reads is `q.addr()`, for `q` the pointer in memory. This is a
number like any other. To use it as a base, `rax.mem(&place)`, a program still has to lend the place and to
prove that its address is `rax`. So a loaded pointer gives no right, as everywhere in Proverb. The core can
do that for a place behind a borrow. To follow a list through the heap in one block, an operand has to be
lent by a `Grant`, which chapter 149 refuses as not built.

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
then `rax` with that number may be given out as `p` or as `q`. In proofs that is sound: neither gives a
right to memory, and nobody gets `p === q`.

For a C compiler it is not harmless. Take a freed `p`, and a `q` that got the same address later. A program
puts `p` into `rax`, proves that the numbers are equal, takes `rax.ptr(snap!(q))`, and writes through it with
the right it has to `q`. If the backend writes a plain conversion, clang 18 and gcc 13 see that the number
was made from `p`, conclude that the write can't touch `q`, and a later read of `q` gives the old value. This
was tried with a C program of that form. It gives the right value when the number passes through an
empty asm statement first. So `core.asm.ptr.code` obliges backends to hide where the number came from.

### Left out

Storing a pointer from a register, `rdi.mem(&mut p).ptr(q)` in RFC 0121. What the place holds afterwards
follows from the contract of the instruction, so its proof comes after the call, and an argument has no
place for it. Such a store is an ordinary assignment outside the block until then.

## Rules

| Rule | Examples |
|---|---|
| `core.asm.mem.ptr` | `litmus-packages/asm-code/pointer-from-memory.accept.json`, `litmus-packages/asm-code/pointer-or-null-from-memory.accept.json`, `litmus-packages/asm-code/pointer-variable-as-operand.accept.json`, `litmus-packages/asm-code/loaded-pointer-gives-no-right.reject.json`, `litmus-packages/asm-code/pointer-in-half-a-register.reject.json` |
| `core.rval.ptr` | `litmus-packages/asm-code/pointer-through-a-register.accept.json`, `litmus-packages/asm-code/two-pointers-of-one-address.accept.json`, `litmus-packages/asm-code/number-as-pointer.reject.json`, `litmus-packages/asm-code/one-address-is-not-one-pointer.reject.json` |
| `core.asm.ptr.code` | `litmus-packages/asm-code/pointer-from-memory.accept.json` |

`core.asm.ptr.code` allows what the other two rules describe, and says what a backend promises. No program is
an error because of it. The build tests its promise by running the program with a freed `p` above through
each backend.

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
| Trust model and Lean model | The Lean core gains both forms. Newly trusted: that the eight bytes of a `Ptr` in memory are its address, that those of `None` are 0, and that each backend keeps the two promises in `core.asm.ptr.code`. On acceptance `trusted.backend` in the trust list is widened to these. The interpreter of the erased program holds a pointer as a block and an offset, so it does not run these forms, as it runs no asm code. |

## Alternatives

**Waiting for `transmute`.** It would never come, as said above.

**The whole pointer in a register**, with a register type that can hold one. Then `rax` would remember which
pointer it holds, and no proof would be needed on the way out. But instructions compute with numbers, and a
register would need a third state that each contract speaks of. The owner chose one register type that holds
bits (RFC 0121).

**`rax.ptr()` without naming a pointer**, giving a new pointer of which only the address is known. It would
make pointers of any number, so `types.ptr` would have to go, and a proof would learn nothing from it.

## Prior art

Rust has `expose_provenance`, which gives a pointer's number and tells the compiler to expect it back, and
`with_exposed_provenance`, which makes a pointer of such a number. It does not say which pointer that is.
`addr q` and `rax.ptr(q)` do the same work, and a proof says which pointer it is. Rust's `with_addr` differs:
it takes the allocation from a pointer that exists at run time, and `q` is erased.

## Unresolved questions

[The issue](../../issues/asm-pointers-core.md) asks whether these rules are what the owner meant. Nothing here
is built, and the examples have not been run. One adversarial review found nothing false that the two forms
could prove. It found the miscompile above, which the first version allowed, an example that tested another
rule, and several gaps in the wording. All are repaired in this text.
