# RFC 0149: Memory behind a borrow in asm code

- **Status:** accepted
- **Issue:** issues/asm-memory-behind-a-borrow.md
- **Supersedes:** none

## Summary

RFC 0121 lets an instruction read or write memory that a borrow gives access to:
`mov(&mut rax, rdi.at(8).mem(&n))`. RFC 0142 gave the core a form for places in the function's own
frame, and left this out, because it needs an address and a proof that the address is that of the place.
This RFC adds both.

1. `p.addr()`, for a pointer `p`, is its virtual address, a `u64`. The owner decided this on 2026-12-25.
   The pair of allocation and offset that has this name on main is renamed to `p.block_addr()`, also on
   `Loc`, and its type `Addr` to `BlockAddr`.
2. Every name of a place in memory has a pointer in logic, `x.ptr()`. It belongs to the name, not to the
   value.
3. The core's argument `mem` of RFC 0142 may carry an address and its proof: `mem &p at t # h`.

## Motivation

```
fn third(xs: &[u64]) -> (r: u64)
    needs(@(2 < xs.len()))
    gives(@(r === xs[2]))
{
    asm x86_64 [rdi = xs.ptr()] {
        mov(&mut rax, rdi.at(16).mem(&xs[2]));      // mov rax, [rdi+16]
        rax.get()
    }
}
```

Two different things allow this load. `&xs[2]` is an ordinary borrow, and it is what gives the right to
the memory. The proof that `rdi + 16` is the address of `xs[2]` is what makes the instruction read that
memory and no other. A register that holds the right number, without the borrow, allows nothing.

## Design

### The address of a pointer

On main `p.addr()` is a pair: the allocation, and the byte within it. It exists only in proofs. It
stays, as `p.block_addr()` of type `BlockAddr`, since the heap's proofs depend on it. The number is

```
p.addr() === (base(p.block_addr().blk) + p.block_addr().off) mod 2^64
```

where `base` is a logic function of `foundation::bytes` of which nothing is known. So:

- pointers into one allocation differ by the difference of their offsets;
- equal pointers have equal addresses. The converse is not provable and must not be: a freed allocation's
  address can come back, and the end of one allocation can be the start of the next;
- an address alone gives no pointer and no right.

### The pointer of a place

`xs.ptr()` in source goes with the name `xs`, as `final!(xs)` does, and is no function of its value. The
core names it where it is used, by a statement:

```
let p, h0 = address xs;      // p: Ptr<u64>, 0 < p.addr(), ...
let q, h1 = address xs[i];   // q.addr() === p.addr() + i * 8, 0 < q.addr(), ...
mov(&mut rax, mem xs[i] at rdi + rcx * 8 # ..);
```

The compiler writes the statements, so a source program never does, and a function that speaks of no
address has nothing added. The core needs one logic function on pointers, `addr`, and nothing about
locations or allocations, which are declared in `foundation`.

`q` belongs to the place `xs[i]` with the `i` of that moment. If `i` changes, `xs[i]` is another place,
and `q` can't be used for it:

```
let q, h = address xs[i];
i = i + 1;
mov(&mut rax, mem xs[i] at rdi # ..);    // reject: rdi === q.addr() says nothing of this place
```

A parameter whose type is a tuple has no address, since a caller may pass two places that lie apart,
`f((&a, &b))`. Its components have one each.

A contract that mentions `xs.ptr()` mentions the parameter's pointer, `ptr xs`. A call puts the pointer
named for the place that it lends there, and then has to lend that place and no copy.

### The argument

`mem p at t # h`, `mem &p at t # h` and `mem &mut p at t # h` differ from the forms of RFC 0142 in where
`p` may be: it may also be behind a borrow. `t` is the sum that the operand's registers and constants
make, and `h` proves that `t` equals the address of `p`, modulo 2^64 as the processor adds. What the call
reads, writes and learns is as in RFC 0142.

RFC 0142 lets a backend load a block's places before the block and store them after it. That would be
wrong next to an address, since `s[0]` and `rdi.index(rcx, 8).mem(&s[i])` may be the same bytes. So a
variable whose address is used anywhere at run time has one home in memory, and its value is there
whenever an instruction may reach it. Other variables stay as free as before.

### Offsets

`offset[S.f]` is a number that nothing evaluates until a program can fix a layout with `repr(C)`. What is
known of it is that the field lies inside the struct and is aligned. So a block can load a field from its
own address, `[rdi = p.word.ptr()]`, and a constant distance between two fields has to wait.

### Left out

- Memory behind a `Grant`, which the heap's pointers use. Slices and references into the heap work, since
  they are borrows. The operand for a `Grant` needs a way for the core to know that `g.get(p)` lends the
  place at `p`.
- `lea` of a variable or of stack data declared in the block. A variable declared before the block can give
  its address as an input.
- The address of what a pattern finds in an enum, and of an element of a parameter in a signature.
- A static as the base of an address, and the forms of aarch64 that change the base register.
- Reading a place as another type, such as 16 bytes of a `[u8]` as one vector (`transmute.value`).

## Rules

| Rule | Examples |
|---|---|
| `mem.addr` | `litmus-packages/asm-code/usize-from-memory.accept.json`, `litmus-packages/asm-code/address-as-pointer.reject.json` |
| `core.place.ptr` | `litmus-packages/asm-code/address-of-a-lent-place.accept.json`, `litmus-packages/asm-code/address-of-a-part-of-a-tuple.accept.json`, `litmus-packages/asm-code/equal-values-two-addresses.reject.json`, `litmus-packages/asm-code/address-of-a-tuple-parameter.reject.json`, `litmus-packages/asm-code/address-of-an-index-that-changed.reject.json`, `litmus-packages/asm-code/address-of-a-lent-part-stays.accept.json` |
| `core.place.offset` | `litmus-packages/asm-code/field-of-any-layout-is-aligned.accept.json`, `litmus-packages/asm-code/address-of-a-part-of-a-tuple.accept.json`, `litmus-packages/asm-code/alignment-of-a-part.reject.json` |
| `core.place.ptr.param` | `litmus-packages/asm-code/aligned-by-its-type.accept.json`, `litmus-packages/asm-code/address-of-a-part-of-a-tuple.accept.json`, `litmus-packages/asm-code/array-of-no-known-length-may-be-unaligned.reject.json`, `litmus-packages/asm-code/address-of-two-places-as-one.reject.json` |
| `core.place.home` | `litmus-packages/asm-code/variable-by-address-and-by-name.accept.json`, `litmus-packages/asm-code/store-by-address-changes-a-variable.reject.json` |
| `core.rval.addr` | `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/address-of-a-value.reject.json` |
| `core.asm.mem.at` | `litmus-packages/asm-code/stores-into-one-slice.accept.json`, `litmus-packages/asm-code/wrong-address.reject.json`, `litmus-packages/asm-code/out-of-bounds.reject.json`, `litmus-packages/asm-code/store-through-shared.reject.json`, `litmus-packages/asm-code/second-place-of-a-tuple-parameter.reject.json` |
| `core.asm.mem.together` | `litmus-packages/asm-code/variable-by-address-and-by-name.accept.json`, `litmus-packages/asm-code/store-by-address-changes-a-variable.reject.json` |
| `asm.mem.wrap` | `litmus-packages/asm-code/equal-locations-equal-addresses.accept.json`, `litmus-packages/asm-code/element-address-may-wrap.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Ptr::addr`, `Loc::addr` and `Addr` of `foundation` get the names `block_addr` and `BlockAddr`, and `Ptr::addr` becomes the `u64`. |
| Contracts, logic and proofs | A contract may speak of the address of a parameter by `&` or `&mut`. Proofs that use the pair keep it under its new name. |
| Ownership and permissions | None new. An operand still needs an ordinary borrow of its place, and an address gives no right. |
| Erasure and runtime behavior | The address of a place is computed where a block takes it as an input. Everything else here is erased. |
| Modules, compilation and caching | A signature that mentions `x.ptr()` makes its callers pass the address of the place. |
| C interoperability | None. |
| Diagnostics | An unproved address is reported at the operand, with both sides of the equation. |
| Trust model and Lean model | The Lean core model gains the statement, the pointer of a parameter and the argument. Newly trusted: the facts of `core.place.ptr` about real addresses, among them that the first and the last page of memory hold no place, and that the backend's address of a place is the one named. |

## Alternatives

**Keep `p.addr()` as the pair, and add `p.addr().bits()`.** It changes nothing on main. The owner
preferred that `addr` means the virtual address, which is what readers expect.

**Trust the program's address.** The proof `h` would not be needed, and one wrong constant would read or
write other memory.

**Tell the layout of every struct.** Then a block could load any field at a constant distance. But the
order of fields would be a promise to every program, which `mach.value` avoids.

**A pointer as part of the value of a borrow.** Then `a === b` for two slices would say that they are the
same memory, and no two equal slices in different places could be proved equal.

## Prior art

Jasmin, CompCert's assembly semantics and Vale prove facts about addresses that a program computes, over
one memory for the whole program. Here the proof ends at a borrowed place, and the borrow rules do the
rest. CompCert's pointers are pairs of a block and an offset, as `block_addr` is.

Rust separates a pointer's address from its provenance (`ptr.addr()` gives a `usize` and no right to
memory), which is the same split as here. Its `asm!` takes addresses in registers and checks nothing
about them.

## Unresolved questions

[The issue](../../issues/asm-memory-behind-a-borrow.md) asks whether these rules are what the owner
meant, and for two names:

- the pair on main becomes `block_addr()`, of type `BlockAddr`. Recommended;
- `foundation::mem` has `aligned(a: Loc, al: Nat)` on main, and RFC 0121 has `aligned(p: Ptr<T>, n)` for
  programs. Recommended: the one on `Loc`, which only `foundation` and `std` use, becomes `loc_aligned`.

The renames are a pull request of their own, without any change of meaning. The Lean model comes next,
then the compiler. Nothing of this RFC has been built, and its examples have not been run. Three
adversarial reviews, by reading only, found 8 serious gaps in earlier drafts. The last review found one of
them, a sentence that could be read in an unsound way. It is reworded, and no review has read that fix.
