# A program can lose a linear value through a Corp it writes itself

- **Kind:** soundness
- **Status:** open
- **Blocks:** nothing
- **Rules:** `corp.trait`, `core.sound.statement`

## What is accepted

A program of about 670 lines with no trusted code defines

```proverb-loose
fn forget<V: ?Discard>(v: V) needs(&Globals, &Abort)
```

which takes any linear value and never destroys it or hands it on. `main`
calls it on a `Box` whose contents must be ended with a function of their own,
and returns normally.

It writes a Corp, `Sink`, whose books say little: the block of each token that
is claimed is live. They do not say that a value stored in the block is
claimed. Then:

1. `forget` adopts a static block into `Sink`. It gets the claim to the block's
   token, and the linear `Born` that a release of the block takes.
2. It stores `{ v, born }` in the block. The store trades the claim to the
   token for a claim to nothing, which `Sink`'s books allow.
3. It joins the claim to nothing to the claim to a second block and releases
   that block.

Nothing linear is left in the program, and `v` lies in a block that nothing
can reach.

## Why it should not be

Decision C3 of
[soundness-of-permission-free-linear-types](soundness-of-permission-free-linear-types.md)
puts linear values into the soundness guarantee: on normal exit each has been
consumed or handed on. A type whose safety rests on its value being used up,
such as a guard of a running task, would be unsound. No such type is known in
std today, and the program reads and writes no memory it may not.

[RFC 0116](../design/rfcs/0116-books-account-for-every-claim.md) closes the
same hole for the Heap, whose books claim every stored value. It leaves the
choice to each Corp, so it does not close this one.

## Directions

- **A law that no Corp can avoid** (the agent recommends it). A Corp says which
  locations a stake owns, `owns(x, l)`. Its laws: books hold a value that may
  not be lost at `l` only if some claimed stake owns `l`; two stakes that are
  valid together do not both own `l`; a joined stake owns what its parts own.
  And a store of such a value at `l` needs the writer's own stake to own `l`
  afterwards. The last part is what stops `Sink`: a claim that owns `l` is then
  held by the writer when the value goes in, so it is not inside that value.
  This has to be proved in the Lean model first, for any number of Corps whose
  cells hold each other's claims.
- **Let only std write a Corp.** Then no other library could keep books for its
  own memory.
- **Accept it, and say so.** C3 would have to be weakened, and no safety
  argument could rest on a linear value being used up.

A law that says only "books with the empty stake hold no such value" is not
enough. In the program above the token of the block is still claimed, by the
`Born` that lies inside the block.

## Log

### 2026-12-24, project thread "Build arenas in std"
Found by the adversarial review of RFC 0116. The program was checked and run
with the compiler of the build that goes with that RFC: it returns 42. A
version that drops the value instead is refused with P0311.
