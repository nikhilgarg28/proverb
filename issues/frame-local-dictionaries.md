# Dictionaries local to a frame

- **Kind:** design
- **Status:** later
- **Rules:** `gen.any.prebuilt`, `gen.any.keys`, `gen.any.compile`

## Scope

An extension of RFC 0012. Today, every dictionary a trait value refers to is a constant or one that
another trait value already refers to (`gen.any.prebuilt`). So a compound type around a hidden type
(`Pair<T>`), or a type that is not closed, cannot be hidden.

A trait value whose type mentions a `using` key from a block in the *current* function cannot
outlive that block (`ops.using.key`, `gen.any.keys`), and so cannot outlive the frame. A dictionary
built on the stack in that frame would outlive every use of such a trait value. The proposal is that
such a trait value's witness need not be prebuilt.

The condition that the block lies in the current function body is what makes this sound. A key
passed in from a caller belongs to a block that outlives this frame.

The design must answer:

- how dictionaries are assembled at run time from the dictionaries of their parts, and where their
  storage lives (stack slots in the frame that holds the key's block);
- how the checker relates a trait value to "a key whose block is in this function", across helper
  calls that receive the trait value;
- what code generation costs in both profiles, and whether it interacts with specialization;
- the exact relaxation of `gen.any.prebuilt` and the examples on each side of it.

## Uses

- Callbacks that receive a borrowed trait value for one call.
- Rust interoperability. A Proverb implementation of a bridged trait, such as
  `impl<T: Serialize> Serialize for MyVec<T>`, calls bridged generic methods such as
  `serialize_field(&x)` with short-lived trait values. Without this extension, `T` must be
  `Prebuilt`, and a `MyVec<T>` for a destructured `T` cannot be serialized.

## Log

### 2026-12-06, RFC 0012 design PR
- Proposed by a reviewer working on Rust interoperability.
- The owner decided to keep RFC 0012 without it, and to record it as a later extension.
