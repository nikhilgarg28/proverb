# Choices name resolution made where the specification is silent

- **Kind:** decision
- **Status:** open
- **Rules:** `mod.module`, `mod.vis.signature`, `mod.import.forms`, `mod.coherence`

## Question

Name resolution implements chapter 16. Where the chapter does not say, it
chose. [compiler/crates/resolve/RESOLUTION.md](../compiler/crates/resolve/RESOLUTION.md)
lists twelve choices. These are the ones most likely to matter:

1. **Two file-private declarations with one name, in two files of one
   module.** `mod.module` says the files of a module "share one
   namespace". The resolver allows the two, since no file can see both. The
   other reading makes adding a private helper to one file able to break
   another file.
2. **What `mod.vis.signature` covers.** It speaks of types. The resolver
   checks types, interfaces, propositions and permissions. It does not
   check a private function named in a public contract, though a caller
   then reads a contract it cannot look into. It does not check methods,
   since the chapter does not say how visible a method is when nothing is
   written.
3. **Where an `impl` block with no interface may be written.**
   `mod.method.own` says a type's own methods are those of its `impl`
   blocks, and `mod.coherence` speaks only of implementations of
   interfaces. The resolver lets an `impl Type { .. }` be written in any
   module. Rust requires the type's crate.
4. **Bare names in patterns.** A bare name that is a constant, a static or
   `None` is matched against; any other is bound. A variant of a
   program's own enum is written with its enum.
5. **What an import clashes with.** `mod.import.clash` makes an import an
   error if its name is "already declared in the module". The resolver
   counts only the declarations the importing file can see: a private
   helper in another file of the module does not stop the import, by the
   same reasoning as 1. The literal reading would. Importing a
   declaration of the file's own module is not a clash either.

## Options

For each: confirm the choice, or say otherwise and the resolver changes
with a test that fails today.

## Log

### 2026-11-30, name resolution

Raised with the resolver, which had to choose.

### 2026-11-30, the compiler reads the prelude from `std`

On 3, `mod.std.builtin` now answers for the primitive types: an `impl`
block with no interface for one is written only in `std::prim`, reported
as P0109. For any other type the choice stands. On 4, `None` is now the
variant of the standard library's `Option` that the prelude names; the
choice is unchanged.

### 2026-11-30, the Lean reference for name resolution

Written from chapter 16 and these choices, and compared with the
resolver. The comparison found the resolver matching a bare name in a
pattern against a constant that a parameter of the same name hides,
against choice 1; it now binds. It also found 5, which the resolver chose
without listing it; it is listed now, as choice 12 of RESOLUTION.md.
