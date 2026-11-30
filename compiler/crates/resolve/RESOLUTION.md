# What name resolution does

This is a description of `proverb-resolve`. The rules it implements are
those of chapter 16 of the specification; where the specification is
silent the crate had to choose, and each such choice is listed under
[Choices](#choices) and put to the owner in
[issues/resolution-choices.md](../../../issues/resolution-choices.md).

## Input and output

The input is the source of one or more packages. A package is a directory:
each directory under it is a module (`mod.module`, `mod.package`). Until
there is a manifest, a package is named after its directory.

The output says, for every name used, what it refers to:

| | |
|---|---|
| a declaration of a module | a function, struct, enum, union, interface, type, constant, static, proposition or permission |
| a variant | of an enum or union, or a constructor of a proposition, named through its type |
| a module | in an import or as the first part of a path |
| a local | a `let`, a parameter, a generic parameter, an earlier field in a later field's type, a permission or proof named in a contract or by a call, a named result, an associated name of the interface or `impl` around it, a declaration inside a block, `self` |
| a built-in type | the primitive types of `types.primitive` |
| a standard name | from a provisional list; see [Standard names](#standard-names) |
| a member | any later part of a path whose meaning depends on types: a field, a method, an associated item. Type checking finds it |

`proverb resolve --names <dir>` prints this for every name.

## How a name is found

The first name of a path is looked for, in order:

1. the locals in scope, the innermost first;
2. what the file imports;
3. the declarations of the file's module that the file can see;
4. the built-in types;
5. the standard names.

A later name of a path is a member of what the name before it refers to:
a declaration of a module, a variant of an enum, or a member for type
checking.

## What is checked

| Rule | Code |
|---|---|
| a name refers to something | P0100 |
| one module, one list of parameters or one pattern does not declare a name twice | P0101 |
| a declaration is used only where its visibility reaches (`mod.vis`) | P0102 |
| an import names a package and modules that exist (`mod.import`) | P0103 |
| an import does not introduce a name that is taken (`mod.import.clash`) | P0104 |
| a signature mentions only what is visible wherever it is (`mod.vis.signature`) | P0105 |
| a field is no more visible than its struct (`mod.vis.fields`) | P0106 |
| packages do not use each other (`mod.cycles`) | P0107 |
| a module is not used as a value or a type | P0108 |
| an implementation of an interface is written beside the interface or the type (`mod.coherence`) | P0109 |

Not checked here, because they need types: which method a call means
(`mod.method.own`, `mod.method.outside`, `mod.method.clash`), whether a
field named in an expression is visible (`mod.vis.fields` for uses), and
that there is at most one implementation of an interface for a type.

A declaration with a syntax error in it is resolved, but nothing is
reported inside it: a name there may be the parser's guess.

## Messages

A name that is not found is reported once in its file, at its first use,
with up to two more uses marked. The message points at a declaration of
that name that has gone out of scope, if there is one; otherwise it offers
to import a module that declares the name, if one does; otherwise it
suggests a name in scope one or two slips away (an edit, or two
neighbouring letters swapped), for names of four letters or more.

## Standard names

The specification says a fixed set of names needs no import
(`mod.prelude`) and does not say which. Until it does, and until there is
a standard library to declare them, `src/names.rs` lists the names the
litmus programs use with no declaration and the specification declares or
uses as standard. A name joins the list only on both grounds. The list is
the subject of [issues/prelude-contents.md](../../../issues/prelude-contents.md).

## Choices

1. **Order of lookup** as above: a local hides a declaration of the
   module, and a declaration of the module hides a standard name.
2. **Two declarations with one name in one module clash only if some file
   can see both.** Two that are each for their own file alone, in two
   files, do not.
3. **A `let` may hide an earlier local of the same name.** The parameters
   of one function, the generic parameters of one declaration, and the
   names of one pattern may not repeat.
4. **In a pattern, a bare name that is a constant, a static or the
   standard `None` is matched against**; any other bare name is bound. A
   variant of the program's own enum is written with its enum:
   `Shape::Square(n)`.
5. **A declaration inside a block is in scope throughout the block**,
   before it as well as after.
6. **Generic parameters are all in scope in each other's bounds.** A
   parameter's type sees the parameters before it; a field's type sees
   the fields before it (`types.struct.dependent`).
7. **Names bound in `needs(..)` are in scope for the rest of the contract
   and the body. Named results, and names bound in `gives(..)`, are in
   scope only in `gives(..)`.**
8. **`import a::b::{X, Y}` brings in `X` and `Y` and not `b`.** With
   `as h` it brings in `b` as `h` too.
9. **The signature rule covers declarations at the top of a file** and
   what they mention that is a type, an interface, a proposition or a
   permission. A function or constant named in a public contract is not
   held to it, and nor is anything in a method's signature: the
   specification says a signature mentions only *types*, and does not say
   how visible a method of an interface or `impl` is when nothing is
   written.
10. **An `impl` block with no interface may be written in any module.** The
    coherence rule speaks only of implementations of interfaces.
11. **A package is named after its directory.** There is no manifest yet.
