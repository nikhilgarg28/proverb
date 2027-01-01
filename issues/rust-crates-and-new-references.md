# Rust crates after references as in Rust

- **Kind:** decision
- **Status:** open
- **Blocks:** removing `Ref` and `RefMut` (RFC 0227) while programs use Rust crates
- **Rules:** `rust.references`, `rust.references.copied`, `rust.references.mut`, `rust.references.checked`, `rust.drop`, `rust.callbacks`

## Question

RFC 0227 removes the public `Ref` and `RefMut` and makes `&'a T` a type. RFC 0228 was written before it, and RFC 0227's table of changed rules doesn't have its rules. How do they read afterwards?

## Proposal

| Rule | New text |
|---|---|
| `rust.references` | A lifetime of Rust is a lifetime of Proverb. A reference in a parameter is `&'a T` as in Rust, and a type `X<'a>` is `X<'a>`. The choice between `&T` and `Ref<k, T>` goes, and so does `&Alive<k>`, which RFC 0227 adds by itself. A `&'a T` in a result, for a handle `T`, is a `rust::prelude::Ref<'a, T>` |
| `rust.references.copied` | A number, a `bool` or a `char` behind a reference that Rust returns is `&'a u32` and so on, as in Rust. Today it is copied |
| `rust.references.mut` | The type gets the name `rust::prelude::RefMut<'a, T>`. A `&'a mut u32` stays one |
| `rust.references.checked` | The function that is checked has the lifetimes that Proverb is told, and the order between them that `&'a X<'b>` says by `refs.alive`. Functions that are left out today for such an order may then cross |
| `rust.drop` | A handle has a `Drop` that uses its lifetimes, unless rustc says that the destructor can't read them |
| `rust.callbacks` | A closure may hold borrows, for the call |

The bridge prints `Ref`, `Alive` and `using` in its Proverb code and its tests. So it has to change in the same step that removes them.

## Log

### 2027-01-01, found while rewriting RFC 0234

Nikhil accepted RFC 0227 and RFC 0229 in another thread at 00:42Z. RFC 0234 is written for them. This issue has what is left. None of the proposal was tried.
