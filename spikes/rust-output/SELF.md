# When does the Rust file equal its Proverb source?

[The modules](self-print) are complete, independent library inputs. They
use Rust 2024 rustfmt layout and a private `fn eval(x: u32) -> u32`.
For example, this entire [module](self-print/float_bits.prvb) is also
the expected Rust file.

```rust
fn eval(x: u32) -> u32 {
    let f = f32::from_bits(x);
    f.to_bits()
}
```

## What ran

On the [Mac and compiler in the first report](README.md#what-ran),
**25 modules passed all four checks** in [selfprint.py](selfprint.py).
The runs were split by file. The checks use the local qcargo wrapper.

1. `proverb check --offline` on a library with exactly those bytes.
2. `rustc --edition=2024 --crate-type=lib -Dwarnings -Adead_code` directly
   on the `.prvb` file. The original probe emitted metadata. A separate
   pass compiled the libraries. Unused private entries have no client yet.
3. Print from typed items, use rustfmt and compare bytes, including
   comments, parentheses, spacing, blank lines and the last newline.
   The comparison includes every byte of `src/lib.rs`. No reformatting
   the input, ignored prefix or Python correction of the output.
4. Append a private caller to a **copy** on each side. Run optimized
   Rust with abort and the Proverb driver with `build --backend c
   --profile release`. Rust prints each full `u32`. The C program checks
   those results in order and returns the first mismatch index or zero.
   Inputs are 0, 1, 7, 42, 255, 2147483649 and 4294967295.

All 175 comparisons agreed. Changing `f.to_bits()` to `f as u32`
still compiled. The text check rejected it and C exited 2 on the changed
expectations, pointing to input 1. Equality on seven inputs does not
establish all-input equivalence.

The spike compares the module before packaging. For general output,
put `#![no_std]`, the panic guard and module declarations in the synthetic
crate root. Name the unchanged module by path there. A guard inserted
inside the compared file would fail this test.

## Which programs

* [Arrays](self-print/array.prvb), [slices](self-print/borrow.prvb),
  [local loans](self-print/local_ref.prvb), [shared arguments](self-print/parameter.prvb)
  and [mutable arguments](self-print/mutable_ref.prvb) already work.
* [Enums](self-print/enum.prvb), [tuples](self-print/tuple.prvb),
  [option matching](self-print/option.prvb), [generic identity](self-print/generic.prvb)
  and [records](self-print/record.prvb) need no special setup.
* [Branches and docs](self-print/branch.prvb), [early returns](self-print/return.prvb),
  [literal matches](self-print/literal_match.prvb), [boolean precedence](self-print/logic.prvb),
  [shadowing](self-print/shadow.prvb), [loops](self-print/loop_exit.prvb),
  [iteration](self-print/iterate.prvb) and [nested calls](self-print/call.prvb).
* [Wrapping and module docs](self-print/wrapping.prvb), [subtraction under a guard](self-print/subtract.prvb),
  [bits](self-print/bits.prvb), [float bits](self-print/float_bits.prvb),
  [hex literals](self-print/hex.prvb), [complement](self-print/complement.prvb)
  and [shifts with a line comment](self-print/shift.prvb).

## Differences from Rust

[obstacles.py](obstacles.py) records the first difference from a candidate
rustc accepted. These probes are separate from the 25 execution tests.

| Candidate | Result on the spike revision | Rule or work |
|---|---|---|
| [Loop condition](candidates/iterate.prvb) and [boolean grouping](candidates/logic.prvb) | Lost parentheses, now byte-identical and executed | RFC 0248. Preserve source groups around typed operations, including short-circuit conditions |
| [Record](candidates/record.prvb) | Added a suffix that wrapped the record. Now identical and executed | RFC 0248. Use concrete field types to guide inference |
| `let n = 7; n` | No added suffix now. Bytes checked | RFC 0248. The return type fixes this binding |
| `const MASK: u32 = 15;` | Name retained at declaration and use. Bytes checked | RFC 0248 for printing. RFC 0243 covers constant evaluation |
| `#[derive(Clone, Copy)]` | P0300 on deriving Clone | Existing `gen.derive.impl`, revised by RFC 0044. No dedicated compiler fix identified |
| [Stored lifetime](candidates/stored.prvb) | P0005 on `'a` | RFC 0227 |
| [Tuple of mutable loans](candidates/tuple_loan.prvb) | P0225 on dereferencing `u32`, then P0210 | RFC 0227 |
| [Reference operand](candidates/operand.prvb) | `x & 255` became `*x & 255` | RFC 0229 permits the operand. RFC 0248 needs matching printer support |
| `pub extern "Rust" fn` | P0010, expected `fn` | RFC 0248 |
| Ordinary `pub fn` | Becomes `pub(crate)` | Intended visibility under RFC 0248 |
| `x + 1`, `data[i]`, `x as u8` without bounds | P0312 | Intentional proof checks |
| `x >> n` | `x.unbounded_shr(n)` | Intentional difference for large counts |

The three files that first failed are back in [self-print](self-print)
with their **original bytes**. Their counterparts in [candidates](candidates)
are retained to check that no test input was rewritten. The first probes
also matched a trailing comment, a dereference, a returned reference and
a slice length without runtime launchers.

This printer recognizes private unsigned constants written as decimal
literals in the current module. It still lacks general constant expression
printing, cross-module resolution of folded names and general Rust type
inference. Extend the suite to captured loans, reborrows, chained lookups
and argument coercions as RFCs 0227 and 0229 land.
