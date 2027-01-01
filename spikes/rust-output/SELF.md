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

## What stopped other candidates

[obstacles.py](obstacles.py) tries source accepted by rustc. Each row
gives the first difference. These are probes, outside the passing count.

| Candidate | Observation | What could change |
|---|---|---|
| [Two](candidates/iterate.prvb) [groupings](candidates/logic.prvb) | Printer removed redundant parentheses in a loop and a predicate | Preserve source parentheses where harmless |
| [Record](candidates/record.prvb), `let n = 7;` | Inferred `42` became `42u32`, which also wrapped the record over multiple lines. `7` became `7u32` | Preserve the literal spelling when Rust infers the selected type |
| `const MASK: u32 = 15;` | Folded away the name and substituted 15 | Print the declaration and refer to it |
| `#[derive(Clone, Copy)]` | P0300 on deriving `Clone` | Compiler support |
| `pub extern "Rust" fn` | P0010, expected `fn` | The new entry syntax is open |
| `pub fn` | Becomes `pub(crate) fn` | Intended API boundary |
| `x + 1`, `data[i]` or `x as u8` without a bound | P0312, missing proof | Supply facts or guard. These checks matter |
| `x >> n` for a variable count | Printed `x.unbounded_shr(n)` | Keep the defined result for large counts |
| [Reference operand](candidates/operand.prvb) | `x & 255` became `*x & 255` | RFC 0229 permits reference operands. Check selection before dropping the dereference |
| [Stored lifetime](candidates/stored.prvb) | P0005 on `'a` | RFC 0227 lifetime syntax |
| [Tuple of mutable references](candidates/tuple_loan.prvb) | P0225 dereferencing `u32`, then a mutability error | RFC 0227 reference values |

The initial byte comparison rejected the two groupings and the short
record literal. Their original files stay under [candidates](candidates).
The versions under `self-print` use the printer's spelling as **new
inputs**. They ran again from the start. The first probes also checked
a trailing comment, `*x`, a returned reference and a slice length.
They matched bytes but had no runtime launcher in that probe.

As RFCs 0227 and 0229 are implemented, extend this set to lifetime-bearing
fields, returned and captured loans, tuples of independent borrows, last-use
reborrows, chained field lookup, argument coercions and arithmetic on
references. Admit each spelling only after the four checks. The subset
is deliberately small. Neither arbitrary Rust nor every valid Proverb
program should print unchanged.
