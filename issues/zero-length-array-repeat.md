# Lower an array repetition instantiated at length zero

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973 (971787adb)
- **Blocks:** the zero-capacity generic map
- **Rules:** `types.array`

## Reproducer

Both `proverb check` and `proverb build` report P0900 on the
specialized body. Runtime verification requires a positive repetition
count even though an empty array is representable.

```proverb
fn fill<const N: usize>() -> [u8; N] { [0u8; N] }
fn main() -> u32 {
    let a = fill<0>();
    a.len() as u32
}
```

## Done when

Check and run zero and nonzero instantiations in one program on
C, Cranelift and LLVM. Keep the once-only evaluation of the initializer.
Preserve the runtime verifier and the element copy rules.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.

### 2026-12-28, PR #973

The zero and nonzero specializations ran together on C, Cranelift and
LLVM. The initializer ran once per expression.
