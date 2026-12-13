# Linking the same object two ways

Can ORC and a conventional executable run exactly the same Proverb object? The [recorded run](results.txt) compared three arithmetic programs, a generic call and an intentional overflow with dev Cranelift, dev LLVM and release LLVM. All 15 pairs agreed on exit status, output and diagnostics. This tests a small set of objects. It does not establish general equivalence.

On Linux x86-64 with Python 3, LLVM 19 and cc, use a trusted checkout and matching Proverb driver. The original inputs are from Proverb `4c7bf5e00be8aa30c0c966a4b3dfc72defdd35cf`.

```sh
python3 compare.py /path/to/proverb /path/to/proverb/compiler/target/debug/proverb
```

The script runs in a temporary directory. The overflow case expects SIGABRT. A subprocess isolates each ORC invocation.
