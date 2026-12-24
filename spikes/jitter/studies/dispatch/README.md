# Measuring native call dispatch with LLVM 19 ORC

Linux x86-64, Python 3, LLVM 19 shared library, GNU binutils and gcc. Run inside an empty study directory containing prepare.py, timing.c and run.py. This creates local fixtures. Only use a trusted compiler and local objects.

```sh
python3 prepare.py /path/to/proverb/compiler/target/debug/proverb
python3 run.py
```

Optionally pass the previous Proverb JIT prototype executable as the first argument to run.py for a separate warm-session observation. The recorded run was pinned to CPU 2 with taskset. The compiler checkout was based on 4c7bf5e00be8aa30c0c966a4b3dfc72defdd35cf.

prepare.py generates a 100-function Proverb chain and a replacement leaf. Proverb compiles both with the Cranelift dev backend. The script makes symbols visible and adds identical jump stubs and data slots to all three variants. It redirects 0, 1 or 100 PLT32 relocations in ELF metadata before linking. It checks the original body text is byte-identical across variants. No code is patched during execution.

run.py uses three initialized LLVM LLJIT instances. It verifies all 100 call destinations and indirect slot targets in each linked image, then compares the original function text after zeroing the four-byte displacement fields of the PLT32 calls and GOTPCREL data references. The GNU comparison uses the direct object linked as a shared library with local binding, with and without relaxation. This is a static code comparison for a fixture. It does not show general semantic or instruction trace equivalence.

Each warm sample is the per-traversal mean of 5,000 native calls from C. The run reports medians and p95s across 101 randomized batches after 9 warmups. The leaf trial has 301 timed samples after 20 warmups. It includes Python FFI, a fresh resource tracker, copying and adding a precompiled object, lookup, writing one slot, and running the chain once. Every iteration restores the old target and checks the previous result before unloading the replacement outside the timed region. No concurrent mutation, lazy first-call resolver, source processing or code generation is measured here.

The optional previous prototype is a separate end-to-end warm engine measurement, one call at a time, including session bookkeeping and a main wrapper. It uses full call stubs instead of tail jumps. Do not attribute the difference to linker speed. All times are local observations from a shared host.
