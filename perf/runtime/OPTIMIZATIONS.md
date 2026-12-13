# Runtime work checklist

- [ ] Add matched C, Rust and Proverb kernels for sieve, matrix multiplication,
  dot product, quicksort, binary search and FNV-1a.
- [ ] Check boundary cases and timed checksums against independent Python oracles.
- [ ] Run GCC, Clang, Rust with both overflow settings, Cranelift and LLVM.
- [ ] Remove direct wrapping helper calls in Cranelift and check compile cost.
- [ ] Inspect assembly, including SIMD and recursive code size.
- [ ] Measure array initialization and recursive specialization experiments.
- [ ] Compare multiple sizes and isolate abstraction costs where supported.
- [ ] Record results, limitations and next steps.
