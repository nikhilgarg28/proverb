# Array initialization baseline

Run `run.py --proverb PATH --only scratch --only sparse --only build`
on Linux. Use `objdump -dr` on the matching objects under `build/`
(Rust uses a static archive). Check the relocations as well as the
instructions, since an unresolved call can hide a memset or memcpy.

All three kernels start at n and generate successive words with
`x = 33*x + 1`. They fold in increasing address order with
`sum = 31*sum + word`, starting at zero. Both operations wrap at 32 bits.
The oracle uses the closed form of the generator and a polynomial sum.
Reversing the fill changes the answer.

| Workload | Capacity | Words written | Timed inputs |
|---|---:|---|---|
| scratch | 1024 | all, forward | 1024 through 1021 |
| sparse | 4096 | first n, forward | 32 through 29 |
| build | 1024 | all, backward in a function returning the array by value | 1024 through 1021 |

C leaves storage unwritten in both variants. Rust starts with zeros in
idiomatic and uses MaybeUninit in optimized. Proverb starts with zeros
in both variants until the slot implementation is available. Every read
is within the written prefix. Inlining the builder is allowed.

## Results on AArch64 Linux

Job 708 on 2026-12-30 used the compiler at 7c4656e8b8 with the benchmark
sources in 069b355e39. All 61 configurations passed validation, including
the timed checksums. Medians below are ns per call over nine shuffled
rounds pinned to one CPU. Harness overhead was 0.72 ns and is included.
This was a shared queue machine. The results establish a baseline only.

| Workload | C | Rust zero | Rust MaybeUninit | Proverb dev | Proverb release |
|---|---:|---:|---:|---:|---:|
| scratch | 1708.67 | 1409.69 | 1404.20 | 19857.95 | 1455.85 |
| sparse | 33.08 | 125.74 | 30.00 | 1131.64 | 135.38 |
| build | 1693.90 | 1511.04 | 1477.58 | 20226.53 | 1513.22 |

**Sparse isolates the cost most clearly.** Proverb zeroes 16 KiB before
writing just 116–128 bytes. Rust's two implementations differ by a factor
of 4.19 on sparse. Both zeroed implementations retain memset even on the
two full fills. C's build copies 4096 bytes between the reverse fill and
the forward fold. Neither Rust nor Proverb does that copy here.

## Hot loops

These are excerpts from `objdump -dr` of bench, with hexadecimal offsets.
The first loop generates words with a shifted add and an increment. The
second multiplies the sum by 31 with a shift and subtraction, then adds
the word. In build the first loop decrements the address. Prologues,
stack probes, error paths and epilogues are omitted. The stack probes
touch pages even in some uninitialized versions. They are separate from
the whole-buffer fill. C and Proverb use the idiomatic objects.

### scratch

C

```asm
  40: str w0, [x2], #4
  44: add w0, w0, w0, lsl #5
  48: add w0, w0, #0x1
  4c: cmp x2, x3
  50: b.ne 40 <bench+0x40>
  54: mov w0, #0x0
  58: nop
  5c: nop
  60: ldr w2, [x1], #4
  64: lsl w4, w0, #5
  68: sub w0, w4, w0
  6c: add w0, w0, w2
  70: cmp x1, x3
  74: b.ne 60 <bench+0x60>
```

Rust zero

```asm
  24: mov x0, sp
  28: mov w1, wzr
  2c: mov w2, #0x1000
  30: mov x20, sp
  34: bl 0 <memset>
  38: mov x8, xzr
  3c: add w9, w19, w19, lsl #5
  40: str w19, [x20, x8]
  44: add x8, x8, #0x4
  48: cmp x8, #0x1, lsl #12
  4c: add w19, w9, #0x1
  50: b.ne 3c <bench+0x3c>
  54: mov x8, xzr
  58: mov w0, wzr
  5c: mov x9, sp
  60: ldr w10, [x9, x8]
  64: add x8, x8, #0x4
  68: cmp x8, #0x1, lsl #12
  6c: sub w10, w10, w0
  70: add w0, w10, w0, lsl #5
  74: b.ne 60 <bench+0x60>
```

Rust MaybeUninit

```asm
  24: add w10, w0, w0, lsl #5
  28: str w0, [x9, x8]
  2c: add x8, x8, #0x4
  30: cmp x8, #0x1, lsl #12
  34: add w0, w10, #0x1
  38: b.ne 24 <bench+0x24>
  3c: mov x8, xzr
  40: mov w0, wzr
  44: mov x9, sp
  48: ldr w10, [x9, x8]
  4c: add x8, x8, #0x4
  50: cmp x8, #0x1, lsl #12
  54: sub w10, w10, w0
  58: add w0, w10, w0, lsl #5
  5c: b.ne 48 <bench+0x48>
```

Proverb release

```asm
  2c: mov w1, wzr
  30: mov w2, #0x1000
  34: str xzr, [sp]
  38: mov x20, sp
  3c: bl 0 <memset>
  40: mov x8, xzr
  44: add w9, w19, w19, lsl #5
  48: str w19, [x20, x8]
  4c: add x8, x8, #0x4
  50: cmp x8, #0x1, lsl #12
  54: add w19, w9, #0x1
  58: b.ne 44 <bench+0x44>
  5c: mov x8, xzr
  60: mov w0, wzr
  64: mov x9, sp
  68: ldr w10, [x9, x8]
  6c: add x8, x8, #0x4
  70: cmp x8, #0x1, lsl #12
  74: sub w10, w10, w0
  78: add w0, w10, w0, lsl #5
  7c: b.ne 68 <bench+0x68>
```

### sparse

C

```asm
  30: cbz w0, 88 <bench+0x88>
  34: mov w2, w0
  38: add x3, sp, #0x8
  3c: add x2, x2, #0x1
  40: mov x1, #0x1
  44: add x5, x3, x1, lsl #2
  48: add w4, w0, w0, lsl #5
  4c: add x1, x1, #0x1
  50: stur w0, [x5, #-4]
  54: add w0, w4, #0x1
  58: cmp x2, x1
  5c: b.ne 44 <bench+0x44>
  60: mov w0, #0x0
  64: mov x1, #0x1
  68: add x4, x3, x1, lsl #2
  6c: lsl w5, w0, #5
  70: sub w0, w5, w0
  74: add x1, x1, #0x1
  78: ldur w4, [x4, #-4]
  7c: add w0, w0, w4
  80: cmp x2, x1
  84: b.ne 68 <bench+0x68>
```

Rust zero

```asm
  30: b.hi ac <bench+0xac>
  34: mov w19, w0
  38: mov x0, sp
  3c: mov w1, wzr
  40: mov w2, #0x4000
  44: bl 0 <memset>
  48: cbz w19, 98 <bench+0x98>
  4c: mov w8, w19
  50: mov x9, sp
  54: mov x10, x8
  58: add w11, w19, w19, lsl #5
  5c: subs x10, x10, #0x1
  60: str w19, [x9], #4
  64: add w19, w11, #0x1
  68: b.ne 58 <bench+0x58>
  6c: mov w0, wzr
  70: mov x9, sp
  74: ldr w10, [x9], #4
  78: subs x8, x8, #0x1
  7c: sub w10, w10, w0
  80: add w0, w10, w0, lsl #5
  84: b.ne 74 <bench+0x74>
```

Rust MaybeUninit

```asm
  30: b.hi 84 <bench+0x84>
  34: cbz w0, 74 <bench+0x74>
  38: mov w8, w0
  3c: mov x9, sp
  40: mov x10, x8
  44: add w11, w0, w0, lsl #5
  48: subs x10, x10, #0x1
  4c: str w0, [x9], #4
  50: add w0, w11, #0x1
  54: b.ne 44 <bench+0x44>
  58: mov w0, wzr
  5c: mov x9, sp
  60: ldr w10, [x9], #4
  64: subs x8, x8, #0x1
  68: sub w10, w10, w0
  6c: add w0, w10, w0, lsl #5
  70: b.ne 60 <bench+0x60>
```

Proverb release

```asm
  38: mov w19, w0
  3c: mov x0, sp
  40: mov w1, wzr
  44: mov w2, #0x4000
  48: str xzr, [sp]
  4c: bl 0 <memset>
  50: cbz w19, a0 <bench+0xa0>
  54: mov w8, w19
  58: mov x9, sp
  5c: mov x10, x8
  60: add w11, w19, w19, lsl #5
  64: subs x10, x10, #0x1
  68: str w19, [x9], #4
  6c: add w19, w11, #0x1
  70: b.ne 60 <bench+0x60>
  74: mov w0, wzr
  78: mov x9, sp
  7c: ldr w10, [x9], #4
  80: subs x8, x8, #0x1
  84: sub w10, w10, w0
  88: add w0, w10, w0, lsl #5
  8c: b.ne 7c <bench+0x7c>
```

### build

C

```asm
  30: mov x1, #0x1008
  34: add x1, sp, x1
  38: mov x2, #0x2004
  3c: sub x3, x1, #0x4
  40: add x2, sp, x2
  44: str w0, [x2], #-4
  48: add w0, w0, w0, lsl #5
  4c: add w0, w0, #0x1
  50: cmp x2, x3
  54: b.ne 44 <bench+0x44>
  58: add x0, sp, #0x8
  5c: mov x2, #0x1000
  60: bl 0 <memcpy>
  64: mov x1, x0
  68: add x4, x1, #0x1, lsl #12
  6c: mov w0, #0x0
  70: ldr w2, [x1], #4
  74: lsl w3, w0, #5
  78: sub w0, w3, w0
  7c: add w0, w0, w2
  80: cmp x4, x1
  84: b.ne 70 <bench+0x70>
```

Rust zero

```asm
  24: mov x0, sp
  28: mov w1, wzr
  2c: mov w2, #0x1000
  30: mov x20, sp
  34: bl 0 <memset>
  38: mov w8, #0xffc
  3c: add w9, w19, w19, lsl #5
  40: str w19, [x20, x8]
  44: sub x8, x8, #0x4
  48: cmn x8, #0x4
  4c: add w19, w9, #0x1
  50: b.ne 3c <bench+0x3c>
  54: mov x8, xzr
  58: mov w0, wzr
  5c: mov x9, sp
  60: ldr w10, [x9, x8]
  64: add x8, x8, #0x4
  68: cmp x8, #0x1, lsl #12
  6c: sub w10, w10, w0
  70: add w0, w10, w0, lsl #5
  74: b.ne 60 <bench+0x60>
```

Rust MaybeUninit

```asm
  24: add w10, w0, w0, lsl #5
  28: str w0, [x9, x8]
  2c: sub x8, x8, #0x4
  30: cmn x8, #0x4
  34: add w0, w10, #0x1
  38: b.ne 24 <bench+0x24>
  3c: mov x8, xzr
  40: mov w0, wzr
  44: mov x9, sp
  48: ldr w10, [x9, x8]
  4c: add x8, x8, #0x4
  50: cmp x8, #0x1, lsl #12
  54: sub w10, w10, w0
  58: add w0, w10, w0, lsl #5
  5c: b.ne 48 <bench+0x48>
```

Proverb release

```asm
  2c: mov w1, wzr
  30: mov w2, #0x1000
  34: str xzr, [sp]
  38: mov x20, sp
  3c: bl 0 <memset>
  40: mov w8, #0xffc
  44: add w9, w19, w19, lsl #5
  48: str w19, [x20, x8]
  4c: sub x8, x8, #0x4
  50: cmn x8, #0x4
  54: add w19, w9, #0x1
  58: b.ne 44 <bench+0x44>
  5c: mov x8, xzr
  60: mov w0, wzr
  64: mov x9, sp
  68: ldr w10, [x9, x8]
  6c: add x8, x8, #0x4
  70: cmp x8, #0x1, lsl #12
  74: sub w10, w10, w0
  78: add w0, w10, w0, lsl #5
  7c: b.ne 68 <bench+0x68>
```
