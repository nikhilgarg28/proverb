# Does the layout rule of RFC 0212 give the sizes that rustc gives?

**Question.** RFC 0212 writes Rust's rule for enums without a tag, small tags
and the order of fields as rules of the specification. Are they the rule that
rustc follows?

**What was tried.** `layout.py` is the rule in Python. It makes random structs,
tuples, arrays and enums, computes size and alignment of each type and of an
`Option` around it, and compares them with what rustc 1.101.0 says on aarch64
macOS. The order of the rule was read from `rustc_abi` at commit
`1ed841bfe850a21e08e4daeba6f4d1da9d17f9cc`.

```sh
python3 layout.py <mode> [types per batch] [batches] [first seed]
```

| Mode | What it computes | Rust types it is compared with |
|---|---|---|
| `declared` | step 1 of the RFC: enums, with fields in declared order | the same order |
| `rustc` | step 2, with the last part of a tuple kept last | ordinary Rust types |
| `tuples` | step 2 as the RFC has it: a tuple is ordered as a struct | ordinary Rust types |

**Answer.** Yes, for 100,000 random types in each mode (seeds 1000 to 1199):

| Mode | Types whose size or alignment differs |
|---|---|
| `declared` | 0 |
| `rustc` | 0 |
| `tuples` | 90: 64 are smaller here, 26 are larger |

A first, simpler order of fields differed for 23 of 3,200 types, so the exact
order matters. Some structs have a raised alignment (`repr(align(N))`) and some
enums more than 256 variants. Only 64-bit targets were compared.
