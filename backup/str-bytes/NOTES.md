# str byte view and ==, tried on PR 994 (head 0bec41698e), 2026-12-31

- `as-bytes-proved-on-pr994.prvb`: `as_bytes` over `s.view<[u8]>()`, with the guarantee that the
  slice's bytes are the text's bytes. Checks.
- `eq-runs-on-pr994.prvb`: a byte comparison over it. Runs on Cranelift, C and LLVM. It carries no
  guarantee yet.
- Proof of `r <==> s === t`, not finished. It needs equal byte values to give equal snapshots.
  foundation/mem has `same_u8` and `same_list`, both private, so `==` belongs in foundation, or they
  become `pub`. `TryFromBytes::one` gives text equality from equal bytes. RFC 0225 (PR 1185/1191)
  would let `_` do the `same_u8` step.
