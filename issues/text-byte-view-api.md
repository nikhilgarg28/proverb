# Name and implementation of the shared text byte view

- **Kind:** decision
- **Status:** open
- **Blocks:** the public shared UTF-8 byte-view method on `str`
- **Rules:** `text.bytes`, `text.slice`, `reprchange.shared`

## Question

Which method should expose the UTF-8 bytes of a `str` as a shared slice
over the same storage?

1. Publish `as_bytes()` as a library method implemented with the shared
   `view` from RFC 0187.

   ```rust
   let bytes: &[u8] = text.as_bytes();
   ```

   This uses Rust's name for a borrowed slice and leaves `bytes()`
   available for a possible iterator. A design change would update
   `text.bytes` and the spelling in `text.slice`.

2. Keep `bytes()` and take the shared text projection from
   [PR 1338](https://github.com/nikhilgarg28/proverb/pull/1338).

   ```rust
   let bytes: &[u8] = text.bytes();
   ```

   This keeps the current spelling in both rules. The PR checks the
   projection as a dedicated directional operation in both kernels.

3. Keep `bytes()` and implement it in the library with the shared
   `view`. This satisfies the current spelling and uses the same
   reinterpretation as option 1.

Use `as_bytes()` over the shared `view`. RFC 0187
already provides the shared reinterpretation. Both choices preserve
the shared loan and expose the same bytes.

## Log

### 2027-01-01, string equality build

Opened after the RFC 0187 implementation merged in PR 994.
