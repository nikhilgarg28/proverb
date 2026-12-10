# Changing configuration recomputes every item

- **Kind:** task
- **Status:** open
- **Rules:** `cfg.identity`, `mod.check`

## Goal

An item whose selected text, consulted lookups and target facts are the
same in two configurations is checked once for both: build and test, dev
and release, feature sets.

## What happens now

On the 4,000-function package of `spikes/name-lookup-costs/`, which has no
`cfg` at all, a warm check takes 127 ms. Switching from dev to release, which
changes only `debug_assertions`, recomputes all 4,014 typed bodies and 4,000
core checks (255 ms); so does switching the pointer width (275 ms). The
configuration is part of every key.

## Required behavior

Key each item by the hash of its text after `cfg` selection, together with
the lookups it consulted and the target facts it reads, as RFC 0013's W2
keys them, instead of by the whole configuration. RFC 0014's C1′ keeps
signatures out of `cfg`, so an item that exists has one signature.

## Out of scope

Different public surfaces per configuration (RFC 0014's deferred C2).

## How it is verified

A spike that checks a package, then checks it in test mode: only test items
and items that look up test-only names are recomputed.

## Log

### 2026-12-06, RFC 0014

Found while studying configuration for RFC 0014.

### 2026-12-10, RFC 0050

Carried to `main` with RFC 0050, which takes over RFC 0014's item C1′. The
text above is unchanged from pull request #95; read "RFC 0014's C1′" as
RFC 0050's. The figures are from the compiler of 2026-12-06 and have not
been re-measured.
