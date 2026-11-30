# Conventions the front end was written to

- **Kind:** decision
- **Status:** open

## Question

The parser and name resolution were written to three conventions that no
record decides. Are they the ones wanted?

## The conventions

1. **No dependencies.** The syntax tree, the renderer of diagnostics, the
   JSON writer and the hashing are written in the crates themselves.
   `proverb-core` depends on `serde` and `serde_json` for the serialized
   core; nothing else does.
2. **Error codes are grouped by stage**: below P0100 the parser's, P0100 to
   P0199 name resolution's. The next stage would take P0200 to P0299.
3. **Messages are recorded as files** and compared in tests
   (`tests/ui/*.stderr`, `tests/ui/*/errors.txt`), re-recorded with
   `BLESS=1`. A change to a message shows in a pull request as a change
   to those files.

## Log

### 2026-11-30, PR #7

The first two were listed in the parser's pull request description, and
the third was how its tests were written; recorded here when the open
questions were gathered in one list.
