# Migration list for RFC 0248

- **Status:** study

Scan of `01188212c8`. Found 230 source lines in physical `.prvb` files
and the virtual sources below. Line numbers refer to that revision.
This list matches a bare `extern` and a declaration keyword on one line,
excluding line comments. Inspect parser fixtures, generated inputs and
diagnostic snapshots as well. Regenerate the list with the parser at migration time.

Add `"C"` at these sites, including negative tests of other restrictions.
Keep tests of a missing language bare. Keep the original verdicts and contracts.
The later migration PR needs `expectation-change` for changes to protected
accept and reject cases. The list includes draft and open cases to check too.
This design PR changes none of the listed examples. Update the live chapters
and grammar. Leave accepted RFC documents as written.

## Single-file litmus (24)

- `litmus/bytes-class/extern-struct.accept.prvb` — 8
- `litmus/conservative-extern/alias-target.reject.prvb` — 6
- `litmus/conservative-extern/borrow.reject.prvb` — 4
- `litmus/conservative-extern/elided-gives.reject.prvb` — 4
- `litmus/conservative-extern/elided-needs.reject.prvb` — 4
- `litmus/conservative-extern/explicit-guard.accept.prvb` — 5
- `litmus/conservative-extern/extern-enum.reject.prvb` — 5
- `litmus/conservative-extern/extern-union.reject.prvb` — 4
- `litmus/conservative-extern/input-proof.reject.prvb` — 4
- `litmus/conservative-extern/linear-value.reject.prvb` — 5
- `litmus/conservative-extern/needs-proof.reject.prvb` — 4
- `litmus/conservative-extern/nested-extern.accept.prvb` — 5, 7
- `litmus/conservative-extern/nested-logical.reject.prvb` — 5
- `litmus/conservative-extern/nested-opt-in.reject.prvb` — 7
- `litmus/conservative-extern/ordinary-callback.reject.prvb` — 6
- `litmus/conservative-extern/ordinary-type.reject.prvb` — 6
- `litmus/conservative-extern/plain-public.accept.prvb` — 4
- `litmus/conservative-extern/plain-struct.accept.prvb` — 5, 6
- `litmus/conservative-extern/private-callback.accept.prvb` — 4, 7
- `litmus/conservative-extern/publication.accept.prvb` — 5, 7, 9, 11, 15, 16, 17, 18
- `litmus/conservative-extern/restricted-visibility.accept.prvb` — 4, 5
- `litmus/conservative-extern/standalone-type.accept.prvb` — 5, 6
- `litmus/layout-repr/on-extern-struct.reject.prvb` — 7
- `litmus/trust-abi/extern-fn-call-untrusted.reject.prvb` — 4

## Package cases (90)

- `litmus-packages/dependency-visibility/private-abi.reject.json` — http/src/lib.prvb (2), storage/src/lib.prvb (2)
- `litmus-packages/dependency-visibility/public-abi.accept.json` — http/src/lib.prvb (2), storage/src/lib.prvb (2)
- `litmus-packages/fibers/exported-function-that-waits.accept.json` — app/main.prvb (3)
- `litmus-packages/fibers/import-calls-back-into-a-wait.reject.json` — app/main.prvb (3, 7)
- `litmus-packages/fn-entry/extern-cannot-request-root.reject.json` — app/src/lib.prvb (1)
- `litmus-packages/foreign-boundary/array-by-value.reject.json` — app/src/lib.prvb (1)
- `litmus-packages/foreign-boundary/borrowed-result.accept.json` — app/src/lib.prvb (3, 4)
- `litmus-packages/foreign-boundary/box-may-be-null.accept.json` — app/src/lib.prvb (6, 7)
- `litmus-packages/foreign-boundary/c-string-lent-to-be-changed.reject.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/c-string.accept.json` — app/src/lib.prvb (10)
- `litmus-packages/foreign-boundary/callback-in-a-variable.accept.json` — app/src/lib.prvb (4, 7)
- `litmus-packages/foreign-boundary/callback-left-out.accept.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/callback-needs-more.reject.json` — app/src/lib.prvb (5, 8)
- `litmus-packages/foreign-boundary/callback-on-a-pool.reject.json` — app/src/lib.prvb (7, 11, 12)
- `litmus-packages/foreign-boundary/callback-root-not-borrowed.reject.json` — app/src/lib.prvb (5)
- `litmus-packages/foreign-boundary/callback-runs-its-loop.reject.json` — app/src/lib.prvb (19, 29)
- `litmus-packages/foreign-boundary/callback-takes-what-is-lent.reject.json` — app/src/lib.prvb (5)
- `litmus-packages/foreign-boundary/callback-variable-of-another-type.reject.json` — app/src/lib.prvb (4, 7)
- `litmus-packages/foreign-boundary/callback-with-a-permission.accept.json` — app/src/lib.prvb (19, 29)
- `litmus-packages/foreign-boundary/callback-with-a-root.accept.json` — app/src/lib.prvb (5, 8)
- `litmus-packages/foreign-boundary/callbacks-in-a-struct.accept.json` — app/src/lib.prvb (6, 11)
- `litmus-packages/foreign-boundary/closure-as-context.accept.json` — app/src/lib.prvb (5, 8)
- `litmus-packages/foreign-boundary/context-of-another-type.reject.json` — app/src/lib.prvb (4, 10)
- `litmus-packages/foreign-boundary/context-on-other-threads.accept.json` — app/src/lib.prvb (3, 7)
- `litmus-packages/foreign-boundary/context-with-parameters.accept.json` — app/src/lib.prvb (4, 9)
- `litmus-packages/foreign-boundary/context-without-bytes.accept.json` — app/src/lib.prvb (5, 8)
- `litmus-packages/foreign-boundary/current-as-a-context.reject.json` — app/src/lib.prvb (5, 8)
- `litmus-packages/foreign-boundary/empty-slice.accept.json` — app/src/lib.prvb (1)
- `litmus-packages/foreign-boundary/enum-with-ordinary-payload.reject.json` — app/src/lib.prvb (6)
- `litmus-packages/foreign-boundary/enum-with-tag.accept.json` — app/src/lib.prvb (3, 7, 9, 10)
- `litmus-packages/foreign-boundary/enum-without-tag.reject.json` — app/src/lib.prvb (2)
- `litmus-packages/foreign-boundary/export-that-gives-a-fact.accept.json` — app/src/lib.prvb (1)
- `litmus-packages/foreign-boundary/export-that-gives-too-much.reject.json` — app/src/lib.prvb (1)
- `litmus-packages/foreign-boundary/exported-generic.reject.json` — app/src/lib.prvb (1)
- `litmus-packages/foreign-boundary/exported-index.reject.json` — app/src/lib.prvb (1)
- `litmus-packages/foreign-boundary/exported-thread-that-nothing-names.reject.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/extern-asks-for-a-proof.reject.json` — app/src/lib.prvb (1)
- `litmus-packages/foreign-boundary/extern-struct-with-ordinary-field.reject.json` — app/src/lib.prvb (5)
- `litmus-packages/foreign-boundary/extern-tests-a-condition.accept.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/function-from-a-caller.accept.json` — app/src/lib.prvb (1)
- `litmus-packages/foreign-boundary/function-with-its-own-rules.accept.json` — app/src/lib.prvb (11, 12)
- `litmus-packages/foreign-boundary/import-that-calls-back.accept.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/import-with-a-bound.reject.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/kept-context.accept.json` — app/src/lib.prvb (7, 13, 14)
- `litmus-packages/foreign-boundary/lent-root-from-proverb.reject.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/loan-used-by-workers.accept.json` — app/src/lib.prvb (5, 10)
- `litmus-packages/foreign-boundary/marked-parameter-to-a-pool.reject.json` — app/src/lib.prvb (3, 6)
- `litmus-packages/foreign-boundary/mutable-borrowed-result.accept.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/names-collide.reject.json` — app/src/lib.prvb (4, 5)
- `litmus-packages/foreign-boundary/names-in-c.accept.json` — app/src/lib.prvb (3, 5, 6, 7)
- `litmus-packages/foreign-boundary/object-for-any-thread.accept.json` — app/src/lib.prvb (23, 28)
- `litmus-packages/foreign-boundary/one-thread-object-anywhere.reject.json` — app/src/lib.prvb (6)
- `litmus-packages/foreign-boundary/one-thread-object-on-its-thread.accept.json` — app/src/lib.prvb (6)
- `litmus-packages/foreign-boundary/option-as-parameter.reject.json` — app/src/lib.prvb (1)
- `litmus-packages/foreign-boundary/option-behind-a-borrow.reject.json` — app/src/lib.prvb (1)
- `litmus-packages/foreign-boundary/other-right-in-needs.reject.json` — app/src/lib.prvb (10)
- `litmus-packages/foreign-boundary/plain-values.accept.json` — app/src/lib.prvb (2, 4, 5, 6, 7, 8, 9)
- `litmus-packages/foreign-boundary/pointer-type-in-parentheses.accept.json` — app/src/lib.prvb (3, 5)
- `litmus-packages/foreign-boundary/posted-to-its-thread.accept.json` — app/src/lib.prvb (9, 13)
- `litmus-packages/foreign-boundary/proverb-object-by-value.reject.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/proverb-object-with-parameter.reject.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/proverb-object.accept.json` — app/src/lib.prvb (6, 7, 8, 9)
- `litmus-packages/foreign-boundary/result-with-error.accept.json` — app/src/lib.prvb (3, 5, 9, 10)
- `litmus-packages/foreign-boundary/right-as-parameter.reject.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/right-from-an-export.reject.json` — app/src/lib.prvb (10)
- `litmus-packages/foreign-boundary/root-by-exclusive-borrow.reject.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/roots-lent.accept.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/roots-taken.accept.json` — app/src/lib.prvb (5)
- `litmus-packages/foreign-boundary/slice-of-objects.reject.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/slices.accept.json` — app/src/lib.prvb (1, 2, 3, 4)
- `litmus-packages/foreign-boundary/thread-named-by-a-callback-alone.reject.json` — app/src/lib.prvb (5)
- `litmus-packages/foreign-boundary/two-threads-at-once.reject.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/type-parameter-by-value.reject.json` — app/src/lib.prvb (3)
- `litmus-packages/foreign-boundary/typed-context.accept.json` — app/src/lib.prvb (4, 9)
- `litmus-packages/foreign-boundary/wide-integer.reject.json` — app/src/lib.prvb (1)
- `litmus-packages/foreign-boundary/window-carried-by-workers.accept.json` — app/src/lib.prvb (16, 21)
- `litmus-packages/foreign-boundary/window-on-its-thread.accept.json` — app/src/lib.prvb (17, 18)
- `litmus-packages/foreign-boundary/window-used-by-workers.reject.json` — app/src/lib.prvb (16, 21)
- `litmus-packages/module-specs/extern-declared.accept.json` — app/src/lib.prvb (2, 5)
- `litmus-packages/module-specs/extern-private.accept.json` — app/src/lib.prvb (5)
- `litmus-packages/module-specs/extern-struct-open.reject.json` — app/src/lib.prvb (2, 5)
- `litmus-packages/module-specs/public-extern-in-child-module.reject.json` — app/src/lib.prvb (4)
- `litmus-packages/packaging/own-library-c-exposure.accept.json` — app/src/lib.prvb (2), app/src/bin/tool.prvb (1)
- `litmus-packages/packaging/own-library-c-transitive.accept.json` — app/src/bin/tool.prvb (1), storage/src/lib.prvb (2)
- `litmus-packages/packaging/own-library-c-transitive.reject.json` — app/src/bin/tool.prvb (1), storage/src/lib.prvb (2)
- `litmus-packages/references-with-lifetimes/callback-returns-a-reference.accept.json` — app/main.prvb (3, 7)
- `litmus-packages/references-with-lifetimes/context-with-a-borrow-kept.reject.json` — app/main.prvb (5, 9)
- `litmus-packages/references-with-lifetimes/context-with-a-borrow.accept.json` — app/main.prvb (3, 7)
- `litmus-packages/references-with-lifetimes/lifetime-of-an-import-in-a-callback.reject.json` — app/main.prvb (3)
- `litmus-packages/surface-grammar/signatures.accept.json` — app/src/lib.prvb (8)

## Other Proverb inputs (45)

- `compiler/crates/driver/tests/elab-ui/extern/app/main.prvb` — 2, 3, 4, 8, 9, 10, 11, 13, 14, 17
- `compiler/crates/syntax/tests/ui/repr.prvb` — 27, 34, 37
- `compiler/crates/testkit/tests/source-runs/implementations-behind-pointers.prvb` — 30, 31, 68
- `compiler/crates/types/tests/ui/callbacks/app/main.prvb` — 2, 3, 4, 9, 16, 17, 18, 19, 34, 35, 36, 37
- `compiler/crates/types/tests/ui/declared-alignment/app/main.prvb` — 39
- `compiler/crates/types/tests/ui/extern/accepted/main.prvb` — 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31
- `compiler/crates/types/tests/ui/extern/rejected/main.prvb` — 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 44, 46, 47, 48, 49, 50
- `compiler/crates/types/tests/ui/foreign-argument/app/main.prvb` — 64, 68, 70
- `compiler/crates/types/tests/ui/function-pointers/app/main.prvb` — 10, 23, 39
- `compiler/crates/types/tests/ui/thread-crossing/app/main.prvb` — 13, 16, 24, 32, 35
- `compiler/crates/types/tests/ui/unused-names/app/main.prvb` — 38
- `perf/runtime/ackermann/idiomatic.prvb` — 21
- `perf/runtime/ackermann/optimized.prvb` — 2
- `perf/runtime/candidates/ackermann-loop.prvb` — 2
- `perf/runtime/candidates/ackermann-unrolled.prvb` — 1
- `perf/runtime/candidates/collatz-ctz.prvb` — 33
- `perf/runtime/candidates/fibonacci-doubling.prvb` — 23
- `perf/runtime/candidates/fibonacci-iterative.prvb` — 1
- `perf/runtime/candidates/fibonacci-pairs.prvb` — 1
- `perf/runtime/collatz/idiomatic.prvb` — 1
- `perf/runtime/collatz/optimized.prvb` — 2
- `perf/runtime/fibonacci/idiomatic.prvb` — 14
- `perf/runtime/fibonacci/optimized.prvb` — 1
- `perf/runtime/option-match/layout.prvb` — 32
- `perf/runtime/option-match/options.prvb` — 10, 19, 28
- `spikes/leveldb-migration/leveldb/db/dbformat.prvb` — 8, 14, 26
- `spikes/leveldb-migration/leveldb/db/filename.prvb` — 6, 43
- `spikes/leveldb-migration/leveldb/db/log_reader.prvb` — 7, 16
- `spikes/leveldb-migration/leveldb/db/log_writer.prvb` — 69
- `spikes/leveldb-migration/leveldb/db/write_batch.prvb` — 29, 35
- `spikes/leveldb-migration/leveldb/table/block.prvb` — 9, 15, 40, 74, 142, 157, 164
- `spikes/leveldb-migration/leveldb/table/block_builder.prvb` — 42, 58, 65, 84, 105, 109, 122
- `spikes/leveldb-migration/leveldb/table/filter_block.prvb` — 54, 66, 92, 105, 123, 148, 154, 194, 201
- `spikes/leveldb-migration/leveldb/table/format.prvb` — 7, 14, 22, 32, 37
- `spikes/leveldb-migration/leveldb/util/bloom.prvb` — 22, 42
- `spikes/leveldb-migration/leveldb/util/coding.prvb` — 23, 29, 34, 53, 74, 90, 106, 112
- `spikes/leveldb-migration/leveldb/util/comparator.prvb` — 5, 32
- `spikes/leveldb-migration/leveldb/util/crc32c.prvb` — 23
- `spikes/leveldb-migration/leveldb/util/hash.prvb` — 4
- `spikes/leveldb-migration/leveldb/util/logging.prvb` — 5, 23, 30, 69
- `spikes/rust-generics/rayon/src/main.prvb` — 11, 12, 14, 22, 23, 25, 26, 27
- `spikes/rust-generics/rust-in-proverb/src/main.prvb` — 6, 39, 40, 41
- `spikes/rust-generics/serde/src/main.prvb` — 15, 69, 70, 71
- `spikes/rust-generics/values/src/main.prvb` — 6, 28, 29, 30
- `std/test.prvb` — 54

## Chapters (19)

- `spec/02-types.md` — types.struct, types.array
- `spec/04-functions.md` — fn.pointer.extern
- `spec/09-memory.md` — mem.layout
- `spec/11-trust-and-c.md` — trust.layout, trust.abi, trust.abi.definition, trust.abi.values, trust.abi.type, trust.abi.type.export, trust.abi.pointer, trust.abi.callback, trust.abi.call, trust.abi.export, trust.abi.foreign
- `spec/111-proposed-fixed-layouts.md` — layout.repr, layout.repr.c, mem.recast
- `spec/115-proposed-foreign-boundary.md` — introduction, foreign.value, foreign.value.struct, foreign.value.enum, foreign.borrow.result, foreign.own, foreign.result, foreign.result.right, foreign.callback, foreign.callback.generic, foreign.callback.type, foreign.callback.pointer, foreign.roots, foreign.roots.import, foreign.thread.current, foreign.thread.send, foreign.thread.other, foreign.thread.object, foreign.names, foreign.caller, foreign.definition, foreign.report, pkg.native.link
- `spec/13-core.md` — core.syntax.types, core.check.fn-address, core.check.call-pointer
- `spec/134-proposed-threads.md` — thread.current, asm.instr.atomic
- `spec/135-proposed-contracts-as-parameters.md` — fn.contract.sugar, fn.accessor.mixed
- `spec/150-proposed-waiting-and-fibers.md` — perm.suspend, ops.using.needs
- `spec/166-proposed-exact-types.md` — mach.type
- `spec/18-proposed-fungible-contracts.md` — fn.entry.roots
- `spec/212-proposed-spare-values.md` — introduction
- `spec/227-proposed-references.md` — refs.fn-pointer.extern, core.check.fn-address.lifetime
- `spec/23-trait-values.md` — gen.some.position
- `spec/243-proposed-const-fn.md` — const.fn
- `spec/30-proposed-surface-grammar.md` — syntax.lex.names, syntax.fn, syntax.data, syntax.type, syntax.stmt
- `spec/51-proposed-module-specs.md` — mod.spec.items, mod.spec.restate, mod.spec.private
- `spec/60-proposed-floats.md` — ops.float.env
