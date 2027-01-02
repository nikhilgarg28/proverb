`spawn_scoped` (rule `thread.scoped`), first version, 2026-12-31. Base: branch claude/atomic-links.

- std-job-with-given-type.patch checks. The job is a `Closed` type J, and what it is given is `J::Given<k>`, so its types name `k` and no other key without a new compiler rule. It costs two erased trusted functions.
- It can't run: erasure refuses any struct with an associated type of its parameter as a field (struct-with-associated-type-field.prvb, P0300 "an associated type with no implementation"), because run-time types carry no evidence (erase/src/chapter13/link.rs, `runtime_type`).
- The form of the accepted rule, `ScopedJob<k>` on the job's own struct, avoids that, but then "names `k` and no other open name" needs a bound that the language doesn't have yet.
- A function with a lifetime parameter has no function pointer (P0226), so the thread's entry goes through `Job` for a wrapper type.
