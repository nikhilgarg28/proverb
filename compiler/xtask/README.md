# Repository tooling

`cargo xtask check` validates repository artifacts; it does not establish
that a proposed source program compiles or runs. `repo.rs` reads rules,
single-source examples and issues. `rfc.rs` checks numbered RFC metadata,
provenance, package-case structure and the RFC-specific PR guards.

Use `cargo test -p xtask` for these checks' regression tests. Tests should
show both a valid artifact and the malformed/unauthorized variant that
must be caught. `cargo xtask context <rule>` includes package cases and RFC
status; `cargo xtask rfcs` lists the numbered records.

RFC package cases may mark individual sources `unparsed` with a reason
while a proposed grammar awaits implementation. The checker reports these
as pending and rejects stale markers once the source parses. Metadata and
expectation-change guards still apply; this does not implement a grammar.

`pr-check` compares committed HEAD with its merge base. Its structural
errors always fail, even with `--allow-expectation-changes`. That flag
allows only the separately reported expectation changes; CI supplies it
when the owner's `expectation-change` label is present.

Type-reference comparison runs the same corpus at pointer widths 32 and 64
in separate batches. Each input serializes the selected standard libraries
once, not once per program. Skip entries retain signature comparison by
default; an optional `include_root` flag reports a signature that is itself
unsupported. All omissions are counted. This comparison is not a proof of
source-to-core preservation.
