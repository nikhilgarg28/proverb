# Readable Rust output (RFC 0248, accepted)

2027-01-02

Proverb previously emitted source only for C. A checked package can now
request a Cargo workspace with `proverb build --emit rust`. External
declarations name their language. Write `extern "C"` for the former
bare `extern`. A Rust entry can use Rust types and must protect proved
facts against safe callers. A test unwind can expose a partial update.
Memory safety still holds. See [chapter 248](../spec/248-proposed-rust-output.md)
for the rules. The compiler work and spelling migration follow separately.
