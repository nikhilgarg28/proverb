# The rules for Rust crates may change so that more of Rust can cross

- **Aliases:** —
- **Date (UTC):** 2027-01-01 00:57Z
- **Rules or area:** RFC 0228, RFC 0234, which is a draft
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "This is good - please do any spikes or investigations to see how far we can push. I'm happy to change any parts of the rfc so far if that allows us to cover larger subset of crossings while staying sounds", in reply to a design in which a program type keeps its bytes in Rust, and a Rust value lies in place in Proverb instead of behind a pointer
- **Serves:** more functions of Rust crates can be called, and the result is sound
- **Recorded in:** RFC 0234, issue `rust-type-parameters`
- **Audit:** decided is that RFC 0228 may change, and that soundness is the limit. The rules of RFC 0234 aren't accepted yet
