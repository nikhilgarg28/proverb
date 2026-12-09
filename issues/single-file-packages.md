# Single-file packages

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0026 on 2026-12-09, recorded on PR #130
- **Blocks:** RFC 0026; removing the compiler's loose-source mode
- **Rules:** `pkg.script`, `pkg.script.frontmatter`, `pkg.script.manifest`, `pkg.script.modules`, `pkg.script.lock`, `pkg.root`

## Question

Without a Proverb.toml the compiler reads source in a legacy mode where a
module is a directory and `mod` is rejected. The owner asked (2026-12-09)
to remove that mode and adapt Rust's single-file scripts.
[RFC 0026](../design/rfcs/0026-single-file-packages.md) is the proposal.
Its choices, all decided:

| # | Question | Decision |
|---|---|---|
| S1 | May a script be a library, checked without `main`? | No, as in Rust: a script is an executable and needs `main`. Single-source litmus examples get an empty `main` |
| S2 | Is a file inside a package, given by path, part of that package? | No, as in Rust: a file given by path is a script wherever it is |
| S3 | Where is a script's lock file? | In a per-user cache keyed by the script's path, as Cargo puts it in the target directory |
| S4 | The frontmatter fence | `---proverb` .. `---` |
| S5 | May the frontmatter declare `[cfg]` and `[features]`? | Yes |

## Log

### 2026-12-09, RFC 0026

The owner asked to remove the manifest-free directory mode and to design
single-file scripts after Rust's. Recommendations were given for S1 to S5
beside Rust's choices; the owner chose Rust's rule for S1 and S2,
`---proverb` for S4, and the recommendations for S3 and S5. RFC 0026
drafted.

### 2026-12-09, accepted

The owner accepted RFC 0026 (2026-12-09, 03:46 UTC) together with RFCs
0025, 0026 and 0027, with no further decision.
