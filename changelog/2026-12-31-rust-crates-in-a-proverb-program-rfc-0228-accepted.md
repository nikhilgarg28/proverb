# Rust crates in a Proverb program (RFC 0228, accepted)

2026-12-31

- A package lists Rust crates in a table `rust` of its dependencies, and names their items with `use rust::regex::Regex;` (`rust.package`,
  `rust.names`). Cargo chooses the versions once for the program, and `Proverb.lock` keeps them (`rust.resolve`).
- The compiler makes the bridge, and rustc checks the lifetimes that Proverb is told (`rust.references.checked`). Each release of Proverb uses one
  version of Rust (`rust.toolchain`).
- Each call into Rust needs `&Rust`, all roots but `Suspend`, unless the Rust function states what it needs (`rust.rights`, `rust.rights.stated`).
- A call into Rust may stop its thread without `&mut Suspend`, as an exception to `suspend.foreign` (`rust.waits`). Async functions need it (`rust.async`).
- Building a program may run build scripts and macros of its Rust crates.
- A Rust function is left out if its types imply something about lifetimes that no argument shows (`rust.references.checked`), or if Rust could keep a
  borrow of a value that is copied at the call (`rust.references.copied`). A value that isn't `Send` in Rust stays on its thread (`rust.threads.stay`).
