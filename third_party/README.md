# Gravel

The compiler and Jitter use the library from
[Gravel PR 5](https://github.com/nikhilgarg28/gravel/pull/5), commit
`ca3dea641596443eb87d90625ea2434b311574d87b7db4cef0b0e6e8b44e21a3`.
Cargo 1.100.1 reports an unknown remote object format for the upstream
SHA-256 Git repository. The published 0.1.0 API predates independent
puts and lazy startup. Switch the dependency to a published version
when it contains those APIs.

The vendored `src`, `LICENSE` and `README.md` are unchanged. The manifest
retains the library, features and normal dependencies. It omits benchmarks
and dev dependencies and declares an independent workspace. Keep changes
to Gravel upstream. To check a refresh, check out the desired upstream
commit, compare the library and manifest and rerun the store and
[incremental tests](../perf/README.md#incremental-regression-suite).

```sh
diff -ru ../gravel/src third_party/gravel/src
diff -u ../gravel/Cargo.toml third_party/gravel/Cargo.toml
(cd jitter && cargo test --locked -p jitter-store --features gravel)
```
