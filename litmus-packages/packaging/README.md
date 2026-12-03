# Consolidated packaging cases

RFC 0006 paper manifest, graph and acquisition boundaries. The parent fixture
format applies. Proverb.toml files are concrete proposed inputs; source files
are parsed where supported. remote.json and scenario.txt represent a deterministic
fake discovery/Git/runner service for a future fixture runner, never network calls
performed by repository checks. Symbolic commits/digests in those scenario records
stand for distinct fixture objects; they are not the unresolved lock wire format.

Operational accept cases include explicit forbidden observations so a future
runner can fail if it resolves/builds an unrelated crate, follows a moved tag,
ignores integrity, skips proof checking or invalidates everything on a body edit.
They are not compile-reject cases. No semantic, network or cache outcome has been
executed. A later runner must materialize the inputs and demonstrate mutations.
