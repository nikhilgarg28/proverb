# Scope Needs cases

RFC 0006 companion spec patch. These are paper source cases, not compiler
passes. Generic functions assume the declared Scope contract so tests of
call/exit authority need no trusted fake collector. They do not implement a
timer or allocator. Missing/consumed/shared Needs are independent of the
entered token. Empty needs and nonempty mutable tuples are separate cases.

Runtime observation in separate-storage is a future model/runner requirement,
not an executed result. The erasure rule has no artificial source rejection:
its negative test is removing an effectful enter/exit and observing failure.
The concrete timer/allocator prototypes also need real storage constructors,
clock adapters and a proved implementation; RFC sketches omit those pieces.

Manifests follow the consolidated RFC 0006 Proverb.toml format, version 1.
