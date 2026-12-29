# Seeding a HashMap from the runtime

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner decision in `design/decisions/hash-map-needs-random.md`
- **Blocks:** automatic randomized construction with an unpredictable key
- **Rules:** `gen.std.map`, `fn.entry.roots`, `sim.repeat`, `trust.import.roots.direct`

## Question

Once the runtime provides entropy, should the ordinary map constructor
require an explicit source of randomness, or should the runtime supply
a per-map key automatically?

The [replay decision](../design/decisions/rfc-0151-accepted.md) requires
the seed of a simulation to determine map seeding. A direct OS call from
a constructor would bypass that decision. RFC 0019 (PR #115) proposes
`Random` for host entropy. The [entry grant](../design/decisions/std-start-builds-the-roots.md)
does not yet provide it.

1. Accept an explicit fallible source. The application or driver can
   supply independent keys or replay them. Keep deterministic construction
   available for trusted data.
2. Make the default constructor require a random capability when available.
   Existing callers must thread the capability and handle failure.
3. Seed a runtime-managed generator at startup and derive each map key
   from it. Specify startup failure, concurrent construction, process
   duplication and replay before relying on implicit state.

Never fall back silently to a public or constant key on entropy failure.

## Log

### 2026-12-29, keyed maps

The current runtime grants Abort, Heap and Globals. Supplying key
material explicitly requires no new host import or trusted operation.

### 2026-12-29, owner answer

Use option 2. Once the permission is implemented, default construction
requires `Random`. This decision leaves the entropy failure API for the
runtime work. It grants no new host access today.
