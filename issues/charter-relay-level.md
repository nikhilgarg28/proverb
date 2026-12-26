# Which declaration should bind the charter in the relay example?

- **Kind:** decision
- **Status:** open
- **Blocks:** the decided charter relay example under RFC 0159
- **Rules:** `logic.level.param`, `logic.level.arg`, `perm.charter`

## Question

[The example](../litmus/perm-charter/charter-relay.accept.prvb) uses only
`Piece`. Its helper `certify` must work for every `R: Charter`, including
`HeapStake`. It passes that type to `observe`, a method with its own
ordinary type parameter. The call violates the
[decision on RFC 0159](../design/decisions/generic-code-takes-records.md).

Moving the parameter to `CertifyDeed<R: Charter>` would keep the generic
relay and its result of 42. Each implementation would specify which
charters it supports. Keeping the program as written would require extending
the rule to allow a method to introduce a level parameter of its own.

## Log

### 2026-12-26, PR 864

The review identified this conflict. The decided example is unchanged.
