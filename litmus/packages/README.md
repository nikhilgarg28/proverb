# Package-operation scenarios

`cases.toml` contains decided examples for chapter 17 and its changes to
chapter 16. These describe package operations, source graphs, discovery
responses, and build behavior. They are not Proverb source programs, and
must not be passed to the Proverb parser as if they were.

Each `[[case]]` has:

| Field | Meaning |
|---|---|
| `id` | Stable name of the case |
| `rules` | Rule identifiers pinned by this case |
| `given` | Shared input and assumptions |
| `accept` | Permitted operation or required successful outcome |
| `reject` | Neighboring forbidden operation or outcome |
| `reason` | The specific rule boundary, with other inputs unchanged |

A rejected case changes one relevant condition from its accepted neighbor.
For an output constraint such as cache invalidation or timing, it is the
implementation's proposed behavior that is accepted or rejected, not a
source program. Unless a case says otherwise, package source is well-formed,
checks normally, and all unrelated inputs are available. Symbolic commits,
digests, and versions denote distinct concrete fixture values; they are not
valid wire encodings by themselves.

These examples have not been executed by a package manager. The repository
tools currently inspect only `.prvb` examples, so they do not count this
coverage or protect these expectations automatically. The
[implementation task](../../issues/package-management-implementation.md)
requires an artifact runner and coverage/expectation-guard support. A format
audit can check TOML validity, unique IDs, rule citations, and the presence
of both neighbors, but cannot establish the specified behavior.

Citation coverage is not clause coverage: a case naming a rule does not
exercise every condition in its paragraph. Remaining decisions have examples
in their issues, not fabricated decided outcomes in this file. Compatibility
cases now identify concrete consumers or interface implementations that
would stop checking after a declaration change; they do not presume a tool
that validates a publisher's advertising. The future runner must materialize
those source contexts and manifest graphs as actual directory fixtures.
