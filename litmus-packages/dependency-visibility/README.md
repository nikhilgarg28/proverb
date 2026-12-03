# Dependency visibility cases

Paper cases consolidated from proposed RFC 0001 / PR #43 into RFC 0006 at the
owner's request. Original review history remains on that PR. Manifests now use
the consolidated casing/version and library roots; use replaces old import syntax.
The cases are not package-checker executions. Local directory instances are
distinct identities; filenames tokens-v1/v2 do not assert two coexisting versions
of one canonical distributed identity. New crate-edge/re-export boundaries live
alongside these inherited cases. The parent README defines the fixture format.
