# Code organization cases

RFC 0006 paper fixtures. No module, cfg or test verdict has been executed.
Unparsed entries identify source grammar pending implementation. Supported
syntax is parsed by the repository checker, which does not execute manifests.

The `app/scenario.txt` files describe future harness/cache observations.
Those accept cases mean the source program is accepted, even when running
one of its tests must report failure. They do not use a language rejection
to stand for an expected test failure. Their runtime requirements need a
real runner with mutation checks before implementation can claim support.

Manifest spelling is proposed by the RFC. Examples omitting selection
options use the normal build, empty user flags and no user key values;
annotated-test scenarios explicitly request unit/integration mode. False
cfg predicates do not exempt their source from syntax validation.

The packaging consolidation uses Proverb.toml with manifest-version = 1.
Existing cases in this proposed RFC were migrated; historical fixtures owned
by other RFCs retain their own proposed manifest notation.
