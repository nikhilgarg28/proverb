# Evidence needed before a declaring macro runs

- **Kind:** decision
- **Status:** closed
- **Closed by:** [Owner decision](../design/decisions/acyclic-derive-inputs.md) in PR #1280
- **Blocks:** resolving staging for local options and data attributes in RFC 0016
- **Rules:** `macro.fn.tier`, `macro.use.params`, `macro.use.options`, `macro.attr`

## Question

The declaring closure cannot depend on an implementation generated in the
same package. Yet a local options record needs its derived Structural law
before the macro can read it, including in literal-struct.accept.json.

Should checked library derives be available early solely to validate these
inputs, leaving other local generated implementations unavailable? Or
should the closure be allowed to rely on the results of any earlier
derive whose dependencies are acyclic? The first approach keeps the
restriction on user macro dependencies and matches the existing examples.

## Log

### 2027-01-01
Review of the staged compiler found that publishing all zero-option trait
derives on Literal types could expose unrelated generated implementations.

The owner chose to allow any earlier derive whose dependencies are
acyclic. The exception covers implementations from user derives as
well as library derives. Generated type names and pending function
handles retain their separate restrictions.
