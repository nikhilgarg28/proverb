# Decisions recorded during the subset build ([RFC 0074](../design/rfcs/0074-subset-build-decisions.md))

2026-12-13

- The owner accepted a record of the rule changes made during the subset
  build: `types.class.copy`, `types.slice`, `core.check.len`,
  `values.match.move`, `values.open.join`, `core.check.join`,
  `core.check.drop-def`, `core.check.accessor-def`, `core.check.select`,
  `core.check.trait`, `core.ctx`, `core.syntax.decls` and
  `core.syntax.terms`. Each row cites the decision behind it. New with
  the acceptance: Core `select` reads a union's variant by value.
