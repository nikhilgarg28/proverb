# Only the programmer introduces a case split on an enum or struct value

- **Aliases:** —
- **Date (UTC):** 2026-12-19
- **Rules or area:** search, Core
- **Source:** Owner direction on PRs #310 and #311
- **Serves:** P3
- **Recorded in:** RFC 0076, logic.hole.fact, core.syntax.terms
- **Audit:** —

Search may use a known constructor, including the equation introduced by
a written match arm. It never enumerates unknown constructors to fill a
hole. This replaces the automatic splitting part of D74. Its dependent
Core eliminator stands. The programmer can prove a common guarantee once
and expose it with `gives`.
