# Try-block paper cases

These virtual single-package trees belong to accepted RFC 0002 and to
RFC 0098, which replaces its `view` with `took` and `made`. The
`unparsed` map marks only sources that need the new try-block grammar.
Other files are parsed for syntax; this repository's compiler does not
execute an expected semantic verdict or proof until PR #440 merges. The
future std::ops::Try protocol and its standard implementations are those
specified by the RFCs, not the current std files.

Each custom-carrier case includes its implementation source. The law
rejections change one mapping in that implementation; all user types still
undergo ordinary ownership and contract checks. Cases use integer/unit
payloads or explicit Ticket values to avoid relying on container cleanup.

When `try` becomes reserved, migrate `reserved-keyword.reject.json` to the
parser diagnostic fixtures while preserving its rejection. It intentionally
uses a future keyword as an identifier; that is not pending grammar.
