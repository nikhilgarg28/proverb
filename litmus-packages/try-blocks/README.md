# Try-block paper cases

These virtual single-package trees belong to proposed RFC 0002. The
`unparsed` map marks only sources that need the new try-block grammar.
Other files are parsed for syntax; no expected semantic verdict or proof
has been executed. The future std::ops::Try protocol and its standard
implementations are those specified by the RFC, not the current std files.

Each custom-carrier case includes its implementation source. The law
rejections change one mapping in that implementation; all user types still
undergo ordinary ownership and contract checks. Cases use integer/unit
payloads or explicit Ticket values to avoid relying on container cleanup.

When `try` becomes reserved, migrate `reserved-keyword.reject.json` to the
parser diagnostic fixtures while preserving its rejection. It intentionally
uses a future keyword as an identifier; that is not pending grammar.
