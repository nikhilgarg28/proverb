"""Write the implementation spellings used by the experiment's C shim."""

import pathlib
import re
import sys

source = pathlib.Path(sys.argv[1]).read_text()
resolve = re.search(
    r"^static inline (\w+) (pv_fn\d+_\w+_resolve)\((\w+)\s+\*\s*kinds\b",
    source,
    re.MULTILINE,
)
if not resolve:
    sys.exit("could not find the resolver's implementation signature")
result, function, slice_type = resolve.groups()
some = re.search(rf"^#define ({result}_(v\d+_Some)) UINT32_C\(\d+\)", source, re.MULTILINE)
if not some:
    sys.exit("could not find Option::Some in the resolver's result type")
tag, member = some.groups()
pathlib.Path(sys.argv[2]).write_text(
    f"#define SCOPES_RESOLVE {function}\n"
    f"#define SCOPES_RESULT {result}\n"
    f"#define SCOPES_SLICE {slice_type}\n"
    f"#define SCOPES_SOME {tag}\n"
    f"#define SCOPES_VALUE payload.pv_{member}.f0\n"
)
