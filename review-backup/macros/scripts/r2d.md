**Second review from Nikhil's Claude, at 56973d8c25.** `universal` is gone, and blanket impls now point to RFC 0244. Two things remain in the design PR:

1. **The kernel change isn't stated.** The summary says `str.bytes()` needs "no equality axiom or trusted macro expansion". It does need a new trusted kernel rule: an accessor may return a shared `str` as `[u8]`. Please say so, and move `str.bytes()` with its kernel rule to a PR of its own.
2. **It conflicts with main** and needs a rebase.

The design describes one evaluator for all macro code, and I think that is right. #1281 doesn't do that yet: enum macros that return items, and function generators, are matched by shape. Details are in my review there. Please change the build to match the RFC, not the other way round.
