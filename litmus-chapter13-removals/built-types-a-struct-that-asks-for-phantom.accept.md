# A runtime argument fails the Phantom bound

RFC 0230 requires a type argument for a `Phantom` parameter to have no
runtime representation. The old acceptance recorded a gap in the checker.
The same program now rejects `Keep<bool>` under `core.check.instance`.
The exporter writes it as `built-types-a-struct-that-asks-for-phantom.reject`.
