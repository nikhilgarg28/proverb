# Target assumptions

The selected pointer width and byte order travel with checked source and
core/erased artifacts. Source `usize`/`isize` retain nominal identity during
type checking and become concrete integers during elaboration. An emitted
artifact must not silently be retargeted. This module does not select an ABI,
provide cross toolchains or implement a dependency/build cache.
