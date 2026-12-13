# Jitter libraries

The standalone engine targets Linux x86-64 with LLVM 19. The compiler and the
fixture CLI consume this library. The demo language is behind the demo feature.
The independent jitter-store crate provides the shared transactional store
without an LLVM dependency. Keep one handle per private cache directory and
pass clones to the compiler and the object service. A stored artifact is
usable only after the owning stage validates its inputs.

Run the engine and store unit tests here and run the application, integration
tests and experiments from the Jitter spike directory.
