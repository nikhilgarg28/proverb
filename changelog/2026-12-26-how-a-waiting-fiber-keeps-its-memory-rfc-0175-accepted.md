# How a waiting fiber keeps its memory (RFC 0175, accepted)

2026-12-26

A function that may wait is cut into pieces, one after each call that may wait, and keeps what it still needs in the fiber's own block. A
waiting fiber then holds only that, and `std::fiber` can exist on every target. Nothing changes in the source language. Not built.
