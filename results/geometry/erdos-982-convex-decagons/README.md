# Erdős's Pinned-Distance Conjecture for Convex Decagons

**Result:** Every strictly convex decagon has a vertex at five or more distinct distances from the other vertices. A regular decagon has exactly five from each vertex. The same sharp bound holds for eleven vertices by restriction to ten vertices.

**Scope:** Unconditional resolution of the ten- and eleven-vertex cases of Erdős #982. The general conjecture remains open.

**Proof date:** 8 December 2026.

- [Proof](solution.md)
- [Article](note.pdf) ([LaTeX source](note.tex))
- [Exact checker](verify.cjs) and [independent C++ checker](verify.cc).

Run the JavaScript version with Node.js. The other checker uses C++17 with GCC or Clang on a platform supporting 128-bit unsigned integers.
- [Lean formalization](lean/README.md): full Euclidean proof and sharpness for both sizes, only Mathlib.
