# Exact finite approximations for non-separable homothetic triangles

| | |
|---|---|
| **Area** | Convex geometry |
| **Problem** | Can exact finite positive triangle chains approximate the continuum model of [Lian–Xue–Yuan (2026), §7](https://arxiv.org/html/2609.06558v1#S7)? |
| **Result** | Finite chains approach every strict feasible continuum solution and one certified boundary point. The planar covering factor exceeds $1.06330832$. An explicit family of 9,003 triangles has factor above $1.06330361$. |
| **Scope** | Improves the exact comparator $250000000/235141779$ in Theorem 1.1 of the source. The global optimum is open. |
| **Proof date** | 7 December 2026 |

[PDF](note.pdf) · [Proof](solution.md) · [LaTeX](note.tex) · [Finite checker](verify-finite.cjs) · [Boundary checker](verify-boundary.cjs)

Use `node verify-finite.cjs` and `node verify-boundary.cjs` to reproduce both certificates. They need no nonstandard packages. The proof identifies exactly how the numerical enclosures are used.
