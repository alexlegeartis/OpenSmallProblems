# An Exact Turán Theorem for Harmonic Distance Weights

**Result:** For graphs with no clique of size $q+1$, the unique minimizer of harmonic missing-edge weight has parts equal to the residue classes modulo $q$. The result holds on a line and on a cycle when $q$ divides its length.

**Scope:** Exact graph minimum; gives a lower bound for partially blocked visibility on convex point sets. Geometric attainability is separate.

**Proof date:** 8 December 2026.

- [Proof](solution.md)
- [Article](note.pdf) ([LaTeX source](note.tex))
- [Exact small-order check](check.cjs), run with `node check.cjs`
- [Lean formalization](lean/README.md): both graph minima, uniqueness, exact values, and the blocker-count implication from the charge estimate.
