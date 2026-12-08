# Covering radii of non-hollow simplices and a counterexample to an equality conjecture

**Area:** Convex geometry  
**Problem:** [Codenotti–Santos–Schymura (2019/2022), Conjectures C and A](https://arxiv.org/pdf/1903.02866#page=4). Does discrete surface area bound the covering radius of a simplex? Do the proposed direct sums exhaust the polytopes attaining $d/2$?  
**Result:** The discrete surface-area bound holds in all dimensions. A lattice $12$-simplex with covering radius $6$ refutes the proposed classification at equality.  
**Status:** Unconditional proof of C and counterexample to the equality clause of A. The numerical bound and the covering-minimum formula in B hold.  
**Proof date:** 8 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Exact check of the example](check.cjs)

Run `node check.cjs` to check the residue partition, last-covered point, and terminality arithmetic. The analytical bound and the connection to the example are proved in the note.

## Lean replay

Lean checks both main results: the chord-form covering inequality in all dimensions (Theorem 1), and the full 12-dimensional counterexample to the proposed equality classification (Theorem 3). Both declarations use Mathlib only. [Exact statements, scope, and replay](lean/README.md).
