# A Curvature Improvement for Conway’s Thrackle Bound

**Question:** How many edges can a planar thrackle with $n$ vertices have?

**Answer:** At most $\lfloor\max\{6n/5,(256n-265\kappa)/206\}\rfloor$, with $\kappa=2$ for bipartite graphs and $\kappa=1$ in general. The leading coefficient improves from $87/70$ to $128/103$.

**Scope:** A general bound using [Filković’s 16-vertex exclusion](https://arxiv.org/abs/2612.01414v1) and [Song’s exclusion of a 17-vertex theta graph](https://arxiv.org/abs/2612.06932v1), both computer-assisted. The new argument uses no further search. Conway’s conjecture $m\le n$ remains open.

**Date:** 8 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [Arithmetic check](check_arithmetic.py) · [Lean formalization](lean/README.md)
