# Multiscale Colorings with Few Monochromatic Sums

**Area:** Additive combinatorics.  
**Problem:** [Green’s Problem 25 (2024), p. 15](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=15). How many colors are needed to partition [N] so that fewer than N/10 integers are sums of two distinct elements of one color?  
**Result:** For all sufficiently large N, exp(O((log N)^(4/5) log log N)) colors suffice. The proof gives a quantitative tradeoff between the number of colors and the size of the union of restricted sumsets.  
**Status:** Upper bound on the counterexample threshold. A matching lower bound remains open.

Alexey Kravatskiy · 6 December 2026

[PDF](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex)

## Lean formalization

[Lean checks the complete theorem in this note](lean/README.md), including the asymptotic palette bound and the count of restricted sums. It uses Mathlib only. A matching lower bound for Green’s Problem 25 remains open.
