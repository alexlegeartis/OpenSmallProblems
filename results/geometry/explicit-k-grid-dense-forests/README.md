# Explicit Planar Dense Forests from a Fixed Number of Grids

**Area:** Discrete geometry and Diophantine approximation.  
**Problem:** [Visibility of a union of grids (Shirandami, 2023, Problem 1.2)](https://link.springer.com/article/10.1007/s00209-023-03331-5). Can a specified number of grids achieve the generic visibility exponent by an explicit construction?  
**Result:** For any k ≥ 2, the note specifies k square lattices whose union, with any independent translations, has visibility of order at most ε raised to −(k+1)/(k−1). Four grids give O(ε⁻⁵⁄³).  
**Status:** Deterministic upper bound for a prescribed number of grids. The optimal exponent and the general Danzer problem remain open.

Alexey Kravatskiy · 6 December 2026

[PDF](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex) · [Finite-field check](verify.cjs) · [Lean: the full visibility theorem](lean/README.md)

Run `node verify.cjs` to replay the small finite-field checks, and `latexmk -pdf note.tex` to build the note.
