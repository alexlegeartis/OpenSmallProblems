# Improved Borsuk Upper Bounds in Low Dimensions

**Area:** Discrete geometry.  
**Problem:** How many strictly smaller-diameter pieces suffice for a bounded set in dimensions 6–20?  
**Result:** At most 30 and 44 in dimensions 6 and 7, and at most 79, 145, 275, 533, 1047, 1937 and 3433 in dimensions 8–14, and at most 6085, 11233, 20737, 39457, 75077 and 145769 in dimensions 15–20, improving [Tolmachev (2026, Table 1)](https://arxiv.org/html/2611.16775v1#S1).  
**Status:** Unconditional upper bounds for arbitrary bounded sets of positive diameter, not exact values. No new bound in dimensions 4 or 5. The acute construction improves Tolmachev’s general formula for every dimension at least 20.

Alexey Kravatskiy · 6 December 2026

[PDF](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex) · [9–14D checks](verify.py) · [6D checks](verify-six.py) · [Acute block checks](verify-acute.py) · [7D proof appendix](proof-seven.pdf) · [7D exact checkers](verify-seven/) · [Lean: dimensions 6–20](lean/README.md)

Theorems 1 and 2 give the bounds in dimensions 8–14. Theorem 3 gives the new bound in dimension six. Theorem 4 gives the acute angular construction and the bounds from dimension 15 onward. Theorem 5 gives the seven-dimensional bound. Run the Python files to check the parameter inequalities by exact rational arithmetic.

Lean checks the bound in every dimension from 6 to 20. In dimension 7, the [full replay](lean/seven-full/README.md) proves that any set of diameter at most one splits into at most 44 parts of uniformly smaller diameter than one, with no external geometric input. The proofs in dimensions 6 and 8–20 take the published Jung–Lassak placement theorem as an explicit input.
