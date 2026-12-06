# Improved Borsuk Upper Bounds in Low Dimensions

**Area:** Discrete geometry.  
**Problem:** How many strictly smaller-diameter pieces suffice for a bounded set in dimensions 6 and 8–20?  
**Result:** At most 30 in dimension 6, and at most 79, 145, 275, 533, 1047, 2073 and 4123 in dimensions 8–14, and at most 6085, 11233, 20737, 39457, 75077 and 145769 in dimensions 15–20, improving [Tolmachev (2026, Table 1)](https://arxiv.org/html/2611.16775v1#S1).  
**Status:** Unconditional upper bounds for arbitrary bounded sets of positive diameter, not exact values. No new bound in dimensions 4, 5 or 7. The acute construction improves Tolmachev’s general formula for every dimension at least 20.

Alexey Kravatskiy · 6 December 2026

[PDF](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex) · [9–14D checks](verify.py) · [6D checks](verify-six.py) · [Acute block checks](verify-acute.py)

Theorems 1 and 2 give the bounds in dimensions 8–14. Theorem 3 gives the new bound in dimension six. Theorem 4 gives the acute angular construction and the bounds from dimension 15 onward. Run the Python files to check the parameter inequalities by exact rational arithmetic.
