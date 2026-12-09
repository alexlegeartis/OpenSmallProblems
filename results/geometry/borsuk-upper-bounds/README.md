# Improved Borsuk Upper Bounds in Low Dimensions

**Area:** Discrete geometry.  
**Problem:** How many strictly smaller-diameter pieces suffice for a bounded set in dimensions 6–20?  
**Result:** At most 30 and 44 in dimensions 6 and 7, and at most 79, 145, 275, 533, 1047, 1937 and 3433 in dimensions 8–14, and at most 6085, 11233, 20737, 39457, 75077 and 145769 in dimensions 15–20, improving [Tolmachev (2026, Table 1)](https://arxiv.org/html/2611.16775v1#S1).  
**Status:** Unconditional upper bounds for arbitrary bounded sets of positive diameter, not exact values. No new bound in dimensions 4 or 5. The acute construction improves Tolmachev’s general formula for every dimension at least 20.

Alexey Kravatskiy · 6 December 2026

[PDF](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex) · [9–14D checks](verify.py) · [6D checks](verify-six.py) · [Acute block checks](verify-acute.py) · [7D proof appendix](proof-seven.pdf) · [7D exact checkers](verify-seven/) · [Lean: dimensions 6, 8–20 and three cases in 7D](lean/README.md)

Theorems 1 and 2 give the bounds in dimensions 8–14. Theorem 3 gives the new bound in dimension six. Theorem 4 gives the acute angular construction and the bounds from dimension 15 onward. Theorem 5 gives the seven-dimensional bound. Run the Python files to check the parameter inequalities by exact rational arithmetic.

Lean checks the 30-piece cover in dimension 6, every bound in dimensions 8–20, and the strict comparison with Tolmachev’s product formula. Jung–Lassak placement is the only external geometric input. In dimension 7, Lean verifies the 44-piece partition for any diameter-one set contained in an enclosing ball of radius at most 0.651, with no external geometric input. Lean also verifies the 44-piece partition for the middle-radius case with seven affinely independent boundary contacts whose convex hull contains the center, for radii from 0.651 through \(\sqrt{3/7}\). Lean also verifies the 44-piece partition for any diameter-one set whose least enclosing radius is at least 0.6576, without assuming contact data. The remaining case is the intermediate band with eight contacts in the affinely independent support of the center and least radius strictly between 0.651 and 0.6576.
