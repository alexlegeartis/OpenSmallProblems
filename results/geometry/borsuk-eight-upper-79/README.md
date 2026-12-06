# Borsuk Upper Bounds in Dimensions Eight through Fourteen

**Area:** Discrete geometry.  
**Problem:** How many strictly smaller-diameter pieces suffice for a bounded set in dimensions 8–14?  
**Result:** For dimensions 8, 9, 10, 11, 12, 13 and 14 the bounds are 79, 145, 275, 533, 1047, 2073 and 4123, improving [Tolmachev (2026, Table 1)](https://arxiv.org/html/2611.16775v1#S1).  
**Status:** Unconditional upper bounds for arbitrary bounded sets of positive diameter; the exact Borsuk numbers remain open.

Alexey Kravatskiy · 6 December 2026

[PDF](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex) · [Exact parameter checks](verify.py)

Theorem 1 gives the bound in dimension eight. Theorem 2 extends the construction to dimensions nine through fourteen. Run `python3 verify.py` to check the second parameter table with exact rational arithmetic.
