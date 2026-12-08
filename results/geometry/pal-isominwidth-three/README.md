# A Circumcontact Bound for the Three-Dimensional Pál Problem

**Question:** What is the least possible volume of a three-dimensional convex body with minimum width $w$?

**Answer:** The volume is at least $569w^3/2500=0.2276w^3$, 2.42% above [Bezdek’s $2w^3/9$](https://arxiv.org/abs/0903.4637), Theorem 6.2 and Remark 6.3.

**Scope:** Unconditional lower bound for all convex bodies in Euclidean three-space. The minimum and its minimizer remain open. The proof uses a tetrahedron of circumcontacts, then certifies a two-variable inequality by exact interval arithmetic. It improves the [previous inball-contact bound](https://github.com/alexlegeartis/OpenSmallProblems/tree/a41a9a8277c7a5236503b158858cd53147c4cfd5/results/geometry/pal-isominwidth-three) of approximately $0.227091w^3$.

**Date:** 8 December 2026

[PDF](note.pdf) · [Proof](solution.md) · [LaTeX source](note.tex) · [Exact verifier](verify.cjs) · [Independent rational checker](independent.py) · [Lean](lean/README.md).
