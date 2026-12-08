# A Direct 320/227 Bound for Circumscribed Quadrilaterals

**Question.** How small a quadrilateral is guaranteed to contain an arbitrary planar convex body? Kuperberg's 1983 conjecture proposes the sharp area ratio $3/\sqrt5$.

**Answer.** Every planar convex body $K$ is contained in a convex quadrilateral of area strictly less than $(320/227)|K|$. This improves Tanaka's posted $141/100$ bound; the sharp constant remains open.

**Result:** unconditional upper bound. **Date:** 8 December 2026.

- [Proof](solution.md)
- [Article (PDF)](note.pdf) and [LaTeX source](note.tex)
- [Exact rational checks](check.py), run with `python3 -B check.py`. The checker verifies the numerical inequalities in the proof, not the geometric lemmas.

