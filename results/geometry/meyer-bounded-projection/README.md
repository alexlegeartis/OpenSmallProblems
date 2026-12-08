# The Polynomial Growth of Meyer's Bounded Projection Ratio

**Alexey Kravatskiy · 8 December 2026 · Asymptotic bounds**

**Question.** Mathieu Meyer asked at the [2013 AIM workshop on sections of convex bodies (§2)](https://aimath.org/pastworkshops/sectionsconvexproblems.pdf#page=2) how the largest possible minimum ratio between an oblique hyperplane projection and the corresponding central section grows with dimension.

**Answer.** For origin-symmetric convex bodies the worst-case ratio $M_n$ satisfies
$
 c\sqrt{\frac{n}{\log(n+1)}}\le M_n \le C\sqrt n.
$
Its polynomial exponent is exactly $1/2$. It is unbounded in dimension, and the theorem leaves a factor of order $\sqrt{\log n}$ between the bounds.

The lower construction uses [Ball's facet-area and frame lemmas](https://arxiv.org/pdf/math/9201204#page=13) and a finite symmetry group. The symmetry ensures that all central sections of the very same body are controlled in the position where its projections are large.

- [Proof](solution.md)
- [Article (PDF)](note.pdf) and [LaTeX source](note.tex)
