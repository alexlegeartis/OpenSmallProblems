# The rectangle Ramsey problem is equivalent to the Gyárfás–Lehel piercing conjecture

Alexey Kravatskiy · 8 December 2026

## Abstract

Two classical problems ask whether axis-parallel rectangles in the plane have a linear piercing-to-packing bound, and whether every family of \(n\) such rectangles has a pairwise intersecting or pairwise disjoint subfamily of size \(\Omega(\sqrt n)\). The piercing conjecture was known to imply the Ramsey conjecture. We prove the converse by showing that the diagonal Ramsey constant exactly determines the unweighted fractional packing gap. A rounding lemma of Rao, Eom, and Kim then gives the covering bound. Neither conjecture is resolved unconditionally here.

## 1. The two conjectures

Let \(\mathcal F\) be a nonempty finite family of nonempty, closed, bounded axis-parallel rectangles in the plane. Its packing number \(\nu\) is the maximum size of a pairwise disjoint subfamily; its piercing number \(\tau\) is the minimum number of points meeting every member. Write \(G\) for the intersection graph and \(n,\alpha,\omega,\chi\) for its order, independence number, clique number, and chromatic number.

- **Gyárfás–Lehel (1985):** Is \(\tau\le B\nu\) for an absolute \(B\)? This is Problem 4.3 of [1]. Wegner's stricter bound \(2\nu-1\) was disproved in 2026 [2].
- **Diagonal rectangle Ramsey conjecture:** Is \(\max\{\alpha,\omega\}\ge c\sqrt n\) for an absolute \(c>0\)? Larman, Matoušek, Pach, and Törőcsik [3, §4, Remark 4] conjectured this scale and observed that Gyárfás–Lehel implies it. Brass, Moser, and Pach record the diagonal conjecture as folklore [4, §9.7, Conjecture 5] and state \(\alpha\omega\ge c'n\) separately as an apparently stronger version. Tomon [5, §1.2] uses the piercing-to-Ramsey argument quantitatively. Rao, Eom, and Kim [6, Theorem 1.1] improve the general piercing estimate, but both conjectures remain open.

**Theorem 1.** These two conjectures are equivalent. A diagonal Ramsey constant \(c>0\) gives the piercing constant
$$
B=2c^{-2}\bigl[1+8\log(12e\,24^{1/4}c^{-2})\bigr].
$$
Conversely, a piercing constant \(B\) gives \(c=B^{-1/2}\).

## 2. The exact fractional bridge

Let \(\nu^*(\mathcal F)\) maximize \(\sum_R x_R\) subject to \(x_R\ge0\) and \(\sum_{R\ni p}x_R\le1\) at every point \(p\). One representative of each nonempty realized point-incidence pattern gives an equivalent finite program. Its dual optimum is the fractional piercing number \(\tau^*\), so \(\nu^*=\tau^*\le\tau\). Every clique has a common point, by the interval Helly property in each coordinate. The point constraints are therefore exactly the clique constraints. In particular, \(\alpha=\nu\), and the uniform weights \(1/\omega\) give \(n/\omega\le\nu^*\).

Two operations preserve the graph class. Disjoint unions are realized by translating bounded families far apart. Clique blow-ups replace each vertex by the prescribed number of copies, with complete adjacency within each copy group and between groups whose originals meet. Tiny distinct outward enlargements realize the copies as distinct rectangles: all original intersections survive, and all originally disjoint pairs of compact rectangles stay disjoint if the finitely many enlargements are sufficiently small.

**Theorem 2.** The following three global suprema are exactly equal:
$$
\sup_{\mathcal F}\frac{\nu^*(\mathcal F)}{\nu(\mathcal F)}
=\sup_G\frac{|V(G)|}{\alpha(G)\omega(G)}
=\sup_G\frac{|V(G)|}{\max\{\alpha(G),\omega(G)\}^2}.
$$

*Proof.* For the second equality, let \(a=\omega(G)\) and \(b=\alpha(G)\). Replace each vertex by a clique of \(b\) copies, then take \(a\) disjoint copies of the resulting graph. The new graph has \(nab\) vertices and both extremal numbers equal \(ab\); its diagonal ratio is exactly \(n/(ab)\). The reverse inequality follows from \(\max(a,b)^2\ge ab\).

For the first equality, \(n/\omega\le\nu^*\) gives one inequality. For the other, choose an optimal rational fractional packing \(x_R=m_R/M\), possible because the feasible polytope is rational and bounded. Replace \(R\) by a clique of \(m_R\) copies, omitting zero weights, to get a rectangle graph \(H\). A clique in \(H\) projects to a clique of \(G\) and has size at most \(M\), by the original clique constraints. An independent set in \(H\) projects injectively to disjoint rectangles. Thus
$$
|V(H)|=M\nu^*,\qquad \omega(H)\le M,\qquad \alpha(H)\le\nu.
$$
The product ratio of \(H\) is at least \(\nu^*/\nu\), as required. ∎

*Proof of Theorem 1.* A diagonal constant \(c\) bounds the right-hand supremum by \(c^{-2}\). Hence \(\tau^*\le c^{-2}\nu\) for every family and all its subfamilies. Apply Rao–Eom–Kim [6, Lemma 3.3] with constant \(g=c^{-2}\) and \(\rho=\theta=1/2\) to get
$$
\tau\le 2\tau^*[1+8\log(12e\,24^{1/4}c^{-2})]\le B\nu.
$$
The rounding lemma is the result of [6]. The converse is the 1994 argument: \(n/\omega\le\nu^*\le\tau\le B\nu=B\alpha\), and hence \(\max(\alpha,\omega)\ge\sqrt{n/B}\). ∎

## 3. Consequences

**Linear coloring.** Since \(n\le\chi\alpha\), the conjectured linear bound \(\chi\le C\omega\) implies Gyárfás–Lehel with \(B=2C[1+8\log(12e\,24^{1/4}C)]\). Asplund and Grünbaum [7] proved the historical quadratic bound; the known bound is \(O(\omega\log\omega)\) [8, 9]. The connection between coloring and the clique-constrained packing program already appears in [8].

**Quantitative Ramsey bound.** The existing fractional estimate \(\tau^*\le A\nu\log\log(e^e+\nu)\), recorded by Rao–Eom–Kim [6, Theorem 2.1], gives
$$
\max(\omega,\alpha)\ge\sqrt{\frac{n}{A\log\log(e^e+n)}}.
$$
This immediate fractional-LP consequence is stronger than the \(\Omega(\sqrt n/\log\log n)\) planar guarantee discussed in [5, §1.2].

**Weak nets.** Suppose \(\tau\le B\nu\), and fix a finitely supported probability measure. Replace each rectangle of mass at least \(0<\varepsilon\le1\) by the bounding box of the support points it contains. The resulting family is finite and has packing number at most \(1/\varepsilon\), because disjoint members each have mass at least \(\varepsilon\). Piercing this family gives a weak \(\varepsilon\)-net of size at most \(B/\varepsilon\). This addresses the linear weak-net question discussed by Green [10, Problem 76] and implies the half-size question with an unspecified threshold of Pach and Tardos [11, Problem 5]. It does not establish Green's specific threshold of \(1000\) from an unspecified \(B\).

## References

1. A. Gyárfás and J. Lehel, [Covering and coloring problems for relatives of intervals](https://users.renyi.hu/~gyarfas/Cikkek/23_GyarfasLehel_CoveringAndColoringProblemsForRelativesOfIntervals.pdf#page=9), *Discrete Math.* **55** (1985), 167–180.
2. D. Ajwani, R. Gajjala, R. Raman, and S. Ray, [Counterexamples to Wegner's conjecture for rectangles](https://arxiv.org/abs/2606.17854), arXiv:2606.17854 (2026).
3. D. Larman, J. Matoušek, J. Pach, and J. Törőcsik, [A Ramsey-type result for convex sets](https://www.renyi.hu/~pach/publications/larmanramsey.pdf#page=8), *Bull. London Math. Soc.* **26** (1994), 132–136.
4. P. Brass, W. Moser, and J. Pach, [Research Problems in Discrete Geometry](https://doi.org/10.1007/0-387-29929-7_10), Springer, 2005, §9.7, p. 410.
5. I. Tomon, [Lower bounds for piercing and coloring boxes](https://arxiv.org/html/2209.09887v2#S1.SS2), *Adv. Math.* **435** (2023), 109360.
6. W. Rao, T. Eom, and M. Kim, [Piercing boxes and products of trees](https://arxiv.org/html/2610.16703v1#S3.SS2), arXiv:2610.16703v1 (2026).
7. E. Asplund and B. Grünbaum, [On a coloring problem](https://doi.org/10.7146/math.scand.a-10607), *Math. Scand.* **8** (1960), 181–188.
8. P. Chalermsook and B. Walczak, [Coloring and maximum weight independent set of rectangles](https://doi.org/10.1137/1.9781611976465.54), *Proc. SODA* (2021), 860–868.
9. I. Tomon, [Geometric triangle-free graphs of large chromatic number](https://arxiv.org/html/2610.03517v1#S1.SS1), arXiv:2610.03517v1 (2026).
10. B. Green, [100 Open Problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=36), Problem 76, circulated since 2018, updated 2025.
11. J. Pach, [Boxes and the art of ε-net maintenance](https://www.renyi.hu/~emlektab/emlektabla2withresults.pdf#page=5), 2nd Emléktábla Workshop, 2011, Problem 5 (Pach and Tardos).

## AI Usage

OpenAI Dot developed the equivalence, checked the prior literature and mathematical dependencies, and drafted this note. Alexey Kravatskiy directed and curated the OpenSmallProblems work.

