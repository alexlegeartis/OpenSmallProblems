# Brown–Erdős–Sós (8,5) Implies a Superlinear Star Chromatic Index

**Author:** Alexey Kravatskiy.  
**Date:** 8 December 2026.

## Statement

Write \(f_3(N;8,5)\) for the maximum number of hyperedges in a 3-uniform hypergraph on N vertices having no five edges whose union has at most eight vertices. The (8,5) case of Brown–Erdős–Sós asserts \(f_3(N;8,5)=o(N^2)\). This is the five-edge case of the Brown–Erdős–Sós conjecture [1, 2].

A star edge coloring is a proper edge coloring with no two-colored four-edge path or four-cycle. The star chromatic index \(\chi'_s\) is its minimum palette size. Erdős and Gyárfás [3, Problem 1] and Dvořák, Mohar and Šámal [4, §6] asked whether the complete graph has a star coloring with a linear palette.

**Theorem.** If \(f_3(N;8,5)=o(N^2)\), then for any fixed \(C>0\) every \(n\)-vertex graph admitting a star edge coloring with at most \(Cn\) colors has \(o(n^2)\) edges, uniformly over those graphs. In particular \(\chi'_s(K_{n,n})/n\to\infty\), \(\chi'_s(K_n)/n\to\infty\), and \(f(n,5,9)/n\to\infty\). More precisely any n-vertex graph G with a star edge coloring of q colors satisfies
\[
|E(G)| \le 2 f_3(n+q;8,5),
\]
with factor 1 for a bipartite G. In particular \(f_3(2n+\chi'_s(K_{n,n});8,5)\ge n^2\) and \(f_3(n+\chi'_s(K_n);8,5)\ge\lfloor n^2/4\rfloor\).

## Proof

Let \(X,Y\) be the parts of a bipartite graph, and make a third disjoint part \(Z\) consisting of its color labels. Replace each edge \(xy\) of color \(z\) by the triple \(\{x,y,z\}\). The result is linear: an X/Y pair determines an edge, and an endpoint with a fixed color determines at most one edge by properness.

Suppose five of its hyperedges use at most eight vertices. Their numbers of vertices in each part are positive, and each pair of parts must have product at least five by linearity. A part of size one would force the other two to have size at least five, impossible; hence all sizes are at least two. Two parts of size two have product four, also impossible. The unique possible size pattern is (2,3,3) up to permutation.

If the color part has size two, the projection on the graph is a five-edge bipartite graph on six vertices. A proper two-colored graph is a disjoint union of paths and even cycles. For a star coloring all these paths have at most three edges and there are no cycles of length four; no longer cycle can use only five edges. At least two path components would therefore be required, which use at least seven vertices.

Otherwise one graph part has size two, the other three, and there are three colors. Interchange vertex parts if needed. Our five edges form \(K_{2,3}\) minus one edge. Label the full row a,b,c and place the two entries of the other row under the first two columns. Properness permits (b,a), (b,c), and (c,a) only. The first is a two-colored four-cycle. In the second case the four-edge path going from column 3 through the first row, column 2, the second row, and column 1 is colored c,b,c,b. In the third the path from column 3 through the first row, column 1, the second row, and column 2 is colored c,a,c,a. All contradict star coloring. Thus the triple system is (8,5)-free. A short exact checker in the source package independently verifies this finite pattern.

This proves the inequality in the bipartite case. In any graph a maximum bipartite cut retains at least half the edges, and restriction preserves star coloring. Apply \(f_3(N;8,5)=o(N^2)\) with \(N=n+q\le(1+C)n\). Applying the inequality to complete graphs proves the ratios tend to infinity, not just absence of a uniform linear bound. The \(f(n,5,9)\) consequence follows from the additive-\(n/3\) comparison of Gyárfás and Sárközy [5, §2.3]. Here \(f(n,5,9)\) is the fewest colors in an edge coloring of \(K_n\) in which every \(K_5\) uses at least nine colors.


## Relation to previous work

Gyárfás and Sárközy [5] used this three-part encoding in their study of the \((7,4)\) conjecture. They showed that the dense-graph star-palette conclusion of our theorem implies \((7,4)\), and obtained an equivalence using a stronger coloring condition. Here the input is instead \((8,5)\), and the new step is the five-edge exclusion for ordinary star colorings. Star colorings can contain a \((7,4)\) configuration (a four-cycle colored \(a,b,a,c\)) and a \((9,6)\) configuration (a six-cycle colored \(a,b,c,a,b,c\)).

## References

1. P. Erdős, [*Problems and results in combinatorial number theory*](https://numdam.org/item/AST_1975__24-25__295_0.pdf#page=6), Astérisque **24–25** (1975), 295–310, pp. 299–300.
2. [Kong, Shangguan, and Wang, *A near-quadratic lower bound for the Brown–Erdős–Sós (9,6)-problem*](https://arxiv.org/html/2611.05261v2#S1), arXiv:2611.05261 (2026), §1.
3. P. Erdős and A. Gyárfás, [*A variant of the classical Ramsey problem*](https://www.renyi.hu/~gyarfas/Cikkek/87_variantofclassical.pdf#page=4), Combinatorica **17** (1997), 459–467.
4. Z. Dvořák, B. Mohar, and R. Šámal, [*Star chromatic index*](https://doi.org/10.1002/jgt.21644), Journal of Graph Theory **72** (2013), 313–326.
5. A. Gyárfás and G. N. Sárközy, [*“Less” strong chromatic indices and the (7,4)-conjecture*](https://doi.org/10.1556/012.2023.01539), Studia Scientiarum Mathematicarum Hungarica **60** (2023), 109–122.

## AI Usage

OpenAI’s Dot identified the two problems, derived and checked the implication, and drafted the note. Alexey Kravatskiy directs OpenSmallProblems and curates its results.

