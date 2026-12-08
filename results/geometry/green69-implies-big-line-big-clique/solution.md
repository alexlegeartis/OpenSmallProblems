# Green's collinear-triples conjecture implies the Big-Line–Big-Clique conjecture

Alexey Kravatskiy · 8 December 2026

## Abstract

We prove the implication suggested by Ben Green between Problems 69 and 70 of his list. If bounded collinearity and quadratically many collinear pairs with a third point force a positive fraction of a planar set onto a cubic, then the 2005 Big-Line–Big-Clique conjecture of Kára, Pór and Wood holds in full. The proof keeps visibility relative to the original point set. A dyadic count shows why a linear number of outside blockers cannot prevent all fixed-size visible cliques on a strictly convex arc containing a positive fraction of the points. The blocker argument is related to Matoušek’s earlier harmonic estimate; Yu independently reports a stronger partial-blocking inequality.

## 1. The two problems

For a finite set \(A\subset\mathbb R^2\), let \(V(A)\) join distinct \(x,y\in A\) if the open segment \(xy\) contains no point of \(A\).

**Green’s Problem 69 (collinear triples, [1, pp. 33–34]).** For every integer \(K\) and every fixed \(\delta>0\), suppose \(A\) has \(n\) points, every line meets \(A\) in at most \(K\) points, and at least \(\delta n^2\) ordered pairs of distinct points of \(A\) have a third point of \(A\) on their line. Then some real cubic curve contains at least \(c(K,\delta)n\) points of \(A\), for a positive \(c(K,\delta)\) independent of \(n\). Only the sufficiently large \(n\) form is needed.

**Big-Line–Big-Clique (Kára–Pór–Wood, 2005, [2, Conjecture 2]; Green’s Problem 70).** For each pair of integers \(k,\ell\ge2\), every sufficiently large finite \(A\subset\mathbb R^2\) contains either \(k\) collinear points or an \(\ell\)-clique of \(V(A)\).

**Theorem.** An affirmative answer to Green’s Problem 69 implies the Big-Line–Big-Clique conjecture, for every \(k,\ell\).

The implication is conditional on Problem 69. Green suggested this connection [1]; Sarkar’s cubic-container theorem [4] assumes that a cubic contains \(m>3(k-1)\) points of a set with no \(k\) collinear. Its displayed lower bound for the visible clique number is of order \((m-O_k(1))/(s+O_k(1))\), where \(s\) is the number of points off the cubic. This bound alone does not suffice when Problem 69 gives only a positive fraction on the cubic. The proof below uses partial blocking instead of ignoring those outside points.

## 2. Visibility on a convex arc with ambient blockers

**Lemma.** Suppose \(P\subseteq A\) consists of \(m\ge1\) points on the graph of a differentiable strictly convex or strictly concave function on an interval. Set \(h=\lfloor\log_2 m\rfloor\), \(M=2^h\), and \(s=|A\setminus P|\). If \(V(A)[P]\) has no clique of size \(q+1\), where \(q\ge1\), then
\[
 s\ \ge\ \frac{M}{8q}\max\bigl\{0,h-\lceil\log_2(2q)\rceil+1\bigr\}.
\tag{1}
\]
Consequently, when \(m\) is a positive fraction of \(|A|\), the ambient visible clique number on \(P\) is \(\Omega(\log m)\), with constant depending only on that fraction.

**Proof.** Reflect if needed so the graph \(y=f(x)\) is strictly convex. Keep the first \(M\) points in increasing abscissa order, \(p_1,\ldots,p_M\). No point on this graph is an interior blocker of a chord joining two of its points, whether or not the point was kept.

Give the pair \(p_i p_j\), \(i<j\), weight \(1/(j-i)\). Fix a blocker \(b=(u,v)\) that lies in an open chord. Then \(v>f(u)\), and every chord through \(b\) has endpoints on opposite sides of \(u\). The slopes from \(b\) to the graph, as functions of \(x\), are strictly increasing separately on each side of \(u\): their derivative is
\[
 \frac{v-f(x)-f'(x)(u-x)}{(x-u)^2}>0
\]
by the supporting-line inequality. Thus the pairs blocked by \(b\) form an increasing matching \((i_t,j_t)\), \(1\le t\le r\), crossing one cut, say \(i_t\le a<j_t\). Strict convexity also precludes a line with three graph points, so no endpoint repeats. Then \(i_t\le a-r+t\) and \(j_t\ge a+t\), giving \(j_t-i_t\ge r\). The total pair weight blocked by \(b\) is at most one. Consequently the sum \(W\) of weights over all non-visible pairs of the retained \(M\) points is at most \(s\).

For each level \(L=2^j\) with \(2q\le L\le M\), partition the retained list into consecutive blocks of length \(L\). All visibility tests still use \(A\). By Turán's theorem each such block has at least \(L^2/(2q)-L/2\ge L^2/(4q)\) non-visible pairs. Counting a pair in the block with weight \(1/L\) gives at least \(M/(4q)\) in total at each level. If \(p_i,p_j\) are counted at a level, \(L\ge j-i+1\); their sum over all levels is at most \(2/(j-i+1)\le 2/(j-i)\). Thus the total over all levels is at most \(2W\le2s\). This proves (1).

For the consequence, take \(q\) to be the actual clique number. If \(q\ge\sqrt M/2\) the claim is immediate for large \(M\). Otherwise \(\lceil\log_2(2q)\rceil\le h/2+1\), so \(s\ge Mh/(16q)\), and \(s/M\) is bounded. The case \(s=0\) is a complete visible subgraph. \(\square\)

This uses the same per-blocker harmonic principle that Matoušek established for blocking *all* pairs of a strictly convex polygon [3, Theorem 3]. The partial-blocking result indexed for Yu’s preprint [5] likewise gives a logarithmic obstruction for strictly convex subsets and provides another route to the implication. We include the dyadic proof to keep the argument self-contained apart from standard geometric and graph-theoretic tools.

## 3. A uniformly bounded cover of a cubic by arcs

A cubic means the zero set of a nonzero real polynomial of degree at most three. Factor its square-free part over \(\mathbb R\). A linear component contains at most \(k-1\) points if \(A\) has no \(k\) collinear points. There is at most one nonlinear factor. If a real-irreducible nonlinear factor of degree at most three is not absolutely irreducible, it is a quadratic product of two distinct conjugate complex lines; its real locus has at most one point.

Let \(F\) be an absolutely irreducible nonline factor of degree \(d=2\) or \(3\). Rotate so that the coefficient of \(y^d\) is a nonzero constant. On a branch where \(F_y\ne0\), implicit differentiation gives \(f''=-H/F_y^3\), with
\[
 H=F_{xx}F_y^2-2F_{xy}F_xF_y+F_{yy}F_x^2.
\]
The common points of \(F=F_y=0\) number at most \(d(d-1)\) by Bézout. If \(F\) divides \(H\) and there is a real point with \(F_y\ne0\), a local real graph has \(f''=0\) on an interval and is a line segment. Restricting \(F\) to that line would make it vanish identically, contradicting irreducibility. Thus in this case the real locus consists only of the already counted points. Otherwise \(F=H=0\) adds at most \(d(3d-4)\) points, since \(\deg H\le3d-4\). Altogether there are at most 21 exceptional abscissas. On their complement each component interval has at most \(d\) smooth ordered real root branches, by the implicit function theorem and the nonzero constant leading coefficient. Each branch has \(f''\) of constant nonzero sign and is a strictly convex or concave graph. Each exceptional vertical line has at most \(d\) points of \(F\). Hence, apart from at most \(63+3(k-1)+1\) points, the cubic’s \(A\)-points lie on at most 66 such graph arcs. This generous bound is uniform in the coefficients of the cubic.

## 4. Proof of the implication

Fix \(k,\ell\ge2\) and put \(q=\ell-1\). The cases \(k\le3\) are immediate. Suppose \(A\) has \(n\) points, contains no \(k\) collinear points, and has no ambient visible \(K_\ell\). Turán's theorem gives at least \(n^2/(2q)-n/2 \ge n^2/(4q)\) non-visible unordered pairs for \(n\ge2q\). Each such pair has a third point of \(A\) on its line. Problem 69 with \(K=k-1\) and, for instance, \(\delta=1/(4q)\) now supplies a cubic containing \(cn\) points of \(A\). Its uniform arc decomposition gives one convex or concave graph arc with \(m\ge cn/132\) points for all sufficiently large \(n\). Equation (1) then forces \(s=\Omega_{k,\ell}(n\log n)\), although \(s\le n\). This contradiction proves the theorem. \(\square\)

## References

1. B. Green, [*100 Open Problems*](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=33), pp. 33–34, Problems 69–70, circulated since 2018, updated 2025.
2. J. Kára, A. Pór and D. R. Wood, [*On the Chromatic Number of the Visibility Graph of a Set of Points in the Plane*](https://doi.org/10.1007/s00454-005-1177-z), Discrete Comput. Geom. **34** (2005), 497–506, Conjecture 2.
3. J. Matoušek, [*Blocking Visibility for Points in General Position*](https://doi.org/10.1007/s00454-009-9185-z), Discrete Comput. Geom. **42** (2009), 219–223, Theorem 3.
4. S. Sarkar, [*Visibility cliques, cubic containers, and dense orchard cores*](https://arxiv.org/abs/2605.00918v1), arXiv:2605.00918v1 (2026), Theorem 6.1 and §§11–12.
5. Y. Yu, [*A convex-layer bound for the big-line–big-clique problem (Green's Problem 70)*](https://doi.org/10.5281/zenodo.24803239), preprint (3 December 2026); [indexed statement of the partial-blocking bound](https://aixiv.online/problems/big-line-big-clique-conjecture).

## AI Usage

OpenAI Dot developed the implication, checked the hypotheses and prior literature, and drafted the proof. Alexey Kravatskiy directed and curated the OpenSmallProblems work.
