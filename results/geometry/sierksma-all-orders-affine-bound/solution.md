# A three-quarter logarithmic rate for Tverberg partitions of arbitrary order

Alexey Kravatskiy, 8 December 2026.

**Question.** How many Tverberg partitions does every affine map have at the Tverberg threshold? Sierksma's 1979 conjecture predicts \(((r-1)!)^d\) for order \(r\) and dimension \(d\).

**Answer.** For arbitrary orders, the logarithm of the exponential growth rate in dimension is at least \((3/4-o(1))r\log r\) as \(r\) grows. The previous all-orders bound had leading coefficient \(1/2\). This is a lower bound in the affine setting, not a solution of the exact conjecture.

Put \(N=(r-1)(d+1)\) and let \(\operatorname{Tv}(a)\) count unordered partitions of all vertices of \(\Delta_N\) into \(r\) nonempty parts with intersecting image convex hulls for an affine \(a:\Delta_N\to\mathbb R^d\). For any odd prime \(3\le p<r\) and \(1\le q<p\), write \(s=r-p\), and let \(S(p,q)\) be the sum of the positive continued-fraction quotients of \(p/q\). We prove
\[
 \operatorname{Tv}(a)\ \ge\ \frac{p}{r!}
 \left(\max\left\{1,\frac{p^3}{24^2 S(p,q)}\right\}\right)^{
 \max\{0,\lfloor(N+1)/4\rfloor-s(d+1)\}} .
\]
If \(T_r(d)=\min_a\operatorname{Tv}(a)\), the rate statement is
\[
\liminf_{r\to\infty}\frac{1}{r\log r}
\left(\liminf_{d\to\infty}\frac{\log T_r(d)}{d}\right)\ge\frac34.
\]
It does not assert the three-quarter coefficient uniformly at small fixed \(d\).

## Incidence with an auxiliary source

Let \(G=\mathbb Z/p\) rotate the finite labels and fix the other \(s\) labels. The label join has one slot per input vertex. A box chooses a nonempty union of \(G\)-orbits in each slot. Let \(X\) be a finite \(G\)-simplicial complex mapping equivariantly and simplicially to the label join, not necessarily injectively. For a box \(U\), let \(X_U\) consist of the simplices all of whose source vertices go to allowed labels in their slots. Suppose \(X\) is homologically \((N-1)\)-connected and every \(X_U\) is homologically \((N-2)\)-connected, over \(\mathbb F_p\).

Here is the incidence criterion in this form. Use \(E=W_r^{\oplus(d+1)}\), with \(W_r\) the sum-zero label representation. Give a source vertex of label \(i\) in slot \(j\) the test vector \((e_i-\mathbf 1/r)\otimes (1,a(e_j))\), extended affinely on source faces. A zero gives a common image point of the labeled faces: its label masses all equal \(1/r\), and its label barycenters coincide. For \(y\in S(E)\), let \(U_y\) be the labels in each slot with nonpositive inner product against \(y\); each slot has at least one because its vectors sum to zero. When \(y\) is fixed, the lists are unions of \(G\)-orbits.

Assume there is no zero. Form the incidence \(T\) of pairs \((y,x)\in S(E)\times X\) such that every vertex in the source support of \(x\) uses a label in \(U_y\). It is compact, being the finite union over source faces of the face times its closed hemisphere intersection. The projection to \(X\) has contractible fibers: each source support's test hull avoids zero, so normalized interpolation toward a strictly negative separator contracts its hemisphere intersection. Equivariant Vietoris–Begle and the connectivity of \(X\) give \(H^{N-1}(BG)\cong H_G^{N-1}(T)\) [1, Lemma 3.5].

The fixed sphere \(S_0=S(E^G)\) has dimension \(m=s(d+1)-1\ge1\). The normal representation \(W_p^{\oplus(d+1)}\) has nonzero Euler class \(e\in H^{N-1-m}(BG;\mathbb F_p)\): its two-dimensional summands have weights \(1,\ldots,(p-1)/2\) modulo \(p\), each repeated \(d+1\) times. The equivariant Poincaré dual of a fixed point restricts to \(e\times[S_0]^*\) [1, Lemmas 3.4 and 3.7]. On \(T\) this dual's pullback comes from some \(\omega\in H^{N-1}(BG)\). Restricting to the inverse image of \(S_0\), whose projection to \(S_0\) we call \(\rho\), yields
\[
 \rho_G^*(e\times[S_0]^*)=\rho_G^*(\omega\times1).
\]
The fibers of \(\rho\) are \(X_{U_y}\); equivariant Vietoris–Begle makes this pullback injective in degree \(N-1\). The two source classes are in different Künneth summands and the first is nonzero. This is the contradiction. The incidence uses the support of the **source** point, so it does not require the map to the label join to be an inclusion. It does require an affine input map.

## Four-slot blocks, including the fixed labels

Lackenby–Purcell's triangulation bound for \(L(p,q)\) is at most \(S(p,q)\) tetrahedra [2, Theorem 1.1]. Lift to its universal cover \(S^3\), and take two equivariant barycentric subdivisions. The first makes individual closed simplices embedded because their ranks are distinct and face identifications preserve rank; the second triangulates the resulting regular cellulation by its face poset. There are at most \(24^2pS(p,q)\) tetrahedra. They are balanced by four dimension colors, preserved by the deck group. Label a representative of each vertex orbit by zero and its translate by \(g\) with \(g\). Send each vertex to its finite label in its color slot. There are at most \(24^2pS(p,q)\) full finite words.

Add one vertex for each fixed label in each color. A face now consists of a finite face together with any fixed vertices on distinct unused colors. This pure block extends each face to a full assignment. Its box restrictions are Cohen–Macaulay of dimension 3:

- The balanced triangulated sphere is Cohen–Macaulay. A rank deletion preserves this property. In every retained link \(L\), the relative chains of \((L,L')\) for its one-rank deletion split over the removed vertices as cone/link pairs. The link homology vanishes below top degree, giving the required vanishing in the deletion by the long exact sequence. Purity follows from extending retained faces to full facets; iterate for any rank selection.
- Keep precisely the finite colors permitted by the box, and join them with the nonempty fixed-label sets on the other colors. Joins of Cohen–Macaulay complexes have the same property by the reduced join Künneth formula in all links.
- On finite-enabled colors, each permitted optional fixed vertex attaches a cone over the previous rank deletion. In old links where this is an attachment, the base is Cohen–Macaulay of codimension one, so Mayer–Vietoris gives the required vanishing. New links are links in the base; old links already using that color do not change.

Join \(\lfloor(N+1)/4\rfloor\) blocks and unrestricted singleton slots for the remainder. This source and each box restriction have dimension \(N\) and are homologically \((N-1)\)-connected by the join formula. The incidence criterion applies.

## Counting and the choice of lens space

Independently shift the finite labels in each slot, leaving the fixed labels unchanged. This preserves the box conditions and the equivariance. There is a compatible full ordered partition for every shift choice: extend a Tverberg face to a full assignment by purity, preserving the common point. Its \(p\) cyclic relabelings are all distinct and compatible.

In strong general position every Tverberg part has at most \(d+1\) vertices. If some part were larger, Carathéodory at the common point would shrink the supports to a disjoint collection of size less than \(N+1\), each of size at most \(d+1\). Their affine-span codimensions would sum to more than \(d\), contradicting strong general position. Thus at most \(s(d+1)\) blocks contain a fixed label. Each other block of a prescribed ordered partition has compatibility probability at most \(24^2S(p,q)/p^3\) under uniform shifts. Ignoring contaminated and leftover blocks, independence gives the finite bound above: the expected number of compatible ordered partitions is at least \(p\), and each unordered partition has \(r!\) orderings. For a nongeneric input approximate by generic maps; the finitely many labeled partitions used for the bound can be held fixed along a subsequence, and compactness preserves their common points.

Finally, some \(q\) has \(S(p,q)=O((\log p)^2)\). A quotient of \(q/p\) at least \(B\) implies a preceding convergent \(a/b\), with \(1\le b<p\), satisfying \(0<|qb-pa|\le p/(Bb)\). Multiplication by \(b\) permutes residues modulo \(p\), so at most \(2p/(Bb)\) choices are excluded for fixed \(b\). Summing, \(B=\lceil8(1+\log p)\rceil\) leaves a good \(q\). The number of quotients is \(O(\log p)\) by Fibonacci growth. Choose the largest prime strictly below \(r\); it satisfies \(p=r-o(r)\). First taking the lower exponential rate in \(d\) yields \(((r-1)/4-s)_+(3\log p-O(\log\log p))=(3/4-o(1))r\log r\), as claimed.

## References

1. M. Blagojević and P. V. M. Blagojević. [The number of Tverberg partitions beyond prime powers](https://arxiv.org/abs/2610.32086v1). arXiv:2610.32086v1, October 2026. Conjecture 1.2, Corollary 1.6, and Theorem 3.10.
2. M. Lackenby and J. S. Purcell. [The triangulation complexity of elliptic and sol 3-manifolds](https://doi.org/10.1007/s00208-023-02790-9). *Mathematische Annalen* **390** (2024), 1623–1667.

## AI Usage

This note is part of OpenSmallProblems. OpenAI's Dot identified the counting approach, developed and checked the argument, and helped prepare the manuscript. Alexey Kravatskiy directs the project and curates its results.

