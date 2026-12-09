# The Rounding Deficit in the Convex Heilbronn Problem

## Abstract

Trela proved that the largest possible minimum triangle area among $n$ points in convex position in a unit square is at most $32/n^3$, with equality exactly when $4$ divides $n$. We show that the relative gap from this bound is of order $n^{-2}$ in every other residue class. The lower bound on the gap comes from the integer number of direction steps along each side of a diamond. The reverse bound comes from a rational construction with equally spaced directions and a small correction that closes the polygon.

## Result

Let $C_n$ be the maximum, over $n$ points in strictly convex position in the unit square, of their smallest triangle area. For $n\ge16$ and $4\nmid n$,
$$
\frac{1}{1225n^2}\ \le\ 1-\frac{n^3 C_n}{32}\ \le\ \frac{896}{n^2}.
$$
In particular the absolute gap is of order $n^{-5}$. This sharpens the deletion bound in Trela [1, §3], which gives a relative gap at most of order $n^{-1}$. It does not determine the exact finite optima or concern configurations outside convex position.

## The gap is at least of order $n^{-2}$

For a convex polygon $P$ in the square, let $m$ be its smallest vertex triangle area. Following [1, Theorem 2.2], write its oriented edges as $\ell_i u_i$, where $\ell_i$ is their $\ell_1$ length and $u_i$ lie on the direction diamond $D=\{u:\|u\|_1\le1\}$ in cyclic order. Put $q_i=\det(u_{i-1},u_i)>0$ and $Q=\sum_i q_i$. The perimeter $\sum_i\ell_i$ is at most $4$, and $Q$ is twice the area enclosed by the normalized directions, so $Q\le4$. Each ear has twice its area $\ell_{i-1}\ell_iq_i\ge2m$. Multiplying and applying AM–GM just to the lengths gives
$$
\frac{n^3m}{32}\le\frac Q4 e^{-D_{\mathrm{KL}}(U_n\|q/Q)} ,
$$
where $U_n$ is the uniform law on the $n$ indices and $q/Q$ has masses $q_i/Q$.

Set $\varepsilon=1-n^3m/32$. We may assume $\varepsilon<1/8$, since the desired bound otherwise holds at once. The last inequality bounds the lost area of the direction polygon by $\delta=(4-Q)/2\le2\varepsilon$ and the divergence by $-\log(1-\varepsilon)\le2\varepsilon$. The finite form of Pinsker's inequality gives
$$
\sum_i |q_i-4/n|\le 8\sqrt\varepsilon+4\varepsilon\le12\sqrt\varepsilon.
$$

For this form of Pinsker, coarsen the two laws to the set where the first mass exceeds the second and its complement. Convexity of the logarithmic sum reduces to a binary relative entropy, whose second derivative in its first probability is at least four. It follows that relative entropy is at least half the square of the total absolute mass difference.

Each corner of the diamond has a sampled direction within distance $\sqrt\delta$ in the affine side parameter on at least one adjacent side. Otherwise a tip cut off at that parameter, which has area $\delta$, is missing, and the lost area is strictly larger. These four neighborhoods are disjoint since $\delta<1/4$. Move the nearest selected direction to each corner. The moves preserve the cyclic order and each changes its vector by $\ell_1$ distance at most $2\sqrt\delta$. Only two determinants are affected per move, by at most that distance each, since every other direction has $\ell_\infty$ norm at most one. Thus the new determinant list $q_i'$ satisfies
$$
\sum_i|q_i'-4/n|\le(12+16\sqrt2)\sqrt\varepsilon<35\sqrt\varepsilon .
$$
On each diamond side, the determinants on its steps sum to $1$ because each determinant is the affine parameter increment. If that side has $k$ steps, then $|1-4k/n|\le35\sqrt\varepsilon$. When $4\nmid n$, the left side is at least $1/n$. Taking the supremum of $m$ proves the first inequality.

## The gap is at most of order $n^{-2}$

Parameterize the oriented boundary of $D$ by $u(t)$, $0\le t<4$, starting at $(1,0)$ and taking unit parameter on each side. Choose the $n$ directions $u(i\Delta)$ for $\Delta=4/n$. The determinant of a step within one side is exactly $\Delta$. A step crossing a corner uses parameter lengths $a,b$ with $a+b=\Delta$ and has determinant $a+b-2ab\ge\Delta-\Delta^2/2$. Start with lengths one, and for each corner-crossing step increase one of its two edge lengths to at least $(1-\Delta/2)^{-1}$. This makes each ear determinant at least $\Delta$ and costs at most $4\Delta$ in total length, since $\Delta\le1/4$.

The sums of the two coordinates of the unpadded directions have absolute value at most $4\Delta$ each. The corresponding sums of their absolute coordinates differ from $n/2$ by at most $4\Delta$. Indeed these four periodic functions are $1$-Lipschitz and affine on each open side. The trapezoidal rule is exact on intervals without a corner, and each of at most four other intervals contributes error at most $\Delta^2$ to the integral. The integrals are respectively $0,0,2,2$. Thus the padded edge sum $S$ has $\ell_1$ norm at most $12\Delta$.

Choose the sampled direction closest in parameter to each corner. Each is within $\ell_1$ distance $\Delta$ of its corner, so consecutive chosen directions have determinant at least $1-2\Delta\ge1/2$. Their four successive positive cones cover the plane. Express $-S$ as a nonnegative combination of one consecutive pair. Cramer's rule bounds each coefficient by $2\|S\|_1$, so increasing the two edge lengths closes the chain at a total cost of at most $48\Delta$.

The closed chain is a strictly convex polygon: the vectors turn strictly once, and relative to any edge the signed height first increases and then decreases to zero, staying positive at the other vertices. Its smallest triangle is an ear [1, Lemma 2.1], with area at least $\Delta/2$. Both spans are half the corresponding total absolute coordinate increments, hence at most $n/4+28\Delta$. Scaling by the reciprocal of the larger span and translating into the square yields
$$
C_n\ \ge\ \frac{\Delta/2}{(n/4+28\Delta)^2}
=\frac{32}{n^3}(1+448/n^2)^{-2}.
$$
Since $(1+t)^{-2}\ge1-2t$ for $t\ge0$, this proves the second inequality.

## AI Usage

OpenAI Dot developed the quantitative bounds and the rational construction, checked the exact finite examples, and drafted the note as part of OpenSmallProblems.

## References

1. D. Trela, The smallest vertex triangle in a fixed polygon, 2026. [arXiv:2611.33233](https://arxiv.org/abs/2611.33233).
