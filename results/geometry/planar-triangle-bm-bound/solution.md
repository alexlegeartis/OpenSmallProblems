# A Better Triangle Approximation for Planar Convex Bodies

**Author:** Alexey Kravatskiy.  
**Date:** 8 December 2026.

## Theorem

For every planar convex body \(K\) there are triangles \(T\subset K\subset sT+z\) with \(1\le s\le449/200\). Thus the Banach–Mazur distance to a triangle is at most \(449/200=2.245\). This improves the triangle-specific upper bound \(9/4\) of Fleischer, Mehlhorn, Rote, Welzl and Yap [1]. Their conjectured bound \(1+\sqrt5/2\), also proposed by Lassak [2], remains open.

## Normal form

Choose a maximum-area inscribed triangle. It exists by compactness, is nondegenerate, and all three of its vertices lie on the boundary (otherwise a nonconstant affine area functional at one vertex could be increased). Write its barycentric functions \(b_A,b_B,b_C\). The signed area ratio on replacing vertex \(i\) by \(X\) is \(b_i(X)\), hence \(|b_i(X)|\le1\) for every \(X\in K\).

For any inscribed triangle \(T\), with barycentric minima \(m_i\le0\), the smallest positive homothetic copy enclosing \(K\) is the triangle cut out by \(b_i\ge m_i\). Indeed transforming the barycentric coordinates gives \(b_i=m_i+(1-\sum m_j)t_i\) for coordinates \(t_i\ge0\) summing to 1. The factor is \(1-\sum m_i\); any enclosing homothet has lower intercepts at most these minima, hence no smaller factor.

Relabel the original maximal triangle to order its three outward depths as \(p=-\min b_C\ge q=-\min b_A\ge r=-\min b_B\ge0\). Apply the affine map sending \(A,B,C\) to \((0,0),(1,0),(0,1)\). Choose support contacts attaining those minima, respectively
\[
 D=(u,-p),\quad E=(v,h),\quad F=(-r,w),\qquad q=v+h-1.
\]
The maximum-area condition gives all \(p,u,v,h,r,w\in[0,1]\) and \(u\ge p,\ w\ge r\): for example \(b_A(D)=1+p-u\le1\) implies \(u\ge p\), and \(u\le1\). The two nonopposite barycentric coordinates at each cap contact are nonnegative since they sum to \(1+\text{depth}\) and each is at most one. The original factor is \(1+p+q+r=p+v+h+r\), bounded above by \(9/4\) by the **specific maximum-area heuristic** proof in Fleischer et al. [1, Theorem 3.1]. This published theorem is the only non-elementary input to the numerical rescue. Only examine the cases with \(p+v+h+r\ge449/200\); otherwise the original triangle works.

The six labeled points appear in weak cyclic order \(A,D,B,E,C,F\). To see this, project radially from the interior barycenter of \(ABC\) onto its boundary. Each cap contact projects to its designated side because its other two barycentric coordinates are nonnegative. It is a boundary point of \(K\), as are the three maximal triangle vertices. A ray from an interior point of \(K\) meets the boundary once, so this order transfers, allowing coincidence. Consequently every increasing-index triple of the six labels has signed determinant between 0 and 1, inclusive. The upper bound is the maximum-area condition. Only the ten triples with at least two variable points are needed by the checker. One can instead use absolute area and omit the weak cyclic ordering, at the cost of potential extra computations.

## Rescue formula for the second triangle

Test \(ABE\) when \(p,h,w+p>0\). For any \(X=(x,y)\in K\) one has \(-p\le y\le1\) and \(|[PQX]|\le1\) for any pair \(P,Q\) of the six points, where \([PQX]=\det(Q-P,X-P)\). Expanding the lower sides of three such determinant strips gives
\[
 (1-u)y-px\le1-p,\qquad
 (w+p)x+(r+u)y\le 1+u w-rp,\qquad
 (1+p)x+u y\le1+u.
\]
These are respectively the strips for \((B,D)\), \((D,F)\), and \((D,C)\). Set \(\phi_p(t)=\max(t,-pt)\), the support function of the interval \([-p,1]\) evaluated at \(t\). For \(0\le\theta\le1\) define
\[
 \alpha={r+u\over w+p},\quad \beta={1+uw-rp\over w+p},\quad
 \gamma={u\over1+p},\quad \delta={1+u\over1+p}.
\]
The new barycentric functions are \(y/h,\ x-vy/h,\ 1-x-(1-v)y/h\). The first has negative-minimum \(p/h\). The second has negative-minimum at most \((1-p)/p+\phi_p(v/h-(1-u)/p)\). For the third, blend \(\theta(x+\alpha y)\le\theta\beta\) and \((1-\theta)(x+\gamma y)\le(1-\theta)\delta\), then bound the residual \(y\) term using \(\phi_p\). Including the leading one in the factor, and canceling the minus one from the third coordinate, gives the sufficient rescue bound
\[
 {p\over h}+{1-p\over p}
 +\theta\beta+(1-\theta)\delta
 +\phi_p\!\left({v\over h}-{1-u\over p}\right)
 +\phi_p\!\left({1-v\over h}-\theta\alpha-(1-\theta)\gamma\right).
\tag{1}
\]
Thus only two triangles are considered: the initial largest triangle and the specified \(ABE\). The three-strip enclosure controls every point of \(K\), not just the contact hexagon.

## Exact continuous coverage

Run `node triangle-bm-check.cjs` on the [standalone checker](triangle-bm-check.cjs). This is a proof by exhaustive interval covering, not by a finite sampling of bodies. All boxes start at \([0,1]^6\) and are exhaustively bisected as closed boxes. Safe linear propagation uses \(p\le u,\ r\le w,\ r\le v+h-1\le p\), and the bounds \(449/200\le p+v+h+r\le9/4\), using floor on the lower bound after rescaling by \(2^{20}\) (a relaxation, not rejection of non-dyadic inputs). A determinant is affine in each of its distinct input point coordinate pairs, hence its exact extrema over each rectangular box occur at corners. If some triple's range misses \([0,1]\) the whole box is infeasible. The center check only avoids unnecessary corner work when the center is already in range. Integer/half-integer scaled coordinates make these determinant computations exactly representable in JavaScript Number: the smallest grid in products is a quarter and all intermediate integer numerators are below \(2^{46}\).

Any remaining box can be accepted only if its exact BigInt rational enclosure of (1) is strictly below \(449/200\). For a coefficient interval \([e_-,e_+]\) and \(p\le p_+\), use \(\phi_p(e)\le\max(e_+,-p_+e_-)\). The other terms use sign-safe interval division with positive lower denominators; for \(\beta\), the numerator interval's upper endpoint is nonnegative (indeed \(1-rp\ge0\)), so one may use \((1+u_+w_+-r_-p_-)/(w_-+p_-)\). Try a heuristic dyadic \(\theta=t/64\) and \(\theta=1\); the accepted value, interval evaluation and target comparison are exact. The floating preliminary estimate is only a filter: a bad estimate can fail to rescue a box, but cannot accept one. The program fails explicitly if any terminal remains unresolved or any pending box survives budget. It tests all 10 determinant triples with at least two variable points.

The checker completed the covering with 1,476,835 total nodes; 5,673 linear rejects; 666,718 determinant rejects; 66,027 rescue leaves; 0 unresolved, 0 remaining. The counts satisfy \(1,476,835=2(5,673+666,718+66,027)-1\).



## References

1. R. Fleischer, K. Mehlhorn, G. Rote, E. Welzl, and C. Yap, [*Simultaneous inner and outer approximation of shapes*](https://doi.org/10.1007/BF01758852), Algorithmica **8** (1992), 365–389, Theorems 3.1 and 3.13.
2. M. Lassak, [*Approximation of convex bodies by triangles*](https://doi.org/10.1090/S0002-9939-1992-1057956-1), Proc. Amer. Math. Soc. **115** (1992), 207–210, p. 209.

## AI Usage

OpenAI's Dot developed the geometric estimate, constructed and replayed the exact verifier, checked the argument, and drafted the note. Alexey Kravatskiy directs OpenSmallProblems and curates its results.

