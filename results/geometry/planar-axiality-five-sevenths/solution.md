# Every Planar Convex Body Has Axiality at Least Five Sevenths

**Author:** Alexey Kravatskiy.  
**Date:** 8 December 2026.

## Theorem

For every planar convex body \(K\), there is a Euclidean line \(L\) such that
\[
|K\cap R_LK|\ge\frac57\,|K|.
\]
Thus the planar axiality constant [1] is at least \(5/7\approx0.714286\), improving the lower bound \(2(10+3\sqrt2)/41\approx0.694763\) of Goenka et al. [4, Theorem 1.1]. The exact value remains open.

## 1. Setup; reduction to one case

Use Lassak's boundary-inscribed axially regular hexagon [2, §3]. Center coordinates and independently scale horizontal and vertical units so
\[
\begin{gathered} A=(1/2,1),\quad B=(-1/2,1),\quad C=(-(1+S)/2,0),\\
D=(-1/2,-1),\quad E=(1/2,-1),\quad F=((3-S)/2,0),\qquad 0\le S\le1.\end{gathered}
\]
Let \(H\) denote the hexagon and normalize areas by \(|H|\), whose coordinate value is 3. Its six boundary vertices confine \(K\) to the hexagon plus six triangular outer wedges: violating two adjacent sides would put the common boundary vertex in the interior, and strictly visible sides from any external point are consecutive. The normalized areas of \(K\)'s six caps along \(FA,AB,BC,CD,DE,EF\) are \(a,b,c,d,e,f\), with total \(t\) and \(|K|/|H|=1+t\). The full wedge areas, in order, are \[(2-S)/6,\quad1/6,\quad S/6,\quad S/6,\quad1/6,\quad(2-S)/6.\] At \(S=0\) the adjacent small wedges are degenerate, and the common line through B,C,D must support K because the boundary point C is interior to BD. The two alternate triples of full wedges each join \(H\) into an outer triangle \(T\) of normalized area \(3/2\).

With \(\lambda\) the axiality of \(K\) and \(\Phi=(1+t)\lambda\), the horizontal reflection gives
\[
  \Phi\ge 1+\min(a,f)+\min(b,e)+\min(c,d).
\]
For either reflected wedge pair, use the smaller triangle spanned by the full base and the cap's point on its median: midpoint height dominates mean height by concavity, so each median triangle covers at least half the corresponding cap area. The two reflected triangles together contribute at least the smaller cap area. Axes parallel to the coordinate axes remain ordinary reflections after the independent scaling; diagonal axes are used only in the original Euclidean metric before multiplying area ratios by the common scaling factor.

Let \(\mu(S)\) be any certified lower bound on the axiality of the two physical parity triangles (same shape up to a horizontal reflection). Then with \(k(S)=3\mu(S)/2-1\),
\[
 \Phi\ge k(S)+2(a+c+e), \qquad \Phi\ge k(S)+2(b+d+f). \tag{1}
\]
Indeed, starting with the reflected parity triangle, removing its missing part (of area \(1/2\) minus the relevant total cap area) and its reflected copy loses at most twice that missing area.

At the common vertex \(D\) of caps \(d,e\), choose a supporting functional \(L_D\) with \(L_D(D)=0\) and \(L_D\le0\) on \(K\). Set \(x=-L_D(C)\ge0\), \(y=-L_D(E)\ge0\), \(z=y/(x+y)\). The two non-collinear vectors \(C-D,E-D\) ensure \(x+y>0\). The tips of the two caps are \(D-S(E-D)\) and \(D-(C-D)\). The line \(L_D=0\) cuts the two cap triangles at retained fractions \(x/(x+Sy)\) and \(z\), respectively, giving
\[
   6d\le \bar D:=S\alpha,\qquad 6e\le z,\qquad
   \alpha:=\frac{1-z}{1-z+Sz}. \tag{2}
\]
The formulas follow from the affine ratios on the segments from the opposite base endpoints to the tips. Edge degeneracies are interpreted by the evident limiting cap capacity, and the computation below forces \(S>0\), \(z>0\), and \(z<1\). As \(S\le1\), \(Sx/(x+Sy)\le x/(x+y)\), so \(d+e\le1/6\). Its horizontal mate gives \(b+c\le1/6\). At \(A\) the same formulas use \(2-S\) for caps \(a,b\); because \(v p/(p+v q)+q/(p+q)\le v\) for \(v\ge1\) and nonnegative \(p,q\), we get \(a+b\le(2-S)/6\). At \(E\) similarly \(e+f\le(2-S)/6\). Thus \(a+b+d\le1/3,\ c+e+f\le1/3,\ t\le2/3\).
    
A useful further consequence of the joint calculation at \(E\) is
\[
  6f\le(2-S)\frac{1-6e}{1-6e+(2-S)6e},\qquad
  6d\le S\frac{1-6e}{1-6e+S6e}.
\]
For fixed \(q=6e<1\), \(v/(1-q+v q)\) is concave in \(v\ge0\); the two arguments \(S,2-S\) average 1. Thus \(6(d+e+f)\le2-q\le2\), valid also at \(q=1\) by the adjacent-cap inequalities.

Choose the vertical sign so \(c\le d\). If \(a\le f,b\ge e\), combining the horizontal bound twice with the second parity bound once gives \(\lambda\ge2/3+(3\sqrt2-4)/[3(1+t)]\ge2/3+(3\sqrt2-4)/5>5/7\), by Buda and Mislow's general triangular lower bound [3] \(2(\sqrt2-1)\). If \(a\ge f,b\ge e\) the unpaired area \(a+b+d\le1/3\) gives \(\lambda\ge3/4\). If \(a\le f,b\le e\) the unpaired area \(d+e+f\le1/3\) gives the same result. It remains to handle \(a\ge f,b\le e\), so write \(m=f+b+c\).  

## 2. Better shape-sensitive axiality of the parity triangles

For either parity triangle its apex projects at fraction \(r=S/2\in[0,1/2]\) on the base. For example the tips of wedges \(a,c,e\) are \((5/2-S,1),(-1/2-S,1),((S-1)/2,-2)\): their base length is 3 and the apex projection is \(3S/2\) from its left endpoint. (Independent horizontal/vertical units do not change this fraction.) Scale the physical base to unit length and let \(h\) be the physical height, so side lengths are \(1,l=\sqrt{r^2+h^2},u=\sqrt{(1-r)^2+h^2}\) with \(l\le u\). The angle-bisector overlap at a vertex with adjacent lengths \(p\le q\) is \(2p/(p+q)\): the smaller of the two wedges is reflected wholly into the other, and the angle-bisector theorem gives this area ratio. If \(u\le1\), use \((u,1)\) with \(u\ge1-r\). If \(l\le1\le u\), use \((1,u)\) with \(u^2\le2-2r\). If \(1\le l\le u\), use \((l,u)\) with \(u^2/l^2\le2-2r\). This proves at least \(\min\{2(2-S)/(4-S),2/(1+\sqrt{2-S})\}\).

A perpendicular-axis overlap of at least \(2/(3-S)\) follows by integrating horizontal slices. Normalize apex height to 1 for the calculation; widths are \(1-y\) and the sum of slice endpoints is \(1-(1-S)y\), \(0\le y\le1\). For axis \(x=(1-q)/2\), put \(\nu=1-S\) and \(q=\nu/(2+\nu)\). The overlap width is \((1-y-|q-\nu y|)_+\). If \(\nu>0\), its integral is \((1+q)^2/[2(1+\nu)]-q^2/\nu\), because the sign switch is \(q/\nu\) and the positive support ends at \((1+q)/(1+\nu)\). Dividing by triangle area \(1/2\) gives \(2/(2+\nu)\). When \(\nu=0\) symmetry is exact.

Together, use
\[
 k(S)=\max\left(3\sqrt2-4,\ \frac32\max\left\{\frac2{3-S},\ \min\left(\frac{2(2-S)}{4-S},\frac2{1+\sqrt{2-S}}\right)\right\}-1\right). \tag{3}
\]

## 3. Two-dimensional necessary conditions for a counterexample

Suppose \(\lambda\le L_*=5/7\). Since \(\Phi\ge1+m\), set \(t_{\min}=1/L_*-1\), \(E_{\min}=6/L_*-8\), and \(W=t-m=a+d+e\ge(1-L_*)(1+t)\).
The clipped cap envelope has total recorded cap area
\[
 \bar W=\frac{2-S+\bar D+z}{6}\ge W.
\]
By (1) and \(W=t-m\),
\[
 6d\ge 6[(1-\tfrac32L_*)(1+t)+k(S)/2]. \tag{4}
\]
Also \(a+b\le(2-S)/6\) implies \(6e\ge E_{\min}+S-6d\). Thus \(z\ge E_{\min}+S-\bar D\). The initial domain \([13/1000,1]\times[39/100,1]\) is valid: \(S\ge6d>13/1000\) by (4), \(t\le2/3\) and \(k(S)\ge3\sqrt2-4\); \(z\ge E_{\min}>39/100\), since \(S-\bar D\ge0\).

For a further upper bound on \(t\), define \(\Delta=(1/3-a-d)+(1/6-d-e)+c\ge0\). Combining four times \(\Phi\ge1+m\) and once the first parity bound gives \(5L_*(1+t)\ge3+k(S)+4t+2\Delta\). By (2)–(3) and the full wedge capacity, \(6\Delta\ge S+1-2\bar D-z\). Consequently
\[
 t\le t_{\max}=\min\left\{\frac23,\frac{\bar W}{1-L_*}-1,\
 \frac{5L_*-3-k(S)-\max(0,S+1-2\bar D-z)/3}{4-5L_*}\right\}.
\tag{5}
\]
The certificate can reject any box for which \(t_{\max}<t_{\min}\), or (4) with \(t_{\max}\) already exceeds \(\bar D\), or either separate cap-area necessary condition fails.

## 4. Translated perpendicular reflection for the remaining boxes

Let \(Q\) be the quadrilateral consisting of \(H\), its full wedge \(a\), and the clipped triangles bounding caps \(d,e\) at \(D\). The literal four vertices (counterclockwise) are
\[
 X=(5/2-S,1),\quad B=(-1/2,1),\quad
 P=(-\tfrac12(1+S+S\alpha),-\alpha),\quad
 V=(\tfrac12-\tfrac12(2-S)z,-1-z).
\]
Indeed \(X,B\) are on \(AB\), \(B,P\) on \(BC\), \(P,V\) on the supporting line at \(D\), and \(V,X\) on \(EF\). The latter three segments respectively contain \(C,D\), and \(E,F\). This shows that \(Q\) contains all of \(K\)'s recorded caps \(a,d,e\), contains \(H\), and has no intersections in the interiors of caps \(b,c,f\). In the noncompetitive limiting cases \(z=0\) or \(\bar D=0\) the formula is interpreted by continuity; the initial and earlier tests exclude them.

Let \(\Xi(S,z,\beta)\) be the normalized overlap of \(Q\) with its reflection across \(x=\beta\). Since \(K\cap Q\) omits at most \(\bar W-W\) of \(Q\), the same two-set deletion inequality yields
\[
 \Phi\ge\Xi-2(\bar W-W);
 \qquad
 \Xi\ \le\ 2\bar W-(2-3L_*)(1+t_{\max})
\tag{6}
\]
if a counterexample exists. The last inequality follows from \(W\ge(1-L_*)(1+t)\) and \(2-3L_*<0\). The verifier tries the five fixed axes \(\beta=1/4,7/32,9/32,3/16,5/16\); one is enough to reject any selected box.

For completeness \(\Xi\) is computed exactly from two affine slice ranges. At \(y\in[-\alpha,1]\) the slice width and endpoint-sum-minus-\(2\beta\) are \(w=2+(1-S)y,\ d=1-S+y-2\beta\); below put \(q=y+1\in[-z,1-\alpha]\), then \(w=1+q/z,\ d=(2-S-1/z)q-2\beta\). The overlap width is \((w-|d|)_+\), which equals
\[
 (w-d)_+ +(w+d)_+ -w-d_+-(-d)_+ .
\]
For an affine function with endpoint values \(i,j\), its positive part has normalized integral \(0\) if both nonpositive, \((i+j)/2\) if both nonnegative, and \(\max(i,j)^2/(2|i-j|)\) otherwise. This integral is monotone in each endpoint. Multiplying by the slice-range lengths and dividing by the coordinate area 3 gives the rigorous interval evaluation of \(\Xi\).

## 5. Replay

Run `node planar-axiality-5over7-check.cjs` with the [standalone verifier](planar-axiality-5over7-check.cjs). This proves finite interval **coverage**, not an inference from grid samples. Scaled intervals use exact BigInt integers in steps of \(10^{-12}\), rounding every division and square root outwards. For (2), \(\alpha\) decreases in both \(S,z\); \(\bar D\) increases in \(S\) and decreases in \(z\); \(\bar W\) decreases in \(S\) and increases in \(z\) because \(0\le\partial_S\bar D\le1\) and \(-1\le\partial_z\bar D\le0\). Thus those extremal values can be evaluated at stated endpoints. The proof tests (3) with its rigorous lower bound for \(k(S)\), (4)–(5) with rigorous upper bounds for \(\bar D,\bar W,t\), and (6) with rigorous lower bound for its left hand side. Each surviving box is bisected into its two closed children, so no real parameter is skipped. There is no floating-point acceptance, and every incomplete search throws. The replay visits 1,367 nodes, reaches depth 15, and closes all 684 leaves: 59 by the cap area, one by the upper bound for the total cap area, 369 by the triangle estimate, and 255 by the perpendicular-axis overlap.

Cases \(1,2,4\) are entirely analytic; only the remaining case uses this short certificate.

## References

1. G. D. Chakerian and S. K. Stein, [*On measures of symmetry of convex bodies*](https://doi.org/10.4153/CJM-1965-049-3), Canad. J. Math. **17** (1965), 497–504.
2. M. Lassak, [*Approximation of convex bodies by axially symmetric bodies*](https://doi.org/10.1090/S0002-9939-02-06404-3), Proc. Amer. Math. Soc. **130** (2002), 3075–3084.
3. A. B. Buda and K. Mislow, [*On a measure of axiality for triangular domains*](https://doi.org/10.5169/seals-43270), Elem. Math. **46** (1991), 65–73.
4. R. Goenka, K. Moore, W. R. Sun, and E. P. White, [*On axial symmetry in convex bodies*](https://doi.org/10.2140/pjm.2026.341.275), Pacific J. Math. **341** (2026), 275–303.

## AI Usage

OpenAI's Dot developed the cap estimate, derived and checked the new bound, and drafted the note. Alexey Kravatskiy directs OpenSmallProblems and curates its results.


