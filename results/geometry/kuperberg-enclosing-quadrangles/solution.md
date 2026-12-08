# A direct 320/227 bound for circumscribed quadrilaterals

Alexey Kravatskiy · 8 December 2026

## Question

How small a quadrilateral is guaranteed to contain an arbitrary planar convex body? Kuperberg (1983) conjectured that the sharp area ratio is $3/\sqrt5$.

## Answer

**Theorem.** Every planar convex body $K$ is contained in a convex quadrilateral $Q$ with
$
 |Q|<\frac{320}{227}|K|.
$
Here $|\cdot|$ is ordinary area. The conjectured sharp constant $3/\sqrt5$ remains open. The new rational fraction is approximately $1.409691630$; $141/100-320/227=7/22700>0$.

## 1. Normalize a minimum
Take a minimum-area convex polygon with at most four vertices containing $K$. For existence, take coordinates with $r_0 B\subset K$, $r_0>0$. Any candidate of area at most $C$ has all vertices of norm at most $C/r_0$, because the triangle with a vertex $w$ and the two opposite points of $r_0B$ on the line perpendicular to $w$ has area $r_0\|w\|$. Apply compactness to four vertices (allowing repetitions), then use Hausdorff continuity of convex hull and of area on convex bodies. This is the existence step of Fodor–Grundbacher §2. If it is a triangle, $K$ equals it: otherwise one vertex is outside the closed $K$, and clipping a sufficiently small corner strictly improves the area with at most four vertices. If exactly four noncollinear vertices are wanted in this case, move an interior point of one edge a sufficiently small distance outward and take its convex hull with the triangle.

For a proper minimizer the four side midpoints belong to $K$ (Fejes Tóth's midpoint property; Fodor–Grundbacher Proposition 2.1). Since the consecutive side midpoints form a nondegenerate Varignon parallelogram of half the quadrangle's area, apply a nonsingular affine map taking that parallelogram to $P=[-1,1]^2$. Every ratio of areas is preserved. The minimum enclosing quadrilateral area is now 8. Each vertex of $P$ lies on a supporting side line of the original minimizer, so $K$ lies in the closed cross $\{|X|\le1\}\cup\{|Y|\le1\}$: a supporting normal at $(1,1)$ has both components nonnegative since $P\subset K$, and is nonzero, thus excludes $X>1,Y>1$. The other three corners are handled by reflections.

Let the tight bounding box be $[-l,r]\times[-b,t]$, with widths $x=l+r,\ y=b+t$; all four extents are at least one. Choose an extremal tip in $K$ in each of the four directions. Its transverse coordinate can always be chosen in $[-1,1]$ by the cross, or by choosing a point on the corresponding side of $P$ if the extent is exactly one. Each of the four triangles formed by a tip and the corresponding side of $P$ lies in $K$. Outside $P$, these triangles lie in the four separate strips of the cross, with no overlap except sets of area zero. Let $\varepsilon_R,\varepsilon_L,\varepsilon_T,\varepsilon_B$ be the four nonnegative **strip excess areas**, each defined as the strip area of $K$ minus its tip triangle area. Then
$
 xy\ge8,\qquad |K|=x+y+\sum_i\varepsilon_i .
$
Indeed the triangle areas are $r-1,l-1,t-1,b-1$, and together with the square sum to $x+y$.

Assume toward a contradiction $|K|\le M=227/40$. Define $e=M-x-y$, $d=x+y-\sqrt{32}$, and $L=261/100$. Both $e,d\ge0$. Since $x^2-Mx+8\le0$ and likewise for $y$, $x,y>L$: the polynomial at $L$ is $7/20000>0$ and $L<M/2$. Consequently $x,y<M-L=613/200$. We will use
$
 e+d=M-\sqrt{32}<\Delta=\frac{363}{20000},\qquad
 0\le\frac{xy-8}{xy}\le\frac{(x+y)^2-32}{32}\le\frac{M}{16}d.
$
The first strict inequality follows by squaring $M-\Delta>0$; the next uses the arithmetic-geometric mean and $xy\ge8$.

## 2. Pay for a tilted support with strip area
Rescale the bounding box to the unit box by $u=(X+l)/x,\ v=(Y+b)/y$. Write its right tip $(1,\alpha_R)$ and set $h_R=(r-1)/x$ and $a_R=2\varepsilon_R/x$. When $h_R>0$, for either sign of $\sigma$ satisfying $|\sigma|\max(\alpha_R,1-\alpha_R)\le h_R$, the entire rescaled $K$ satisfies
$
 u+\sigma v\le1+\sigma\alpha_R+a_R. \tag{1}
$
To see this for $X\le1$ subtract $\sigma\alpha_R$ and use $u\le1-h_R,\ v\in[0,1]$. For $X>1$, write the right tip as $(r,Y_R)$, the lower/upper square vertices as $A=(1,-1),B=(1,1)$, and $m=\sigma x/y$. The negative oriented flank determinants of triangle $A,(r,Y_R),B$ for $z=(X,Y)$ are
$
 g_-=(1+Y_R)(X-r)-(r-1)(Y-Y_R),\quad
 g_+=(1-Y_R)(X-r)+(r-1)(Y-Y_R).
$
Since $g_-+g_+=2(X-r)\le0$, at most one flank determinant is positive. A positive one exposes the corresponding flank edge: the triangle with that edge and the point $z$ has area $g_\pm/2$, lies in the right strip of $K$ by convexity, and is separated from the tip triangle's interior by the flank line. Thus $g_-^++g_+^+\le2\varepsilon_R$. Now
$
 X-r+m(Y-Y_R)
 =\left(\frac12-\frac{m(1-Y_R)}{2(r-1)}\right)g_-
 +\left(\frac12+\frac{m(1+Y_R)}{2(r-1)}\right)g_+.
$
The two coefficients belong to $[0,1]$: $(1+Y_R)/y\le\alpha_R$ and $(1-Y_R)/y\le1-\alpha_R$. The right side is at most $2\varepsilon_R$, proving (1) after division by $x$. The analogous three inequalities follow by rotations/reflections in box coordinates (the strip and area definitions are unchanged under the corresponding relabelings). The left tip is $(0,\alpha_L)$, the top and bottom tips are $(\beta_T,1),(\beta_B,0)$; set $h_L=(l-1)/x,\ h_T=(t-1)/y,\ h_B=(b-1)/y$ and define $a_L,a_T,a_B$ by replacing the strip label and direction in $a_R$.

Define $A_\Sigma=\sum_i a_i\le2e/L$. Each construction below has normalized area at most $1-g+A_\Sigma+A_\Sigma^2/4$, where $g$ is a certified saving.

## 3. Three constructions
**One side.** If a particular tip has normalized transverse offset $\gamma$ from $1/2$ in absolute value and depth $h>0$, tilt only its side with magnitude $h/(1/2+\gamma)$ and sign reducing average width. For example, the section widths of the right trapezoid at $v\in[0,1]$ are $1+\sigma(\alpha_R-v)+a_R>0$ by (1)'s slope bound and $h<1$. The normalized area is $1-h\gamma/(1/2+\gamma)+a_R$. Thus $g=h\gamma/(1/2+\gamma)$.

**All sides in parallel pairs.** Suppose all four depths are at least $k=19/250$, and all four transverse offsets are at most $D=23/200$. Set $s=k/(1/2+D)$ and choose the two signs of $\sigma=\pm s$. Use the support strips whose linear coordinates are $u+\sigma v$ and $v-\sigma u$. The widths in those linear coordinates are respectively
$
 1+a_R+a_L+\sigma(\alpha_R-\alpha_L),\qquad
 1+a_T+a_B-\sigma(\beta_T-\beta_B).
$
Both positive, they give a parallelogram containing $K$ via (1) and its three analogues. The absolute Jacobian is $1+s^2$. Averaging the two signs, with $a=a_R+a_L,\ c=a_T+a_B$, gives exact normalized area
$
 \frac{(1+a)(1+c)-s^2(\alpha_R-\alpha_L)(\beta_T-\beta_B)}{1+s^2}.
$
Since the product of the transverse differences has absolute value at most $4D^2$, one parallelogram has desired area with $g=s^2(1-4D^2)/(1+s^2)$, using $a+c\le A_\Sigma,\ ac\le A_\Sigma^2/4$.

**Two adjacent sides.** Reflect axes to make right and top deeper (or equal) than left and bottom, respectively. Let $\delta=7/100$. If the two selected tips have offsets at most $\delta$, put $p=h_R/(1/2+\delta),\ q=h_T/(1/2+\delta)$. Use the two signs $\sigma=\pm1$ in
$
 u,v\ge0,\qquad
 u+\sigma p v\le A_\sigma=1+\sigma p\alpha_R+a_R,\qquad
 v-\sigma q u\le B_\sigma=1-\sigma q\beta_T+a_T.
$
These four half-planes contain $K$, and define a quadrilateral with both positive axis intercepts and positive mixed vertex. Indeed $h_R,h_T\le1-2/(M-L)<7/20$ because opposite raw extents are at least 1; hence $p,q<2/3$. Also $a_R,a_T\le2\Delta/L<1/50$. Both $A_\sigma,B_\sigma$ are positive. For sign $+$, the only potentially negative mixed numerator is $A_+-pB_+=1-p(1-\alpha_R+a_T)+pq\beta_T+a_R>0$, since $1-\alpha_R\le1/2+\delta$; for sign $−$, it is $B_- -qA_-=1-q(1-\beta_T+a_R)+pq\alpha_R+a_T>0$. Thus the vertices in cyclic order are
$
 (0,0),(A_\sigma,0),
 ((A_\sigma-\sigma pB_\sigma)/(1+pq),(B_\sigma+\sigma qA_\sigma)/(1+pq)),(0,B_\sigma).
$
Their area is $[2A_\sigma B_\sigma+\sigma q A_\sigma^2-\sigma p B_\sigma^2]/[2(1+pq)]$.
Its two-sign average, writing $a=a_R,c=a_T,\ \alpha=\alpha_R,\beta=\beta_T$, is
$
 \frac{(1+a)(1+c)+pq[(1+a)\alpha+(1+c)\beta-\alpha\beta]}{1+pq}
 \le 1-\frac{pq}{1+pq}(1/2-\delta)^2+(a+c)+ac.
$
In particular one sign has $g=pq(1/2-\delta)^2/(1+pq)$.

## 4. Depth dichotomy and strict contradiction
Let $H_x=(h_R+h_L)/2=1/2-1/x$, $H_y=(h_T+h_B)/2=1/2-1/y$; put
$
 h=\frac12-\frac1L,\qquad S=1-\frac{M}{8},\qquad
 P_0=\frac14-\frac{M-2}{16}.
$
Then $H_x,H_y\ge h$, $H_x+H_y\ge S$ and $H_xH_y=1/4-(x+y-2)/(2xy)\ge P_0$.

* If no depth is below $k$, a tip outside the offset limit $D$ gives the one-side saving at least $kD/(1/2+D)$; otherwise the all-side saving applies.
* If one depth is below $k$, orient the deeper adjacent tips right and top. Their depths are at least $H_x,H_y$. Up to swapping axes, the shallower left depth below $k$ gives $h_R\ge 2H_x-k$. Therefore
$
 h_R h_T\ge P_0+(H_x-k)H_y\ge J=P_0+(h-k)(S-h).
$
For the last inequality, the product is increasing in both arguments for $H_x,H_y\ge h>k$. As $S>2h$, decrease the arguments to sum $S$; on that line the quadratic $(H_x-k)(S-H_x)$ is concave, and the smaller endpoint at $H_x=h$ gives the stated bound. A selected tip outside the limit $\delta$ yields the one-side saving $h\delta/(1/2+\delta)$; if neither is outside, the adjacent saving applies with $pq\ge J/(1/2+\delta)^2$.

The following purely rational inequalities now finish the proof (see checker):
$
 \begin{split}
 R_*&=\frac{2\Delta}{L}+\left(\frac{\Delta}{L}\right)^2<\frac7{500},\\
 \frac{kD}{1/2+D},\quad
 \frac{s^2(1-4D^2)}{1+s^2},\quad
 \frac{h\delta}{1/2+\delta},\quad
 \frac{J(1/2-\delta)^2}{(1/2+\delta)^2+J}
 &>\frac7{500}.
 \end{split}
$
Since $M/16<2/L$, the box overshoot, support paddings and their product in total have normalized cost at most
$
 \frac{xy-8}{xy}+A_\Sigma+\frac{A_\Sigma^2}{4}
 \le \frac{M}{16}d+\frac2Le+\frac{e^2}{L^2}<R_*.
$
There is consequently a normalized quadrilateral of area less than $8/(xy)$, i.e. one of physical area strictly less than $8$, a contradiction. Hence $|K|>227/40$ in the normalization. This proves the pointwise strict upper bound.

## References
- W. Kuperberg, *On minimum area quadrilaterals and triangles circumscribed about convex plane regions*, Elemente der Mathematik **38** (1983), 57–61. [Primary article](https://www.e-periodica.ch/cntmng?pid=edm-001%3A1983%3A38%3A%3A217). This is the strict qualitative result and sharp affine-regular-pentagon conjecture.
- F. Fodor and F. Grundbacher, *On the minimal area of quadrangles circumscribed about planar convex bodies*, Discrete Mathematics **349** (2026), 115087, [DOI](https://doi.org/10.1016/j.disc.2026.115087), [full article](https://publicatio.bibl.u-szeged.hu/39648/1/1-s2.0-S0012365X26001111.pdf). Theorem 1.1 has constant $(1-2.6\cdot10^{-7})\sqrt2$. Section 2 records existence and midpoint property, Varignon, and Ismailescu's bounding-box reduction.
- V. Vígh, *A note on Kuperberg's quadrilateral conjecture*, [arXiv:2610.08168](https://arxiv.org/abs/2610.08168), October 2026. A different global $\sqrt2$ theorem with chord-parallel supporting sides, and a stronger chord-parallel conjecture; neither is claimed here.
- T. Tanaka, *Explicit 141/100 Upper Bound for Kuperberg's Planar Quadrilateral Conjecture*, [Palomar Dec 5 2026 announcement](https://delphi.science/r/palomar/PALOMAR-2026-12-05-000045), [pinned primary Lean master declaration](https://github.com/truth-mines/kuperberg-quadrilateral-bound/blob/efedbaef187eac5f86743b8cc293614285b26679/KuperbergQuadrilateral/MainBound.lean#L72) and [proof overview at same commit](https://github.com/truth-mines/kuperberg-quadrilateral-bound/blob/efedbaef187eac5f86743b8cc293614285b26679/PROOF.md). The master declaration was read: compact convex bodies with nonempty interior in EuclideanSpace $\mathbb R$ (Fin 2); convex hull of four points and Lebesgue volume; exact bound $141/100$ with no further hypothesis. The proof uses two excess regions, corner geometry and a 1188-leaf Lean certificate; the checker was not replayed here. This note shares the classical normalization and area-charging idea but uses a different one-/two-/four-side construction, with only elementary rational inequalities. No novelty priority or sharpness claim.

## AI Usage

This work is part of OpenSmallProblems. OpenAI’s Dot developed the tilted-support construction, checked the rational inequalities, and prepared the draft. Alexey Kravatskiy directed and curated the research.

