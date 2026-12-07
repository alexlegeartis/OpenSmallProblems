# Visibility Bounds for Square Grids at Sixty Degrees

Alexey Kravatskiy · 6 December 2026

## Abstract

Three square grids rotated by $0^\circ$, $60^\circ$, and $120^\circ$, with arbitrary translations, form a planar dense forest. The visibility length of their union has exact order $\varepsilon^{-2}$; for the first two grids alone it has exact order $\varepsilon^{-3}$. For the three-grid upper bound, leading angular errors cancel in a weighted sum of three quadratic norms. For the matching lower bound, a Pell sequence gives three nearly parallel dual directions and hence long corridors avoiding all three grids.

## Setting and result

A set has visibility length $V(\varepsilon)$ if every segment of that length comes within distance $\varepsilon$ of the set. Below, $V_F(\varepsilon)$ denotes the infimum of all such lengths for $F$. Shirandami [1, Problem 1.2] asks for the visibility achievable by a given union of translated lattices. In the plane, [1, Theorem 1.2] gives an almost-everywhere bound $O_\eta(\varepsilon^{-1-2/(k-1)-\eta})$ for $k$ rotated grids, for every $\eta>0$. We give deterministic bounds for a specific pair and triple with the loss $\eta$ removed.

Let $R$ be rotation by $\pi/3$. For arbitrary translations $t_0,t_1,t_2\in\mathbb R^2$ put
$$
 F_k=\bigcup_{i=0}^{k-1} (R^i\mathbb Z^2+t_i), \qquad k\in\{2,3\}.
$$
**Theorem.** For $0<\varepsilon\le1/32$,
$$
 \frac{9}{524288}\varepsilon^{-3}<V_{F_2}(\varepsilon)\le432\varepsilon^{-3}.
$$
For $0<\varepsilon\le1/128$,
$$
 2^{-22}\varepsilon^{-2}<V_{F_3}(\varepsilon)
 \le125\varepsilon^{-2}.
$$
The three-grid upper bound holds throughout $0<\varepsilon\le1$.

## A short normal to a missed segment

If a segment of length $L\ge6/\varepsilon$, in unit direction $e$, misses the closed $\varepsilon$-neighbourhood of an isometric square grid and $0<\varepsilon\le1$, there is a nonzero vector $z$ of its dual lattice with
$$
 \|z\|\le3/\varepsilon,\qquad |z\cdot e|\le 2/L. \tag{1}
$$
In grid coordinates, exchange coordinate axes if needed so that $|e_x|\ge1/\sqrt2$. Take the $N$ consecutive integer $x$ coordinates along the segment, with $N\ge L/\sqrt2-1\ge L/2$. The corresponding $y$ coordinates are $\beta+j\alpha$, $0\le j<N$, after taking the slices in increasing $x$ order, where $\alpha=e_y/e_x$ and $|\alpha|\le1$. None is within $\varepsilon$ of an integer.

Dirichlet's pigeonhole argument gives a reduced fraction $p/q$ with $1\le q\le N$ and $|q\alpha-p|\le1/N$. Modulo one, the first $q$ true values lie within $1/N$ of the respective points of a translated uniform $q$-point grid. One true value has distance at most $1/(2q)+1/N$ from an integer, so $\varepsilon<1/(2q)+1/N$. Since $1/N\le\varepsilon/2$, we have $q<1/\varepsilon$. Now take $z=(-p,q)$ in grid coordinates. The bounds $|p|\le q+1\le2q$ and $|z\cdot e|\le |q\alpha-p|$ give (1).

## Two grids: a matching Pell construction

Let $J(x,y)=(-y,x)$, so $R=(I+\sqrt3 J)/2$. For nonzero integral vectors $u,v$, put $A=\det(u,v)$ and $B=u\cdot v$. Then
$$
 2\det(u,Rv)=A+\sqrt3 B,\qquad
 |A-\sqrt3 B|\le 2\|u\|\|v\|.
$$
The integer $A^2-3B^2$ is nonzero: otherwise rationality forces $A=B=0$, contrary to $A^2+B^2=\|u\|^2\|v\|^2$. Therefore $|\det(u,Rv)|\ge1/(4\|u\|\|v\|)$. For a jointly missed segment use (1) with $z_0=u$ and $z_1=Rv$. Evaluate the determinant in the frame with first axis $e$ to obtain $|\det(u,Rv)|\le 2(\|u\|+\|v\|)/L$. Thus $L\le432\varepsilon^{-3}$, and the shorter-segment case obeys the same bound.

For the converse, choose integers $p,q$ from $p+\sqrt3q=(2+\sqrt3)^m$, $m\ge1$. They satisfy $p^2-3q^2=1$ and $\sqrt3q<p\le2q$. For $u=(3q,p)$ and $v=(p,-q)$,
$$
 2\det(u,Rv)=-(p-\sqrt3 q)^2=-1/(p+\sqrt3q)^2.
$$
This nonzero determinant lets us choose $x$ with $u\cdot(x-t_0)=Rv\cdot(x-t_1)=1/2$. Take the segment $x+se$, $|s|\le18q^3$, with $e$ perpendicular to $u$. Its first phase is constant and its second phase drifts by at most $1/4$, since $|Rv\cdot e|\le1/(72q^3)$. For $\varepsilon\le1/(32q)$, passage to the closed $\varepsilon$-tube perturbs each phase by at most $1/8$ because $\|u\|,\|v\|<4q$. Neither phase can be integral, so the tube contains no point of either grid.

For given $\varepsilon\le1/32$, choose the largest Pell denominator $q\le1/(32\varepsilon)$. The next denominator is $p+2q\le4q$, so $q>1/(128\varepsilon)$. The empty segment has length $36q^3>9\varepsilon^{-3}/524288$.

## Three grids: cancellation between real embeddings

Assume a segment of length $L\ge8/\varepsilon$ is missed by all three grids. By (1) choose $z_i=R^i u_i$ with $u_i\in\mathbb Z^2\setminus\{0\}$. Write $r_i=\|z_i\|\le Q=3/\varepsilon$ and $N_i=r_i^2\in\mathbb Z$. Choose the signs of the $u_i$ so that the $z_i$ point into the same open semicircle about a fixed perpendicular to $e$. This is possible since $r_i\ge1$ and $|z_i\cdot e|\le2/L<1$. Use real angles $\phi_i$ in that semicircle, and cyclically put $\delta_i=\phi_{i+1}-\phi_i$, with indices modulo three. Then $\sum_i\delta_i=0$. Define $d_i=\det(z_i,z_{i+1})=r_i r_{i+1}\sin\delta_i$. Taking the determinant in the frame with first axis $e$ gives
$$
 |\sin\delta_i|\le\frac{2}{L}(1/r_i+1/r_{i+1})\le\tfrac12. \tag{2}
$$

Conjugation $\sigma$ in $\mathbb Q(\sqrt3)$ sends $R$ to $R^{-1}$ and $z_i$ to $R^{-2i}z_i$. Thus $\sigma(d_i)=r_i r_{i+1}\sin(\delta_i-2\pi/3)$; for the wrap from index two to zero, the shift $4\pi/3$ gives the same sine. The relative rotation defining $d_i$ is $R$ or $R^{-2}=-R$, so the two-grid norm calculation shows that $4d_i\sigma(d_i)$ is a nonzero integer. In particular
$$
 \mathcal A=4\sum_i N_{i+2}d_i\sigma(d_i)\in\mathbb Z.
$$
Put $s_i=\sin\delta_i$ and $S=\sum_i s_i^2$. The identity $\sum_i\sin(2\delta_i)=-4s_0s_1s_2$ yields
$$
 \frac{\mathcal A}{4r_0^2r_1^2r_2^2}
 =\sum_i\sin\delta_i\sin(\delta_i-2\pi/3)
 =-\tfrac12S+\sqrt3 s_0s_1s_2 .
$$
Here $S>0$, and $|s_0s_1s_2|\le S/4$ by (2) and $2|s_0s_1|\le s_0^2+s_1^2$. The right side is strictly negative and has magnitude less than $S$. Applying (2) to each term now gives
$$
 1\le|\mathcal A|<4r_0^2r_1^2r_2^2S
 \le \frac{192Q^4}{L^2}
 =\frac{15552\varepsilon^{-4}}{L^2}.
$$
Consequently $L<125\varepsilon^{-2}$. The case $L<8/\varepsilon$ already obeys this bound.

## Three grids: a matching Pell construction

Again let $T=p+\sqrt3q=(2+\sqrt3)^m$, $m\ge1$, and put $t=T^{-1}=p-\sqrt3q$. Define $A=3q-p$, $B=3(p-q)$ and take the dual vectors
$$
 z_0=(4A,2),\qquad z_+=R(A,2-B),\qquad z_-=R^{-1}(A,2+B).
$$
The last vector belongs to the third grid's dual lattice because $R^{-1}\mathbb Z^2=R^2\mathbb Z^2$. The new ingredient is that both determinants with $z_0$ have cancellation of their leading terms. Direct multiplication by the rotation matrices gives
$$
 \det(z_0,z_\pm)
 =(3A-\sqrt3B)\ \pm\ (2\sqrt3 A^2-2AB+2\sqrt3)
 =-3(1+\sqrt3)t\ \pm\ (6+4\sqrt3)t^2.
$$
For the last equality use $A=((\sqrt3-1)T-(\sqrt3+1)t)/2$ and $\sqrt3A-B=-(3+\sqrt3)t$. All three normals are nonzero. Indeed $q\le A<3q/2$, $0<B\le3q$, and the displayed vectors have norms smaller than $9q$, with $\|z_0\|\ge4q$. Since $T>3q$ and $t<1/3$, the determinant identity gives $|\det(z_0,z_\pm)|<5/q$. Thus for a unit vector $e$ perpendicular to $z_0$ we have $|z_\pm\cdot e|<5/(4q^2)$.

For arbitrary translations, choose a point $x$ for which each of
$$
 z_0\cdot(x-t_0),\qquad z_+\cdot(x-t_1),\qquad z_-\cdot(x-t_2)
$$
is at distance at least $1/8$ from the integers. To see that such an $x$ exists, average over a long interval on any line to which none of the normals is perpendicular. Each phase is affine with nonzero slope, so the limiting fraction of that interval at distance less than $1/8$ from an integer is $1/4$. The union of the three bad sets has limiting upper fraction at most $3/4$.

On the segment $x+se$ with $|s|\le q^2/32$, each phase drifts by less than $5/128$. The closed $\varepsilon$-tube adds a change less than $9/128$ if $\varepsilon\le1/(128q)$. Their sum is smaller than the initial margin $1/8$, so the tube avoids all three grids. For given $0<\varepsilon\le1/128$, choose the largest Pell denominator $q\le1/(128\varepsilon)$. The next denominator is at most $4q$, so $q>1/(512\varepsilon)$. The missed segment has length $q^2/16>2^{-22}\varepsilon^{-2}$.

## Scope

The orders are sharp for these two configurations, not necessarily optimal over arbitrary pairs or triples of lattices. The grids have finite density, but their union is not uniformly discrete. Indeed $\mathbb Z^2+R\mathbb Z^2$ contains $(\mathbb Z+\sqrt3\mathbb Z)^2$, by taking differences of twice the rotated coordinate vectors and the original vectors. This group is dense and gives arbitrarily close distinct points for any translations. The exponent one relevant to the planar Danzer problem [3, 4] is not obtained here.

For comparison, Adiceam, Solomon and Weiss [2, §7.1] obtain $O(\varepsilon^{-3})$ for the explicit three-grid Peres example. Their different construction in [2, Theorem 1.3(ii)] requires the additional property of uniform discreteness. The estimate above uses neither random rotations nor numerical search.

## Lean replay

[Upper and lower bound replays](lean/README.md). The [short-normal replay](lean/SHORT_NORMALS.md) derives the coordinate projection estimates from a missed segment, taking standard reduced Dirichlet approximation as an explicit input. The separate [upper-bound replay](lean/UPPER.md) checks the rotation identities, quadratic-integer argument and passage from those estimates to the constant 125. The files are not yet composed into a single real visibility theorem. The lower replay checks the Pell recurrence and exact phase budget from the supplied geometric realization.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. V. Shirandami, *Dense forests constructed from grids*, Math. Z. **305** (2023), article 15. [DOI](https://doi.org/10.1007/s00209-023-03331-5).
2. F. Adiceam, Y. Solomon and B. Weiss, *Cut-and-project quasicrystals, lattices, and dense forests*, J. London Math. Soc. **105** (2022), 1167–1199. [DOI](https://doi.org/10.1112/jlms.12534).
3. L. Danzer, *Convexity*, Proc. Coll. Copenhagen (1965), p. 310; cited in R. P. Bambah and A. C. Woods, *On a problem of Danzer*, Pacific J. Math. **37** (1971), 301–306. [Journal PDF](https://msp.org/pjm/1971/37-2/pjm-v37-n2-p02-p.pdf).
4. Y. Solomon and B. Weiss, *Dense forests and Danzer sets*, Ann. Sci. Éc. Norm. Supér. **49** (2016), 1053–1074. [DOI](https://doi.org/10.24033/asens.2303).
