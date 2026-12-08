# A circumcontact bound for the three-dimensional Pál problem

## Abstract

Every three-dimensional convex body of minimum width $w$ has volume at least $569w^3/2500$. This raises Bezdek's lower bound $2w^3/9$ [2] by 2.42%, and improves our earlier bound $59w^3/(150\sqrt3)$ [4]. We form a tetrahedron from four contacts of the least enclosing ball. A concentric ball gives extra volume across the triangular faces, and the width constraints force additional volume beyond the planes through opposite edges. Two scalar parameters suffice for an exact interval certificate.

## Normalize and extract four circumcontacts

Scale $w=1$, let $c=569/2500$, $D=3\sqrt3 c$, and suppose $V(K)<c$. Denote diameter, inradius, circumradius by $d,r_{\mathrm{in}},R$. In the direction of a diametrical segment the length of parallel fibres is concave on the planar projection, with maximum $d$. Its superlevel at height $t$ contains the projection contracted by $1-t/d$ about a maximum fibre, so $V(K)\ge d\,\mathrm{area}(\mathrm{proj}\,K)/3\ge d/(3\sqrt3)$ by planar Pál. Also $3V(K)\ge r_{\mathrm{in}} S(K)\ge 4r_{\mathrm{in}}/\sqrt3$ by support integration and Cauchy's projection formula. Thus $d<D,\ r_{\mathrm{in}}<D/4$.

Put the center of the least enclosing ball at the origin. Since $h_K(u)\le R$ and $h_K(u)+h_K(-u)\ge1$, $K\supset(1-R)B$ if $R<1$, and $r_{\mathrm{in}}+R\ge1$ in all cases. This is a concentric ball, not the actual inball, and neither is assumed to lie in the tetrahedron below.

The circumcontacts positively balance the origin: otherwise strict separation and compactness allow shrinking the enclosing ball after a small translation. Select a minimal balanced list $P_i$ of at most four, with positive weights $\sum_i\lambda_i=1$, $\sum_i\lambda_i P_i=0$. They are affinely independent. The identity $R^2=\sum_{i<j}\lambda_i\lambda_j |P_i-P_j|^2\le d^2(1-1/k)/2$ for $k$ contacts implies $R\le\sqrt{3/8}d<1$. It rules out $k\le3$ since $1-D/4>D/\sqrt3$. These same inequalities give $d>23/20$. Hence four circumcontacts define an interior-origin tetrahedron $T\subset K$. Write $r=1-R$, and $rB\subset K$.

## Deficits and quantitative matrix fractional Jensen

Set $a=d/(2\sqrt2)$; use regular vertices $a\sigma$ with parity $\sigma_1\sigma_2\sigma_3=+1$, and write the physical vertices $P_\sigma=aL\sigma+b$. Here $L$ is invertible; $M=L^TL$. Put $e_{ij}=1-|P_i-P_j|^2/d^2\ge0$ for the six edges, $E=\sum e_{ij}$. Group the opposite edges by missing coordinate index $i$, calling their summed deficit $a_i$, and let $t_i=M_{jk}$ for the complementary indices. Comparing the reference edge vectors $2a(\mathbf e_j\pm\mathbf e_k)$ gives
$$
m_i:=M_{ii}=1+a_i-E/2,\quad
t_i=(e_--e_+)/2,\quad
\operatorname{tr}M=3-E/2,\quad
\|t\|_1\le E/2.
$$
The order of the two edges in each group is chosen to match the sign. From the four equal circumsphere equations and $\sigma_i\sigma_j=\sigma_k$, $L^Tb=-at$ and $R^2/a^2=3-E/2+t^TM^{-1}t$. Define
$$
\xi=3-8R^2/d^2=E/2-t^TM^{-1}t.
$$
The contact inequalities give $\xi\ge0$, and $\xi\le E/2$. The hypothesis $R/d>(1-D/4)/D$ gives $\xi<3249/20000=.16245$.

The equilibrium also gives row identities: from $\sum_j\lambda_j |P_i-P_j|^2=2R^2$,
$$
\lambda_i+\sum_{j\ne i}\lambda_j e_{ij}=\ell:=(1+\xi)/4.
$$
Therefore $\lambda_i\le\ell$ and $\sum_{i<j}(\lambda_i+\lambda_j)e_{ij}=4\ell-1=\xi$. Every pair weight is at least $1-2\ell>0$, giving $E\le2\xi/(1-\xi)<.39$. In particular all the following corner matrices are positive definite.

At fixed $E$, the pair $(M,t)$ is a convex combination, with weights $p_j=e_j/E$, of six single-edge-deficit corners $e_j=E$. When $E=0$ the conclusions are immediate. At a corner $M_j$ has eigenvalues $1-E,1,1+E/2$, and $t_j=\pm(E/2)\mathbf e_i$ lies in the last eigenline, by the displayed affine form. Thus throughout $(1-E)I\preceq M\preceq(1+E/2)I$. Put $y_j=M_j^{-1}t_j=\pm E\mathbf e_i/(2+E)$, and $y=M^{-1}t$. The exact identity
$$
\sum_j p_j t_j^T M_j^{-1}t_j-t^TM^{-1}t
=\sum_jp_j(y_j-y)^TM_j(y_j-y)
$$
follows by expansion. Its left side is $\xi-E/(2+E)$. Its right side is at least $(1-E)(E^2-4\|t\|^2)/(2+E)^2$, using ordinary Euclidean variance at the mean $\sum p_jy_j=2t/(2+E)$ instead of at $y$. In particular the **full test domain** is
$$
0\le E\le .39,\quad 0\le\xi\le .16245,\quad E/(2+E)\le\xi\le E/2.
$$
The combination of this Jensen variance and $M^{-1}\preceq (1-E)^{-1}I$ gives a lower bound $u$ for $\|t\|^2$, by taking the maximum of 0 and
$$
(1-E)(E/2-\xi),\qquad
 E^2/4-\frac{(2+E)^2}{4(1-E)}\left(\xi-\frac E{2+E}\right).
$$
Any $0\le p\le \min(E,4u/E)$ is a valid lower bound on the largest single-edge deficit: $\max |t_i|\ge\|t\|^2/\|t\|_1\ge 2u/E$ and an edge in this pair has deficit at least $2|t_i|$. Put $p=0$ if $E=0$.

## Disjointness of face and strip additions

The three opposed edge strips are the physical images of $-1\le y_i\le1$ in the coordinates $b+aLy$. Group $i$ strip width is $H_i=2a/\sqrt{(M^{-1})_{ii}}$. Its nearer plane is at distance $a(1-|(M^{-1}t)_i|)/\sqrt{(M^{-1})_{ii}}$ from the origin. The following details prove a uniform floor. In the Schur complement for coordinate $i$, write its row coupling to the other coordinates as $g$, with $\|g\|\le(E-a_i)/2$, the other minor as $N\succeq(1-E)I$, and $\delta=(E-a_i)^2/[4(1-E)]$. Then $(M^{-1})_{ii}=1/(m_i-g^TN^{-1}g)$. The numerator of $|(M^{-1}t)_i|$ is at most $a_i/2+\delta$ and its denominator at least $m_i-\delta$. Hence the nearer plane is at least
$$
a\left(\sqrt{m_i-\delta}-\frac{a_i/2+\delta}{\sqrt{m_i-\delta}}\right)
$$
away. At fixed $E$ this bracket increases with $a_i$: with $\delta$ fixed its derivative is $(a_i/2+\delta)/(2(m_i-\delta)^{3/2})$, and decreasing $\delta$ increases the bracket. Its value at $a_i=0$ decreases as $E$ increases. At $E=.39$ it is above $197/250$; at $d>23/20$ the distance is thus greater than .32. The verifier proves these rational comparisons, and $r\le D/4<.296$. Consequently $rB$ is inside all six strip halfspaces.

The outward regular face normals satisfy $u\cdot v=-1/3$; their images by $L^{-T}$ still have negative pairwise dot products because $|u-v|^2=2|u+v|^2$ and $M^{-1}$ has condition number $<(1+.39/2)/(1-.39)<2$. Each physical face has positive support distance $q_j$ from the origin. If a point of the ball crossed two face planes, the nearest point in the intersection of their exterior closed halfspaces would have to be on both planes. The perpendicular foot on either single plane cannot satisfy the other inequality, from the negative angle dot product and positive support distances. But their common edge line lies in an edge-strip boundary plane, at distance greater than .32. Contradiction. Thus the ball can cross at most one face at a time. Each of the four face frusta defined below is inside all other face halfspaces (both its base and ball top are); the four exterior regions have disjoint interiors. The entire central construction is within every edge strip, because it belongs to $\operatorname{conv}(T,rB)$.

## The volumetric estimates

**Four face frusta.** For a triangular face of area $A$, perimeter $P$, support $q$, put $H=(r-q)_+$. If $H>0$ choose $\gamma=19r/2$, $\epsilon=\gamma H^2/(9A)$, and take the circular disc of $rB$ at height $r-\epsilon$ with radius $b_0$. The hull of face and disc has section areas given by planar Steiner, and hence exterior volume $(H-\epsilon)(A+P b_0/2+\pi b_0^2)/3$. Here $A>.47,\ q>.09,\ r<.296$, verified by Heron, the determinant lower bound below, and $A_j q_j=3V(T)\lambda_j$ with $\lambda_j\ge1-3\ell$. Thus $H<.206$, $x=\gamma H/A<4$, and $3\sqrt3(2r-\epsilon)\ge\gamma$. The equilateral-triangle area maximum for fixed perimeter gives $P b_0/2\ge\sqrt{3\sqrt3 A}\,b_0\ge\sqrt{A\gamma\epsilon}=\gamma H/3$; also $\pi b_0^2\ge(3/5)\gamma\epsilon$, since $\pi/(3\sqrt3)>3/5$. Subtracting $AH/3$ leaves at least
$$
\frac{\gamma H^2}{3}\left(\frac29+\frac{4x-x^2}{135}\right)\ge\frac{19r}{27}H^2.
$$
When $H=0$ no addition is needed. Together with $T$ and $3V(T)=\sum A_j q_j$, we obtain volume at least $r S(T)/3+(19r/27)\sum(r-q_j)_+^2$ inside all strips.

**Opposite-edge cap pair.** For edges with vectors $v_1,v_2$ and plane separation $H_i$, set $C=|v_1\times v_2|$, so $V(T)=CH_i/6$. Width at least one gives points with nonnegative exterior excesses $\Delta_+,\Delta_-$ whose sum is at least $1-H_i$. If one excess $\Delta>0$, interpolate from its exterior point to the endpoints of the opposite edge until reaching the nearer support plane. The nearer original edge and the interpolation segment are in that plane, and the second has scale $\Delta/(H_i+\Delta)$. A planar hull of two segments of directions $u,v$ has area at least $|\det(u,v)|/2$: along the first base segment, the two triangles to the endpoints of the second have additive areas if on opposite sides, and otherwise the greater height is at least their height difference. Cone this hull to the exterior point. The cone lies in $K$, is outside that one support plane except at its base, and has volume at least $C\Delta^2/[6(H_i+\Delta)]$. If $\Delta=0$, take no volume. Convexity and monotonicity in $\Delta$ give pair volume at least $V(T) f(H_i)$, where $f(h)=(1-h)^2/[h(1+h)]=1+1/h-4/(1+h)$. On the entire relevant geometric interval $1/2<H_i<1$ it is decreasing and convex, by differentiation. The lower width bound follows from the nearer-plane bounds; the upper follows from $M\preceq(1+E/2)I$, as checked. All exterior contributions avoid the central face volume.

**Multiplicity.** Two contributions from a single strip do not overlap in volume. Multiplicity among all contributions is at most two away from the region simultaneously exterior to all three strips, and at most three everywhere. If $C_\Sigma=V(T)\sum_i f(H_i)$ and the volume of the triple exterior region within the circumball is at most $J$, the additional union volume is at least $\max(C_\Sigma/3,(C_\Sigma-J)/2)$.

To bound $J$, use $y_i=\sigma_i(1+u_i)$ in the coordinates $b+aLy$, with signs $\sigma_i$ and $u_i>0$. The circumball inequality is $y^TMy-2t\cdot y\le\operatorname{tr}M$. At a positive-parity corner the constant is zero relative to $\operatorname{tr}M$; the linear coefficients are positive since $\sigma_i[(M\sigma)_i-t_i]\ge1-E$ by the bounds on $m_i$, row off-diagonals and $|t_i|$. No exterior triple region arises there. At a negative-parity corner set $s=t\cdot\sigma$. The relative constant is $-4s$; the coefficient on $u_i$ is $2(m_i-s)$ (use $\sigma_i\sigma_j=-\sigma_k$); the quadratic remainder is nonnegative. Thus for $s>0$ the region lies in $\sum (m_i-s)u_i\le2s$, and is empty for $s\le0$, since $m_i-s\ge1-E+a_i>0$. Its physical volume is at most $V(T)s^3/[2\prod(m_i-s)]$ using $V(T)=8a^3|\det L|/3$. The product is at least $(1-E)^2$ (multiply factors $1-E+a_i$ and keep the constant plus linear terms, using $\sum a_i=E$). The sum of $(t\cdot\sigma)_+^3$ over negative parity is at most $E^3/4$: it is convex in $t$, and at each axial corner $\pm E\mathbf e_i/2$ of the containing $\ell^1$ ball exactly two terms are $(E/2)^3$. Hence $J\le V(T)E^3/[8(1-E)^2]$.

## Synthetic diameter and two-dimensional gate

At fixed shape replace the actual $d$ by a larger synthetic value up to $D$, dilating the tetrahedron and putting $r(d)=1-R(d)$. This does not assert a new body of width one. It only decreases the lower expression already proved at the actual $d$. Indeed $rS(T)$ is proportional to $d^2(1-R(d))$, decreasing because $R(d)>2/3$; each $r(r-q_j)_+^2$ decreases; each $V(T)f(H_i)$ is a positive constant times $d^2(1-H_i)^2/(1+H_i)$, decreasing for $1/2<H_i<1$, and the expression $J=V(T)E^3/[8(1-E)^2]$ increases. Thus it suffices to evaluate at $d=D$, where $r=1-D\sqrt{(3-\xi)/8}$.

Use $m=1-E/6,\ v_d=D^3/(6\sqrt2),\ A_{\max}=\sqrt3 D^2/4$. The two-dimensional verifier implements precisely the following conservative bounds.

1. **Surface.** If a face's three edge deficits sum to $z$, Heron gives

$A\ge A_0(z):=(D^2/4)\sqrt{3-2z-z^2}$, by dropping nonnegative mixed products of deficits. Each $A\le A_{\max}$ by the perimeter inequality and side lengths at most $D$. The displayed square root is concave on $[0,E]$, and the four face deficit sums total $2E$. Apply its chord lower bound to get $S(T)\ge S_-=2(A_{\max}+A_0(E))$.

2. **Tetrahedral volume.** $V(T)=v_d\sqrt{\det M}$, where concavity of log determinant over the six positive definite single-edge corners gives $\det M\ge(1-E)(1+E/2)$. Write $F=\operatorname{tr}(M-mI)^2=\sum(a_i-E/3)^2+2\|t\|^2\ge F_0=(6u-E^2/3)_+$ using $\sum a_i^2\ge4\|t\|^2$. Three real deviations of eigenvalues from $m$ sum to zero; their product is at most $F^{3/2}/(3\sqrt6)$ (by maximizing on a circle; equality at deviations proportional to $(2,-1,-1)$). Therefore $\det M\le m^3-mF_0/2+F_0^{3/2}/(3\sqrt6)$, since this function of $F$ is decreasing for $F<6m^2$ and $F\le3E^2$. The upper bound may also be cut by $m^3$. Call the resulting volume bounds $V_-,V_+$.

3. **Edge sum.** By the Schur complement, $H_i^2\le(D^2/2)(m_i-(\|t\|^2-t_i^2)/(1+E/2))$. Thus the mean $H_i$ is at most $h_*=(D/\sqrt2)\sqrt{m-2u/[3(1+E/2)]}$. By Jensen and decreasing $f$, $C_\Sigma\ge3V_-f(h_*)$. Use $J\le V_+ E^3/[8(1-E)^2]$.

4. **Face-square bonus.** For a group of faces with total area $S_G$ and opposite contact weight sum $W$, weighted Cauchy and $A_iq_i=3V(T)\lambda_i$ give
$$
A_{\max}\sum_{i\in G}(r-q_i)_+^2\ge S_G(r-3V_+ W/S_G)_+^2.
$$
The right side increases with $S_G$; one choice is the whole group with $W=1$, $S_G\ge S_-$. The other splits the two faces opposite the endpoints of an edge of maximum deficit from the remaining two. The two first faces omit that edge, thus have aggregate area at least $S_A=2A_0(E-p)$; the other two aggregate area at least $S_B=2A_0(E)$. By adding the two endpoint row identities, $W\le2\ell/(1+p)$. After replacing both areas by these lower bounds, the convex sum of the two face expressions has an unrestricted minimum at $W_0=S_A/(S_A+S_B)$, by Jensen with the weighted means (including the zero plateau). The constrained minimum is attained at $W_*=\min(W_0,2\ell/(1+p))$. Use the larger bonus from the single and split group bounds.

The exact [interval verifier](verify.cjs) checks the rational guards and all boxes. It uses BigInt multiples of $10^{-18}$ with outward signed division, exact rounded square roots via integer Newton iteration, and closed intervals on each bisection. It rejects a box only by separation from $E/(2+E)\le\xi\le E/2$, or accepts it by a strict lower value above $569/2500$. Replay: PASS, 221 tested boxes, 31 empty, 80 strictly accepted leaves, maximal depth 15. This contradicts $V(K)<c$.

## AI Usage

OpenAI’s Dot developed and checked the proof, built the certificate, and prepared the note. Alexey Kravatskiy directs the project and curates the results.

## References

1. J. Pál, *Ein Minimumproblem für Ovale*, Mathematische Annalen **83** (1921), 311–319. [DOI](https://doi.org/10.1007/BF01458387).
2. K. Bezdek, *Tarski's plank problem revisited*, in *Geometry—Intuitive, Discrete, and Convex*, Springer (2013), Theorem 6.2 and Remark 6.3. [arXiv:0903.4637](https://arxiv.org/abs/0903.4637).
3. J. Dibble and J. A. Hoisington, *Area and antipodal distance in convex hypersurfaces* (2026), Remark 3.7 and Appendix A.13. [arXiv:2604.02667v3](https://arxiv.org/html/2604.02667v3).
4. A. Kravatskiy, *A Contact–Chord Bound for the Three-Dimensional Pál Problem*, OpenSmallProblems (2026). [Earlier proof](https://github.com/alexlegeartis/OpenSmallProblems/tree/a41a9a8277c7a5236503b158858cd53147c4cfd5/results/geometry/pal-isominwidth-three).
5. H. T. Croft, K. J. Falconer and R. K. Guy, *Unsolved Problems in Geometry*, Springer (1991), Problem A18. [DOI](https://doi.org/10.1007/978-1-4612-0963-8).
