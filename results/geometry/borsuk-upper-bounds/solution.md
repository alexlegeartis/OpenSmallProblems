---
title: "Improved Borsuk Upper Bounds in Low Dimensions"
author: Alexey Kravatskiy
date: 6 December 2026
abstract: |-
  We prove that the Borsuk number is at most 30 and 44 in dimensions six and seven, respectively, and at most 79, 145, 275, 533, 1047, 1937, and 3433 in dimensions eight through fourteen. For dimensions fifteen through twenty, the bounds are 6085, 11233, 20737, 39457, 75077, and 145769. A single acute angular construction gives the displayed bounds from dimension eight onward and improves Tolmachev's general formula for every dimension at least twenty. The constructions split Lassak’s lens into bands that reuse horizontal labels. In six dimensions, four extra labels handle the directions not covered by the same-label estimates.
documentclass: article
fontsize: 11pt
geometry: margin=0.85in
hyperrefoptions: hidelinks
---

# Statement and setup

For a bounded set $A\subset\mathbb R^n$ of positive diameter, let $b(A)$ be the least number of sets of strictly smaller diameter that cover it, and let $b(n)=\sup_A b(A)$. Borsuk's question [1] asks whether $b(n)=n+1$. Tolmachev [2, Theorem 2] gives $b(8)\le89$.

**Theorem 1.** $b(8)\le79$.

After taking closure and normalizing the diameter to one, Jung's theorem places $A$ in a smallest enclosing ball of radius $r\le R=2/3$. Translate and rotate so its center is zero and one contact point is $re_8$. The ball of radius $R$ centered at $(r-R)e_8$ contains the first ball and shares that contact point. Translating its center to zero puts $A$ in Lassak's lens $L=B(0,R)\cap B(Re_8,1)$, with closed balls, as in [2, Proposition 3.3].

We use the heights $t=41/100$ and $s=9/20$. Below $t$ we use 78 spherical cells. Between $t$ and $s$ we use a new assignment to the same 78 labels. Above $s$ we need just one more piece.

# Dimension eight: angular assignments

Put $a=2359/1000$. Use the normal cells of $\{\pm a e_i:1\le i\le7\}\cup\{h\in\{-1,1\}^7:\prod h_i=1\}$ on $S^6$, with the label of a cell given by its generating vector. Each normal cell comprises directions maximizing the dot product with its label. By [2, Proposition 5.2], within a cell the dot products are at least $-61/1000$: for $m=7$ its two bounds are $128881/2128881$ and $1637595/27081286$, both less than $61/1000$.

For a middle-band direction $y\in S^6$, assign an axis label if $\max_i |y_i|\ge7/10$, choosing a coordinate attaining the maximum and its sign. Otherwise assign the even sign vector that agrees with all signs of $y$ if possible, and that disagrees at a coordinate of smallest absolute value if not. Zeros may be given either sign.

**Cross-band estimate.** If $x$ is in the original normal cell of the label assigned to $y$, then $x\cdot y\ge-1/20$.
For an axis label, rotate signs and coordinates so it is $ae_1$. The axis-cell bound in the proof of [2, Proposition 5.2] gives $x_1\ge(2+(a-2)^2)^{-1/2}>68/100$. Since $y_1\ge7/10$, we get
$$
 x\cdot y\ge x_1y_1-\sqrt{1-x_1^2}\sqrt{1-y_1^2}>
 \frac{68}{100}\frac7{10}-\frac{734}{1000}\frac{715}{1000}>-\frac1{20}.
$$

For a half-cube label, change signs by that even sign vector, so the label is all ones. Write $S_x=\sum_jx_j$. Its cone is described by $x_i+x_j\ge0$ for $i\ne j$ and $a|x_i|\le S_x$, by [2, (5.2)]. In particular $x$ has at most one negative coordinate. In the new coordinates $y$ either has all coordinates nonnegative or has one negative coordinate $y_i=-\delta$, with all others at least $\delta$. All coordinates of $y$ have modulus at most $7/10$.

If both are nonnegative, the dot product is nonnegative. If just $x$ has a negative coordinate $j$, normalize it to $-1$ so all other coordinates are at least one. Then $x\cdot y\ge\sqrt{1-y_j^2}-y_j>0$. If just $y$ has a negative coordinate $i$, the inequality $S_x\ge a x_i$ gives $x\cdot y\ge\delta(S_x-2x_i)\ge0$. If both have their negative coordinate at $i$, every term is nonnegative.

It remains to consider $y_i=-\delta$ and $x_j<0$ with $j\ne i$. Normalize $x_j=-1$, let $b=x_i\ge1$, put $r=y_j$, and write $x_k=1+p_k$ on the five remaining coordinates. Here $p_k\ge0$ and $\sum_k p_k\ge(a-1)(b-\ell)_+$ with $\ell=4/(a-1)<3$, by $ab\le S_x$. The expression $-b+(a-1)(b-\ell)_+$ is at least $-\ell$ because $a-1>1$. Also
$$
 \sum_{k\ne i,j}y_k\ge4\delta+\sqrt{1-r^2-5\delta^2}.
$$
Indeed, the square of $\sum_{k\ne i,j}y_k-4\delta$ is at least $\sum_{k\ne i,j}y_k^2-4\delta^2$, by expanding with $y_k-\delta\ge0$. Therefore
$$
 x\cdot y\ge(4-\ell)\delta+\sqrt{1-r^2-5\delta^2}-r.
$$
This is concave in $\delta$ on $[0,\sqrt{(1-r^2)/6}]$, the range allowed by the six magnitudes other than $r$ being at least $\delta$. At the first endpoint it is $\sqrt{1-r^2}-r>0$. At the second it is $(5-\ell)\sqrt{(1-r^2)/6}-r>2\sqrt{(1-(7/10)^2)/6}-7/10>-3/25$. Now $\|x\|\ge\sqrt7$ under this normalization, giving a dot product greater than $-(3/25)/\sqrt7>-1/20$ after restoring unit length.

**Middle-band estimate.** Two directions assigned the same axis label have dot product at least $2(7/10)^2-1=-1/50$. Two directions with the same half-cube label can have opposite signs in at most two positions, and in each such position one modulus is at most $1/\sqrt7$ (it was a smallest coordinate), and the other is at most $7/10$. Their dot product is at least $-2(7/10)/\sqrt7>-3/5$. Thus every middle-band label has dot products at least $-3/5$.

# Dimension eight: distances in the lens

Each of the 78 pieces consists of the portion of the lower band whose horizontal direction is in the corresponding normal cell and the portion of the middle band assigned the same label. The zero horizontal vector can be assigned any label. For a pair $(\xi u,\alpha),(\zeta v,\beta)$ of points in the same piece, a horizontal inner product bound $u\cdot v\ge-\mu$ gives
$$
 \|x-y\|^2\le\|x\|^2+\|y\|^2-2\alpha\beta+2\mu\xi\zeta.
$$
For lower–lower and lower–middle pairs use $(h,\mu)=(t,61/1000)$ and $(s,1/20)$, respectively, where $h$ bounds both heights. If $\alpha\beta\ge0$ the bound is at most $2R^2(1+\mu)<1$. Otherwise write $0<\alpha\le h$ and $\beta=-b<0$. Put $b_0=(1-2R^2)/(2R)=1/12$. For $b\le b_0$, the first ball bounds the squared distance by
$$
 F(\alpha,b)=2R^2+2\alpha b+2\mu\sqrt{R^2-\alpha^2}\sqrt{R^2-b^2}.
$$
On the rectangle $[0,h]\times[0,b_0]$ there is no interior critical point, since the two critical-point equations would imply $\mu^2=1$. The two axes give bounds at most $2R^2(1+\mu)$. On $b=b_0$ it increases in $\alpha$, and on $\alpha=h$ it increases in $b$: the square roots in the derivative denominators exceed $2/5$, so the respective derivatives are at least $2b_0-5\mu Rh>0$ and $2h-5\mu Rb_0>0$ for both parameter pairs. It suffices to check $F(h,b_0)<1$. At $h=t$, use $\sqrt{R^2-t^2}<526/1000$ and $\sqrt{R^2-b_0^2}<662/1000$ to obtain
$$
 F(t,b_0)<\tfrac89+\tfrac{41}{600}+\tfrac{122}{1000}\tfrac{526}{1000}\tfrac{662}{1000}<1.
$$
At $h=s$, use $\sqrt{R^2-s^2}<1/2$ and $\sqrt{R^2-b_0^2}<2/3$ to obtain $F(s,b_0)<8/9+3/40+1/30<1$.

For $b\ge b_0$ the second ball gives the squared-distance bound
$$
 1-2(R-\alpha)b+2\mu\sqrt{R^2-\alpha^2}\sqrt{1-(R+b)^2}.
$$
It is decreasing in $b$ and agrees with $F(\alpha,b_0)$ at $b=b_0$. This proves a uniform strict bound for both types of pairs involving a lower-band point.

For two middle-band points, both heights are at least $t$, and both horizontal radii are at most $\sqrt{R^2-t^2}$. The middle-band estimate gives squared distance at most
$$
 2R^2-2t^2+\tfrac65(R^2-t^2)=\tfrac{16}{5}(R^2-t^2)<1.
$$
Finally, $L\cap\{x_8\ge s\}$ lies in the ball of radius $\sqrt{R^2-s^2}<1/2$ centered at $se_8$, since $\|x-se_8\|^2\le R^2-s^2$. The upper cap is therefore one more set of diameter less than one. The resulting 79 sets cover the lens. Restricting them to $A$ and removing overlaps yields the partition.

# Dimensions nine through fourteen

**Theorem 2.** The following bounds hold for arbitrary bounded sets of positive diameter:
$$
\begin{array}{c|rrrrrr}
 n&9&10&11&12&13&14\\ \hline
 \text{Tolmachev [2]}&157&289&625&1245&2313&4977\\
 \text{Upper bound here}&145&275&533&1047&2073&4123
\end{array}
$$

Work in the diameter-one Lassak lens from Section 1 in dimension $n$:
$$
 L=B(0,R)\cap B(Re_n,1),\qquad R^2=\frac{n}{2(n+1)},
$$
with closed balls, as in [2, Proposition 3.3]. Put $m=n-1$ and $h=707/1000$. Use the normal cells of the half cube $\{\varepsilon\in\{\pm1\}^m:\prod_i\varepsilon_i=1\}$ together with the $2m$ weighted axes $\pm a e_i$ from [2, Proposition 5.2]. At heights at most zero use these cells as labels for horizontal directions. At heights between zero and $s$ use the same labels, but assign directions with $\max_i|y_i|\ge h$ to a signed axis attaining that maximum. Assign the other directions to a half-cube label by copying signs and, if necessary, changing the sign at a coordinate of smallest modulus. Zero coordinates can take either sign; a zero horizontal vector can be assigned any label. Then the cap at heights at least $s$ costs one extra piece. The total is $2^{m-1}+2m+1$.

The lower, cross-band, and middle angular defects $A,C,M$ are the respective bounds on minus the dot product of two unit directions sharing a label. The values used below are exact decimal rationals:
$$
\begin{array}{c|ccccc}
 n&a&s&A&C&M\\ \hline
 9&2.360&0.448&0.066&0.032&0.099\\
 10&2.335&0.453&0.071&0.028&0.083\\
 11&2.316&0.457&0.071&0.025&0.072\\
 12&2.299&0.460&0.070&0.023&0.063\\
 13&2.285&0.463&0.067&0.021&0.056\\
 14&2.283&0.466&0.064&0.021&0.051
\end{array}
$$

## Middle-band angular estimate

For an axis label, the dot product is at least $2h^2-1$. For a half-cube label, change signs by that label so each vector has at most one negative coordinate, of smallest modulus. All magnitudes are at most $h$. If two negatives coincide, the dot product is nonnegative. If just one vector is negative, with that modulus $e$, the dot product is at least $e(\sqrt{1-h^2}-h)\ge0$: the other signed term costs at most $eh$, and the remaining nonnegative coordinates of the first vector are at least $e$.

Suppose the negative coordinates are distinct, with moduli $e\le f\le1/\sqrt m$. Let $r\le h$ be the coordinate of the first vector at the second vector's negative position. The dot product is at least
$$
 -eh+f\bigl(\sqrt{1-e^2-r^2}-r\bigr).
$$
If the parenthesis is negative, both $r$ and the square root exceed $3/5$ for $m\ge8$ and $h=707/1000$. Rationalizing, and using $2r^2\le1$, bounds that parenthesis below by $-e^2$. Thus the dot product is at least $-e(h+1/m)$, since $fe\le1/m$. A second bound, using the $m-2$ common positive coordinates, is $(m-2)ef-h(e+f)$. For $e\le h/(m-2)$ the first estimate gives $-h(h+1/m)/(m-2)$. For $e\ge h/(m-2)$ the second estimate increases with $f$, so setting $f=e$ and completing the square gives at least $-h^2/(m-2)$. We may therefore take any
$$
 M\ge\max\left(1-2h^2,\frac{h(h+1/m)}{m-2}\right).
$$

## Other angular estimates

Write $\ell=(m-3)/(a-1)$ and $x_0=(2+(a-2)^2)^{-1/2}$. The lower-band cells obey [2, Proposition 5.2], so it suffices to take
$$
 A\ge\max\left(0,\frac{(a-2)^2}{2+(a-2)^2},\frac{2\ell-m+2}{\ell^2+m-1}\right).
$$
For a cross-band axis pair, the lower direction has coordinate at least $x_0$ along the signed axis by the same proposition's proof, and the middle direction has coordinate at least $h$. The defect is thus bounded by $\sqrt{1-x_0^2}\sqrt{1-h^2}-x_0h$.

For a cross-band half-cube pair, change signs by the common label. The lower cone satisfies $x_i+x_j\ge0$ for distinct indices and $\sum x_i\ge a|x_j|$ for each $j$ [2, (5.2)]. The middle vector either has no negative coordinate or has just one, of smallest modulus. As in Section 2, the dot product is nonnegative unless their negatives occur at distinct positions: if just the lower vector has a negative, normalize it to $-1$ and use $\sqrt{1-h^2}\ge h$; if just the middle vector does, use the lower cone's sum inequality; if negatives coincide every term is nonnegative.

For distinct negative positions, normalize the lower vector's negative entry to $-1$, put $b\ge1$ for its value opposite the middle negative entry $-\delta$, and put $r\le h$ for the middle coordinate opposite $-1$. On the remaining $m-2$ coordinates write the lower vector as $1+p_i$. The sum inequality gives $\sum p_i\ge(a-1)(b-\ell)_+$. The sum of the corresponding middle entries is at least
$$
 (m-3)\delta+\sqrt{1-r^2-(m-2)\delta^2}.
$$
To see this, subtract $\delta$ from each of these nonnegative entries and use that the square of the sum of the resulting nonnegative numbers is at least the sum of their squares. The lower bound $-b+(a-1)(b-\ell)_+\ge-\ell$ now gives the unnormalized dot product at least
$$
 (m-3-\ell)\delta+\sqrt{1-r^2-(m-2)\delta^2}-r.
$$
This is concave in $\delta\in[0,\sqrt{(1-r^2)/(m-1)}]$. The first endpoint is nonnegative since $h<1/\sqrt2$. The second equals $(m-2-\ell)\sqrt{(1-r^2)/(m-1)}-r$. We have $m-2-\ell>0$ for the chosen parameters, so take $r=h$ for a lower bound. The lower vector had norm at least $\sqrt m$ after normalization to negative entry $-1$. It follows that $C$ may be any upper bound on the maximum of zero, the axis bound above, and
$$
 \frac{h-(m-2-\ell)\sqrt{(1-h^2)/(m-1)}}{\sqrt m}.
$$

## Distance estimates and exact checks

Write $b_0=(1-2R^2)/(2R)$ and $B=\sqrt{R^2-b_0^2}$. Same-band pairs of points have heights of the same sign, so their squared distances are at most $2R^2(1+A)$ and $2R^2(1+M)$, respectively. If a pair has one point at height $\alpha\in[0,s]$ and one at $-b\le0$, the squared-distance bound for $b\le b_0$ is
$$
 F(\alpha,b)=2R^2+2\alpha b+2C\sqrt{R^2-\alpha^2}\sqrt{R^2-b^2}.
$$
On $[0,s]\times[0,b_0]$, the two partial derivative equations at an interior critical point imply $C^2=1$, which the table excludes. The axes give at most $2R^2(1+C)$. The opposite edges are increasing toward their common corner: their derivatives are bounded below by $2b_0-5CRs$ and $2s-5CRb_0$, because the square-root denominators exceed $2/5$. These lower bounds are positive for every row. At $b\ge b_0$ the second ball gives the bound
$$
 1-2(R-\alpha)b+2C\sqrt{R^2-\alpha^2}\sqrt{1-(R+b)^2},
$$
which decreases with $b$ and agrees with $F(\alpha,b_0)$ at the boundary. All cross-band squared distances are therefore bounded by $\max(2R^2(1+C),F(s,b_0))$. The remaining cap lies in the ball of radius $\sqrt{R^2-s^2}$ centered at $se_n$.

The table makes each angular estimate valid and gives $2R^2(1+A)<1$, $2R^2(1+M)<1$, $2R^2(1+C)<1$, $F(s,b_0)<1$, and $R^2-s^2<1/4$. For reproducibility, all comparisons can be made with rationals: enclose every positive square root between consecutive multiples of $10^{-6}$ by checking their squares. The accompanying [verifier](verify.py) checks these parameter inequalities with exact rational arithmetic; it does not search for a covering. Intersect the pieces with the original set and remove overlaps in any fixed order to obtain the partition.

# Dimension six

**Theorem 3.** $b(6)\le30$, improving 31 in [2, Theorem 2].

Normalize the diameter to one and take the closure. By Jung's theorem and Lassak's standard argument ([2, Proposition 3.3]), after rigid motions it is contained in the compact lens $L=B(0,R)\cap B(Re_6,1)$, $R^2=3/7$. Indeed, a smallest enclosing ball of radius $r\le R$ may be extended internally tangent at one contact point to a ball of radius $R$; the body also lies in the unit ball at that contact. We exhibit a cover of the entire lens, with strict diameter bounds; assigning a point to the first set containing it gives a partition.

Write a lens point as $(\xi y,z)$, $\xi\ge0$, $y\in S^4$. An axial point may use any direction in a prescription (the sole exception is the top pole, which uses the extra top label only). Put
$$
 q=547/500,\quad a=1+q,\quad \ell=2/q,\quad
 t=73/200,\quad T=53/125,\quad U=3/5,\quad
 h=7/10,\quad d=81/250.
$$
Let $H$ be the 16 vectors in $\{\pm1\}^5$ of product $+1$.

## The 26 lower labels and their angular properties

Below height $t$, use the normal regions on $S^4$ of $\{\pm a e_i:1\le i\le5\}\cup H$, one label for each generator. These closed regions cover the sphere by taking any maximizing generator. We claim the same-label inner products are at least $-A$ for $A=897/10000$.

For an axis label, change signs/indices to $+a e_1$. Scale an arbitrary nonzero cone vector so its first coordinate is 1. Its decreasingly rearranged tail magnitudes $b_1\ge\cdots\ge b_4$ obey $b_1\le1$ and $b_1+b_2+b_3-b_4\le q$: choose a sign vector in $H$ agreeing with the coordinates except, when needed, at the smallest tail coordinate. Put $v_i=b_i-b_{i+1}$ with $b_5=0$. Then $v_i\ge0,\ \sum v_i\le1,\ v_1+2v_2+3v_3+2v_4\le q$. The convex quadratic $\sum b_i^2$ attains its maximum at a vertex. Besides the origin, a vertex has one nonzero entry (values of the quadratic $1,q^2/2,q^2/3,q^2$), or two nonzeros and both non-coordinate constraints active. Because $1<q<2$, the latter pairs are $\{1,i\}$, $i=2,3,4$, yielding $1+(q-1)^2$, $1+(q-1)^2/2$, $1+3(q-1)^2$, respectively. All are $\le q^2$. Thus every unit vector in the axis region has signed first coordinate $\ge1/\sqrt{1+q^2}$, and unit-vector Cauchy–Schwarz gives inner product $\ge-(q^2-1)/(q^2+1)>-A$. We also retain the coordinatewise tail bound $|x_i|\le x_1$.

For a halfcube label, multiply coordinates by its signs. Every vector $x$ in its cone satisfies
$$
 x_i+x_j\ge0\ (i\ne j),\qquad a|x_i|\le S_x:=\sum_j x_j.
$$
These follow by comparison with the halfcube vector obtained by flipping the indicated pair and with the signed axes. There is at most one negative coordinate. Only two vectors with negatives in different positions can have negative product: if $x_i=-v$ and $y\ge0$, then $x\cdot y\ge v(S_y-2y_i)\ge0$; the other cases are automatic or symmetric. With two negative positions, scale the respective negatives to $-1$, writing the vectors as $(-1,b,1+p_1,1+p_2,1+p_3)$ and $(c,-1,1+p'_1,1+p'_2,1+p'_3)$, where all increments are nonnegative and $b,c\ge1$. The axis comparison gives $\sum p_i\ge q(b-\ell)_+$ and similarly for $c$. Apply [2, Lemma 3.9] (valid here for $k=3$, $q\ge1$, $1\le\ell<3$); the normalized product is at least $-(2\ell-3)/(\ell^2+4)>-A$. Alternatively truncate $b,c$ at $\ell$, use $x\cdot x'\ge 3-\min(b,\ell)-\min(c,\ell)$, and if negative divide by the lower product of norms; the resulting fraction decreases in each truncated coordinate.

## Reassignment at middle and upper heights

Allow every representation of the signs at a zero coordinate, and take ties in all classifications inclusively. For $t\le z\le T$, use the following directions:
 
- If $r=\max_i|y_i|\ge h$, use the signed axis of any largest-magnitude coordinate.
- If $r\le h$ and the sign word is even, use the matching halfcube label.
- If $r\le h$, the sign word is odd, and $e=\min_i|y_i|\le d$, use the even label formed by flipping a least-magnitude coordinate.
- If $r\le h$, the sign word is odd, and $e\ge d$, use one of four **extra** labels, specified by the signs of coordinates 4 and 5.

For $T\le z\le U$, assign each even sign word to its matching halfcube if $r\le\sum_{i\ne j}|y_i|$, where $j$ is a largest coordinate; otherwise (including equality as a tie) assign it to the signed axis at $j$. For all $z\ge T$, assign odd sign words according to their extra label. Also assign the entire cap $z\ge U$ to one of the four extra labels. These rules cover the axis and every point including the pole; they define compact subsets by using the compact direction sphere and weak inequalities on each individual sign case. An axial point has no horizontal cross term irrespective of representation.

**Directed angular estimate at middle heights.** The product of a middle direction and any lower direction of its assigned original label is $\ge-C$, where $C=77/1000$. In an axis label the bound follows from the unit axial coordinates and is at least $(h-q\sqrt{1-h^2})/\sqrt{1+q^2}$. For an even middle direction in its matching halfcube, the nonnegative coordinates obey that their sum other than any one coordinate is at least that coordinate (because $r\le h<1/\sqrt2$). Consequently the product is nonnegative by the lower cone's pair-positive constraints.

For an odd middle direction assigned to an original halfcube, in that label's signed frame its one negative is $-e$, $0\le e\le d$, at position $i$. A lower cone vector $x$ with no negative has $x\cdot y\ge e(S_x-2x_i)\ge0$; if the only negative is also $i$ the product is nonnegative. Otherwise scale $x_j=-1$ with $j\ne i$, put $b=x_i$, and write its three remaining coordinates as $1+p_k$. Then $b\ge1,\ \sum p_k\ge q(b-\ell)_+$. Write $r_j=y_j\le h$. The sum of the three remaining coordinates of $y$ is at least $2e+\sqrt{1-r_j^2-3e^2}$: for three numbers $\ge e$ of fixed sum of squares this is the minimum, by moving excess above $e$ from a smaller to a larger number until only one exceeds $e$. Hence
$$
 x\cdot y\ge K-e\min(b,\ell),\qquad K=2e+\sqrt{1-r_j^2-3e^2}-r_j .
$$
For $0\le e\le\sqrt{1-r_j^2}/2$ (the feasible interval), $K$ is concave in $e$ and positive or zero at both endpoints: these are $\sqrt{1-r_j^2}-r_j$ and $3\sqrt{1-r_j^2}/2-r_j$, both nonnegative for $r_j\le h$. If the product lower bound is negative, divide by the lower norm $\sqrt{\min(b,\ell)^2+4}$. Since $K\ge0$, the resulting fraction decreases with $\min(b,\ell)$ (its derivative has numerator $-4e-K\min(b,\ell)$). Now $K$ decreases with $r_j$, so use $r_j=h$. Concavity in $e$ of $(2-\ell)e+\sqrt{1-h^2-3e^2}-h$ gives its minimum at $0$ or $d$. The first is positive; the second divided by $\sqrt{\ell^2+4}$ is $>-C$.

**Remaining angular estimates.** An even upper direction in an axis label has nonnegative product with every lower vector of that axis label, by $|x_i|\le x_j$ and axial dominance of the upper direction. An even upper direction in its matching halfcube similarly has nonnegative product with every lower vector there, by the pair-positive constraints and its assignment inequality $r\le\sum_{i\ne j}|y_i|$.

For any two points of the same original label with heights above $t$, angular product is $\ge-2/3$. In an axis label both signed axial coordinates are $\ge h$ (upper dominance implies $\ge1/\sqrt2$), so their product is $\ge2h^2-1$. In a halfcube label two middle directions have at most one negative coordinate each, with magnitude $\le1/\sqrt5$, and all magnitudes $\le h$; product is at least $-2h/\sqrt5>-2/3$. If an upper replaces one of them, it is nonnegative in every coordinate, so product is $\ge-1/\sqrt5$; two upper directions have nonnegative product.

In the same extra label two odd sign words differ in at most two coordinates: the last two signs are fixed, and the first three have fixed parity. For two hard middle directions, each of the at least three matching coordinates has magnitude $\ge d$; Cauchy–Schwarz on mismatched coordinates bounds the angular product below by $-1+6d^2$. For hard middle against odd upper the same argument gives $-\sqrt{1-3d^2}$, since only the middle point has its magnitudes bounded below.

## Strict squared diameters

Put $b_0=(1-2R^2)/(2R)=1/(14R)$, $B=\sqrt{R^2-b_0^2}=\sqrt{5/12}$, and $S(z)=\sqrt{R^2-z^2}$.
If the angular product is $\ge-\mu$ and the heights have the same sign, the squared distance is at most $2R^2(1+\mu)$. If the heights are $\alpha\in[0,V]$ and $-b$, for $0\le b\le b_0$ the bound is
$$
 F(\alpha,b)=2R^2+2\alpha b+2\mu S(\alpha)S(b).
$$
Its maximum on this rectangle is at most $\max(2R^2(1+\mu),F(V,b_0))$ for the two pairs $(V,\mu)=(t,A),(T,C)$. The positive-coordinate stationary conditions imply $\mu^2=1$; zero-coordinate edges obey the first bound, and the derivatives along the other two edges are nonnegative by $b_0>\mu VB/S(V)$ and $V>\mu b_0 S(V)/B$, respectively. For $b\ge b_0$, using the second ball gives the bound
$$
 1-2(R-\alpha)b+2\mu S(\alpha)\sqrt{1-(R+b)^2},
$$
decreasing in $b$ for $\alpha\le V<R$ and equaling $F(\alpha,b_0)$ at the rim. Thus lower/lower and lower/middle squared distances of original labels are $<0.99975$ and $<0.9994$, respectively. For even upper/lower, take $\mu=0,V=U<R$ and the bound $2R^2+2Ub_0<0.99$.

For two positive heights both $\ge t$, angular defect $\mu$ yields squared distance at most $2(1+\mu)(R^2-t^2)$; this is $<0.985$ for two nonlower points of an original label and $<0.81$ for two hard middle points in an extra label. For a hard middle point and a point above $W\in\{T,U\}$, the upper estimate is
$$
 G(W,\nu)=2R^2-2Wt+2\nu S(W)S(t),
$$
since the corresponding expression decreases with both positive heights. For odd upper use $W=T,\ \nu=\sqrt{1-3d^2}$, giving $G<0.997$; for arbitrary top use $W=U,\nu=1$, giving $G<0.705$. Finally all points above $T$ jointly lie in the ball centered at $Te_6$ of radius $S(T)$, so squared distances there are $\le4S(T)^2<0.996$. This includes any overlaps of the odd upper and arbitrary top labels. All seams are accounted for by weak inequalities. With the 26 original and four extra labels every diameter is strictly less than one.


The accompanying [dimension-six verifier](verify-six.py) checks the strict parameter inequalities by rational arithmetic with outward square-root enclosures.


# Acute angular blocks and dimensions fifteen and higher

**Theorem 4.** For every integer $m\ge6$, the unit sphere in $\mathbb R^m$ has a closed cover of $2m+2^{m-1}$ sets in each of which all inner products are nonnegative. In particular,
$$
\begin{array}{c|rrrrrr}
 n&15&16&17&18&19&20\\ \hline
 b(n)\text{ at most}&6085&11233&20737&39457&75077&145769 .
\end{array}
$$
This construction also improves Tolmachev's general bound in every dimension $n\ge20$.

**Proof.** Start with the normal cones of the signed axes $\pm2e_j$ and the even sign words, as in [2, Proposition 5.2]. The cone of an axis $\sigma 2e_j$ is contained in the circular cone
$$
 \sigma x_j\ge\|(x_k)_{k\ne j}\|_2 .
$$
Indeed, the normalized axis coordinate in the proof of that proposition is at least $1/\sqrt{2}$ when $a=2$. This circular cone has nonnegative pairwise dot products by Cauchy–Schwarz.

In the signed frame of a corner, the normal cone obeys $x_i+x_k\ge0$ for $i\ne k$. Thus it has at most one negative coordinate, and all other coordinates are at least the magnitude of that negative coordinate. Set $B=(m-2)/2$. For a negative coordinate at $i$, rescale to $x_i=-1$. Write $b=x_j$ for $j\ne i$ and $P=\sum_{k\ne i,j}(x_k-1)$. If $b-P\ge B$ for some $j$, transfer the direction to the axis $j$, with the sign of that corner at $j$. This transfer stays in the corresponding circular cone: the transferred tail has squared length at most
$$
 (m-1)+2P+P^2\le(B+P)^2\le b^2 .
$$
Here $m-1\le B^2$ for $m\ge7$ and $B\ge1$. Consequently enlarged axis cells still have nonnegative dot products.

Retain the nonnegative directions in each corner and all directions satisfying $b-P\le B$ for every $j$ after the rescaling. If two retained directions have negatives in different coordinates, scale both to negative coordinate $-1$ and denote their opposite positive coordinates by $b,c$. On the other $m-2$ coordinates write the two vectors as $1+p_k,1+p'_k$. Their dot product is bounded below by
$$
 (m-2)-(b-\textstyle\sum_k p_k)-(c-\textstyle\sum_k p'_k)\ge(m-2)-2B=0.
$$
If the negatives have the same location the products are nonnegative coordinate by coordinate. If just one vector, say $x$, has a negative coordinate, the original corner inequality $2\max_j|y_j|\le\sum_j y_j$ for the nonnegative $y$ gives $x\cdot y\ge0$.

For closedness, express each transferred portion by $x_i\le0$ and
$$
 x_j-\sum_{k\ne i,j}x_k\ge [B-(m-2)](-x_i)
$$
inside the original corner. At $x_i=0$ the remaining coordinates are nonnegative and this inequality gives $x_j\ge\sum_{k\ne i,j}x_k$, so the extra seam is in the same circular cone. Retained portions use the reverse weak inequalities for all $j\ne i$, together with the original all-nonnegative portion. There are finitely many closed portions and they cover the sphere. This proves the angular assertion.

**The six-dimensional block.** The same transfer with $B=2$ works in $m=6$, although the circular-cone bound is no longer available for the transferred points. An original axis vector normalized to axial coordinate $1$ has each tail magnitude at most $1$; if its sign word is even its tail sum $W$ is at most $1$, and otherwise $W-2c\le1$, where $c$ is its least tail magnitude. Both follow by comparison with the matching even corner, flipping a smallest tail coordinate if necessary. A transferred vector with an actual negative coordinate has odd sign word, all its tail magnitudes are $1$ plus nonnegative excess of total $P$, and its axis coordinate is $b\ge2+P$. For original even vectors paired with transferred vectors, the adverse dot product on the tail is at most $1+P$. For original odd vectors paired with transferred ones, at least one of the five tail signs agrees (both have the same axial sign and same parity). Thus the adverse tail term is at most $W-2c+P\le1+P$. For two transferred vectors at least one tail sign again agrees, so the adverse term is at most $3+P+P'+PP'\le(2+P)(2+P')$. In each case the axial term covers the adverse tail. A transferred direction on the zero seam has tail sum at most its axis magnitude, and can be paired with any original or transferred vector, whose tail magnitudes are at most its axis magnitude. This proves the claim for $m=6$ as well.

For an angular block of dimension one use the two rays. Products of the acute blocks are acute by adding dot products across orthogonal factors. Tolmachev's reduction [2, Proposition 3.3] now gives one cap in addition to the product count. For $n=15,16,17,18,19,20$, the block dimensions are respectively $7+7$, $7+8$, $8+8$, $8+9$, $9+9$, and $9+10$. Single blocks recover the bounds for dimensions eight through twelve; blocks $6+6$ and $6+7$ give $b(13)\le1937$ and $b(14)\le3433$, respectively, improving Theorem 2.

For every $n\ge20$, compare to any factorization in [2, Theorem 3]. Replace its factors $88$ and $156$ by $78$ and $144$, respectively, using the same dimensions. When neither factor occurs, replace seven of the one-dimensional blocks by one seven-dimensional block; $78<2^7$. Thus the minimum of our product counts is strictly smaller than even the optimized bound in [2, Eq. (1.3)]. The [integer check](verify-acute.py) reproduces the tabulated product counts. The $20$-dimensional bound also improves the explicit Schramm bound quoted in [2, Eq. (1.2)]. The asymptotic comparison here is with Tolmachev's formula, not with Schramm's. $\square$


# Dimension seven: forty-four pieces

**Theorem 5.** \(b(7)\le44\), improving Tolmachev’s bound of 45 [2, Theorem 2].

The proof first modifies the acute six-dimensional angular cover from Theorem 4 to a 43-label cover with inner products at least \(-17/200\) within each label. Those labels and one cap suffice at small circumradius. At larger radii, the actual supporting contacts of a minimum enclosing ball constrain the points that cannot use their original angular label. The proof treats supports of size at most seven, then eight-contact supports with circumradius at least \(0.6576\), then the remaining eight-contact range. In the last range, a thin nearest facet permits projection to seven sites; when all facets are thick, a separate dual-facet estimate puts the remaining points in the existing cap. The cases cover all possible supporting sets and radii.

The [full proof appendix](proof-seven.pdf) gives the precise assignments, inequalities, and a replay of the rational checks. The bound is computer-assisted; 44 is an upper bound, not a claimed exact value.

# AI Usage {-}

OpenSmallProblems is a project in automated mathematical research. OpenAI's Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

# References {-}

1. K. Borsuk, Drei Sätze über die $n$-dimensionale euklidische Sphäre, *Fundamenta Mathematicae* **20** (1933), 177–190. [doi:10.4064/fm-20-1-177-190](https://doi.org/10.4064/fm-20-1-177-190).
2. A. Tolmachev, Novel upper bounds for Borsuk numbers from contact points and spherical partitions, [arXiv:2611.16775v1](https://arxiv.org/abs/2611.16775v1), 2026.

