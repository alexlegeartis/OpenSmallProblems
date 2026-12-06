---
title: "Borsuk Upper Bounds in Dimensions Nine through Fourteen"
author: Alexey Kravatskiy
date: 6 December 2026
abstract: |-
  We prove upper bounds of 145, 275, 533, 1047, 2073, and 4123 for the Borsuk numbers in dimensions nine through fourteen. The same construction handles all six dimensions. A sharper estimate for pairs of reassigned half-cube directions makes it possible to put the first cut of Lassak's lens at the equator. This lets two bands share the same labels, leaving one additional piece above them.
documentclass: article
fontsize: 11pt
geometry: margin=0.85in
hyperrefoptions: hidelinks
---

# Statement

Let $b(n)$ be the least number of sets of strictly smaller diameter needed to partition any bounded positive-diameter subset of $\mathbb R^n$. The question of whether $b(n)=n+1$ goes back to Borsuk [1]. We improve the bounds in Tolmachev [2, Table 1] in six dimensions.

**Theorem 1.** The following bounds hold for arbitrary bounded sets of positive diameter:
$$
\begin{array}{c|rrrrrr}
 n&9&10&11&12&13&14\\ \hline
 \text{Tolmachev [2]}&157&289&625&1245&2313&4977\\
 \text{Upper bound here}&145&275&533&1047&2073&4123
\end{array}
$$

Normalize the diameter to one and take closure. Jung's theorem and Lassak's lens reduction place the set in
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

# Middle-band angular estimate

For an axis label, the dot product is at least $2h^2-1$. For a half-cube label, change signs by that label so each vector has at most one negative coordinate, of smallest modulus. All magnitudes are at most $h$. If two negatives coincide, the dot product is nonnegative. If just one vector is negative, with that modulus $e$, the dot product is at least $e(\sqrt{1-h^2}-h)\ge0$: the other signed term costs at most $eh$, and the remaining nonnegative coordinates of the first vector are at least $e$.

Suppose the negative coordinates are distinct, with moduli $e\le f\le1/\sqrt m$. Let $r\le h$ be the coordinate of the first vector at the second vector's negative position. The dot product is at least
$$
 -eh+f\bigl(\sqrt{1-e^2-r^2}-r\bigr).
$$
If the parenthesis is negative, both $r$ and the square root exceed $3/5$ for $m\ge8$ and $h=707/1000$. Rationalizing, and using $2r^2\le1$, bounds that parenthesis below by $-e^2$. Thus the dot product is at least $-e(h+1/m)$, since $fe\le1/m$. A second bound, using the $m-2$ common positive coordinates, is $(m-2)ef-h(e+f)$. For $e\le h/(m-2)$ the first estimate gives $-h(h+1/m)/(m-2)$. For $e\ge h/(m-2)$ the second estimate increases with $f$, so setting $f=e$ and completing the square gives at least $-h^2/(m-2)$. We may therefore take any
$$
 M\ge\max\left(1-2h^2,\frac{h(h+1/m)}{m-2}\right).
$$

# Other angular estimates

Write $\ell=(m-3)/(a-1)$ and $x_0=(2+(a-2)^2)^{-1/2}$. The lower-band cells obey [2, Proposition 5.2], so it suffices to take
$$
 A\ge\max\left(0,\frac{(a-2)^2}{2+(a-2)^2},\frac{2\ell-m+2}{\ell^2+m-1}\right).
$$
For a cross-band axis pair, the lower direction has coordinate at least $x_0$ along the signed axis by the same proposition's proof, and the middle direction has coordinate at least $h$. The defect is thus bounded by $\sqrt{1-x_0^2}\sqrt{1-h^2}-x_0h$.

For a cross-band half-cube pair, change signs by the common label. The lower cone satisfies $x_i+x_j\ge0$ for distinct indices and $\sum x_i\ge a|x_j|$ for each $j$ [2, (5.2)]. The middle vector either has no negative coordinate or has just one, of smallest modulus. As in [*The Eight-Dimensional Borsuk Number Is at Most 79*](https://opensmallproblems.github.io/notes/borsuk-eight-upper-79/) [3, Section 2], the dot product is nonnegative unless their negatives occur at distinct positions: if just the lower vector has a negative, normalize it to $-1$ and use $\sqrt{1-h^2}\ge h$; if just the middle vector does, use the lower cone's sum inequality; if negatives coincide every term is nonnegative.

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

# Distance estimates and exact checks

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

# AI Usage {-}

OpenSmallProblems is a project in automated mathematical research. OpenAI's Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

# References {-}

1. K. Borsuk. [Drei Sätze über die $n$-dimensionale euklidische Sphäre](https://doi.org/10.4064/fm-20-1-177-190). *Fundamenta Mathematicae* **20** (1933), 177–190.
2. A. Tolmachev. [Novel upper bounds for Borsuk numbers from contact points and spherical partitions](https://arxiv.org/html/2611.16775v1). Preprint, November 2026. Table 1 and Propositions 3.3 and 5.2.
3. A. Kravatskiy. [*OpenSmallProblems: Automated Mathematical Discovery with OpenAI Dot*](https://opensmallproblems.github.io/overview/). 2026.
