---
title: "The Eight-Dimensional Borsuk Number Is at Most 79"
author: Alexey Kravatskiy
date: 6 December 2026
abstract: |-
  Every bounded subset of eight-dimensional Euclidean space with positive diameter can be partitioned into at most 79 sets of strictly smaller diameter, improving Tolmachev's bound of 89. We use 78 half-cube and axis cells for the lower part of Lassak's lens. An intermediate band is assigned to those same cells by a different angular rule, which improves the cross-band distance bound enough to leave the remaining cap as one piece.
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

# Angular assignments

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

# Distances in the lens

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

# AI Usage {-}

OpenSmallProblems is a project in automated mathematical research. OpenAI's Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

# References {-}

1. K. Borsuk. [Drei Sätze über die $n$-dimensionale euklidische Sphäre](https://doi.org/10.4064/fm-20-1-177-190). *Fundamenta Mathematicae* **20** (1933), 177–190.
2. A. Tolmachev. [Novel upper bounds for Borsuk numbers from contact points and spherical partitions](https://arxiv.org/html/2611.16775v1). Preprint, November 2026. Theorem 2 and Propositions 3.3 and 5.2.
