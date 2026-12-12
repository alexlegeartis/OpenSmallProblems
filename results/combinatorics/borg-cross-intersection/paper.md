---
title: "Borg’s cross-intersection conjecture from a correlation inequality"
author: "Alexey Kravatskiy"
date: "12 December 2026"
fontsize: 10pt
geometry: margin=1in
---

**Question.** Let $\mathcal D$ be a hereditary family of subsets of an $n$-element set, with at least one nonempty member. If $\mathcal A_1,\ldots,\mathcal A_k\subseteq\mathcal D$ are pairwise cross-intersecting, is the largest possible product of their sizes attained by taking all $k$ families equal to a largest star? Is the same true of the sum when $k\ge n+1$?

**Answer.** Yes to both. The product bound holds for every $k\ge2$. Both statements in Borg [1] follow from the sharp correlation inequality of Chang, Liu and Liu [2, Theorem 1.2].

## Product

Use uniform measure on the Boolean cube. Let $d$ be the measure of $\mathcal D$, let $s$ be the largest star measure, and put $c=d-2s\ge0$. For two cross-intersecting families $\mathcal A,\mathcal B$, take $g$ to be the indicator of the upward closure of $\mathcal A$. Write $g^*(S)=1-g([n]\setminus S)$. Since $\mathcal A$ and $\mathcal B$ cross-intersect, $\mathcal B\subseteq\{g^*=1\}$. Let $a=\mathbb E g$, $b=1-a$, $x=\mathbb E[\mathbf 1_{\mathcal D}g]$, and $y=\mathbb E[\mathbf 1_{\mathcal D}g^*]$. It is enough to prove $xy\le s^2$. If $ab=0$, one of $x,y$ is zero.

With $f=1-\mathbf 1_{\mathcal D}$, put $u=\operatorname{Cov}(f,g)=da-x$ and $v=\operatorname{Cov}(f,g^*)=db-y$. Both are nonnegative by Harris’s inequality. Pairing cube points differing only at coordinate $i$ gives $\operatorname{Inf}_i(f)=2(d-2s_i)$, where $s_i$ is the measure of the $i$th star. Thus the least influence equals $2c$. Parseval gives $\sum_{T\ne\varnothing}\widehat g(T)^2=ab$. Theorem 1.2 of [2] now gives
$$
uv\ge cab(u+v).
$$
When $c=0$, use $xy\le d^2ab\le d^2/4=s^2$. Otherwise set $h=cab>0$. The left side of the original spectral inequality is positive, so its zero-denominator convention excludes $u+v=0$. The displayed inequality then forces $u,v>0$ and $u,v\ge h$.

Put $\alpha=da-h$ and $\beta=db-h$. We have $(\alpha-x)(\beta-y)=(u-h)(v-h)\ge h^2$, with both factors nonnegative. By Cauchy–Schwarz,
$$
\sqrt{xy}+h\le \sqrt{xy}+\sqrt{(\alpha-x)(\beta-y)}
\le\sqrt{\alpha\beta}\le s+h.
$$
The last inequality follows from $\alpha\beta=h^2+2dsab$ and $(s+h)^2-\alpha\beta=s^2(1-4ab)\ge0$. This proves the two-family product bound. Multiplying it over all unordered pairs proves the assertion for every $k\ge2$.

## Sum

Write $S$ for the largest star size. Let $I$ consist of the sets occurring in at least two of the $k$ families and let $U$ be the union of all $k$ families. Put $X=|I|$ and $Y=|U|$. A member of $I$ can always be taken from a different family than a given member of $U$, so $I$ and $U$ cross-intersect. In particular $X\le S$ and $XY\le S^2$. The sum of the sizes is at most $(k-1)X+Y$.

If $X=0$, use $Y\le|\mathcal D|\le1+nS\le kS$, counting nonempty sets by stars. Otherwise $\varnothing\notin U$ and the same count gives $Y\le nS$. For $X\le S/n$, use $(k-1)X+Y\le(k-1)S/n+nS\le kS$. On $S/n\le X\le S$, the convex function $(k-1)X+S^2/X$ takes its maximum at an endpoint, and both endpoints are at most $kS$. Both bounds are attained by $k$ copies of a largest star.

## References

1. P. Borg, “Cross-intersecting sub-families of hereditary families,” *Journal of Combinatorial Theory, Series A* **119** (2012), 871–881. [DOI](https://doi.org/10.1016/j.jcta.2011.12.002).
2. F. Chang, H. Liu and M. Liu, “A proof of Chvátal’s conjecture via a sharp correlation inequality,” 2026, [arXiv:2609.19123v1](https://arxiv.org/abs/2609.19123v1), Theorem 1.2.

