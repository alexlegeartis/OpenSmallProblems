# An exact Turán theorem for harmonic distance weights

Alexey Kravatskiy · 8 December 2026

**Question.** An ordered graph on $m\ge2$ vertices has no clique of size $q+1$, where $q\ge1$. How small can the sum of reciprocal index distances over its missing edges be?

**Answer.** The unique minimum is attained by keeping exactly the edges between different residue classes modulo $q$. On a linear order, its value is
$$
\sum_{j=1}^{\lfloor(m-1)/q\rfloor}\frac{m-jq}{jq}.
$$
The same graph is optimal for the cyclic distance when $q$ divides $m$. In that case the minimum is
$$
\frac{m}{q}\sum_{j=1}^{\lfloor(m-1)/(2q)\rfloor}\frac1j
+\mathbf 1_{\{2q\mid m\}}.
$$

## Proof for a linear order

More generally, let $w(1),\ldots,w(m-1)$ be positive, strictly decreasing and strictly convex (positive second differences). Set $F(a,b)=w(b-a)$ for $1\le a<b\le m$, and set $F(0,b)=F(a,m+1)=0$. Give a consecutive interval $[a,b]$ the coefficient
$$
c_{ab}=F(a,b)-F(a-1,b)-F(a,b+1)+F(a-1,b+1).
$$
All these coefficients are positive: they are second differences in the interior, first differences at one boundary, and $w(m-1)$ at both boundaries. Telescoping gives $\sum_{a\le i<j\le b}c_{ab}=w(j-i)$. Thus the total weight of missing edges is the positive weighted sum of missing-edge counts in all consecutive intervals.

Turán's theorem minimizes the missing-edge count in each interval by balancing its $q$ classes. The residue coloring does this simultaneously on every consecutive interval. Equality forces all interval counts to be those of the residue coloring. The presence or absence of edge $ij$ is recovered from the counts of intervals $[i,j]$, $[i+1,j]$, $[i,j-1]$, $[i+1,j-1]$ by inclusion–exclusion (zero for intervals of size at most one). Hence the minimizer is unique. Taking $w(d)=1/d$ and counting the missing edges at distances $jq$ gives the formula.

## Cyclic order

Put $r=\lfloor m/2\rfloor$. For $2\le L\le r$, there are exactly $(L-d)_+$ cyclic intervals of length $L$ containing a pair of cyclic distance $d\le r$: the other direction requires at least $m-d+1>r$ vertices. Express
$$
\frac1d=\frac1r+\sum_{L=2}^r a_L(L-d)_+,\qquad 1\le d\le r,
$$
where $a_L=1/(L-1)-2/L+1/(L+1)$ for $L<r$ and $a_r=1/(r-1)-1/r$ if $r\ge2$ (empty sum for $r=1$). The constant term charges the whole graph. All interval coefficients are positive. If $q\mid m$, every cyclic interval has balanced residue classes, so the same comparison to Turán's theorem proves optimality. Equality determines all missing edges of distance $<r$ by the consecutive-interval count differences. At distance $r$ the residue coloring is missing either all edges or none; the total count fixes which. Thus the optimizer is unique here too. Each eligible distance $jq<m/2$ occurs on $m$ pairs; distance $m/2$ occurs on $m/2$ pairs.

## Consequence for blocking visibility

For points on a strictly convex graph arc, each blocker charges at most one unit of the linear harmonic sum. For vertices of a strictly convex polygon the same fact holds for cyclic distance, by Matoušek's blocker calculation [2, Theorem 3]. If the ambient visible clique number on those vertices is at most $q$, the number of ambient blockers is at least the corresponding minimum above. On the polygon, one may replace $m$ by $q\lfloor m/q\rfloor$: any point dropped from the strictly convex vertex set lies outside the convex hull of the retained vertices and cannot block their chords. The case $q=1$ recovers the classical harmonic bound. These formulas are sharp for the graph optimization; they do not assert that a geometric blocking configuration attains them. The result strengthens the dyadic missing-edge count in the [Green 69 to Big-Line–Big-Clique note](https://opensmallproblems.github.io/notes/green69-implies-big-line-big-clique/) without solving either conjecture.

## References

1. P. Turán, *On an extremal problem in graph theory*, *Mat. Fiz. Lapok* **48** (1941), 436–452. The standard balanced complete multipartite extremal theorem is used.
2. J. Matoušek, [Blocking visibility for points in general position](https://kam.mff.cuni.cz/~matousek/gblock.pdf), *Discrete Comput. Geom.* **42** (2009), 219–223, Theorem 3.

## AI Usage

OpenAI Dot developed the weighted interval argument and drafted the note as part of OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.
