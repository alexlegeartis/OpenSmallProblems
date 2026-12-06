# Near-quadratic lower bounds for the (15,12) and (16,13) problems

Alexey Kravatskiy  
6 December 2026

**Abstract.** For every sufficiently large integer $n$, there is a linear tripartite $3$-uniform hypergraph on $n$ vertices with at least $n^2\exp(-C(\log n)^{2/3})$ edges such that every twelve distinct edges span at least sixteen vertices and every thirteen span at least seventeen. This proves the $e=12$ and $e=13$ lower-bound cases of Erdős–Frankl–Rödl Problem 6.2 (1986). The construction is that of Kong, Shangguan and Wang, using a Behrend set that also avoids nonconstant convex mean relations of total coefficient at most six. Exact finite certificates exclude the remaining twelve- and thirteen-edge configurations.

Write $f_3(n,m+3,m)$ for the maximum number of edges of a $3$-uniform hypergraph on $n$ vertices in which every $m$ distinct edges span more than $m+3$ vertices. [Erdős, Frankl and Rödl, Problem 6.2, p. 120 (1986)](https://www.renyi.hu/~p_erdos/1986-17.pdf#page=8) asked whether the growth is near quadratic for each fixed $m$; [Kong, Shangguan and Wang, Remark 1.2 and Appendix A (2026)](https://arxiv.org/html/2611.05261v2) give such a construction simultaneously through $m=11$.

**Theorem.** There is an absolute constant $C>0$ such that, for every sufficiently large integer $n$, there exists a linear tripartite $3$-uniform hypergraph on $n$ vertices with at least $n^2\exp(-C(\log n)^{2/3})$ edges that is $(m+3,m)$-free simultaneously for $3\le m\le13$. In particular
$
\min\{f_3(n,15,12),f_3(n,16,13)\}\ge n^2\exp(-C(\log n)^{2/3}).
$

The assertion is a lower bound for $m=12,13$, not the Brown–Erdős–Sós upper bound, and does not settle either asymptotic for all fixed $m$.

## 1. The construction and the first varying coordinate

**Lemma.** For each sufficiently large prime $p$, there is $S\subseteq\mathbb F_p$ with $|S|\ge p\exp(-O(\sqrt{\log p}))$ such that, for all $s_0,s_1,\ldots,s_\ell\in S$ and positive integers $a_1,\ldots,a_\ell$ with sum $k\le6$, the equation $k s_0=\sum_i a_i s_i$ implies all $s_i=s_0$.

**Proof.** Use [Behrend's sphere shell](https://doi.org/10.1073/pnas.32.12.331). Put $h=\lfloor\sqrt{\log p}\rfloor$, $q=\lfloor(p/12)^{1/h}/12\rfloor$, and $B=12q$. Among length-$h$ base-$B$ words with digits $0,\ldots,q-1$, keep the largest exact squared norm shell, of size at least $q^h/(1+h(q-1)^2)$. Each value is below $B^h\le p/12$, and the weighted sums in the assertion are below $p$ and carry-free. The equation thus holds for the digit vectors, and strict convexity of squared Euclidean norm gives equality. Since $q\ge(p/12)^{1/h}/24$ for large $p$, the size estimate follows. ◻

Use the construction in [Kong–Shangguan–Wang, §2](https://arxiv.org/html/2611.05261v2#S2) on three disjoint copies of $\mathbb F_p^d$. Include $(X,Y,Z)$ if $Y_j-X_j\in S$ for $j<d$, $Y_d=X_d$, and
$$
Z_1=X_1+Y_1,\qquad
Z_j=X_j+Y_j+X_{j-1}Y_{j-1}^2\quad (2\le j\le d).
$$
It is linear, has $3p^d$ vertices and $p^d|S|^{d-1}$ edges, and is $(m+3,m)$-free for $3\le m\le11$ by Lemma 2.1, §2.2 and Appendix A of that work, since $S$ is three-term progression-free.

We exclude the cases $m=12,13$ in order. At each step assume $(m'+3,m')$-freeness for $3\le m'<m$ and suppose that $m$ distinct edges span at most $m+3$ vertices. Their configuration $F$ has exactly $m+3$ vertices and minimum degree at least two, since otherwise deleting one edge leaves $m-1$ edges on at most $m+2$ vertices. Each proper subset of $j\ge3$ edges spans at least $j+4$ vertices. Its maximum degree is at most four, by their Lemma A.1: a degree-$q_0$ star has $2q_0$ vertices other than its center, each requiring an outside edge, and no outside edge can meet the star twice by linearity and absence of loose triangles. Thus $m-q_0\ge2q_0$. The configuration is connected, since a component has at least three edges by linearity and minimum degree two, and two components would require at least $m+8$ vertices. The sorted part sizes for $m=12$ are $(3,6,6),(4,5,6),(5,5,5)$, and for $m=13$ are $(4,6,6),(5,5,6)$. Indeed each part has degree sum $m$ and degrees between two and four.

Take the first coordinate in which the $X$ or $Y$ labels are nonconstant within their parts of $F$. By [Lemma A.4](https://arxiv.org/html/2611.05261v2), it precedes $d$ and, after subtracting the common contribution of the preceding coordinate from the $Z$ labels, its scalar labels satisfy $z=x+y$ and $s_e=y-x\in S$ for every edge. If $\eta$ is a vertex-balanced edge weighting, meaning $\sum_{e\ni v}\eta_e=0$ at every vertex $v$, the same lemma gives $\sum_e\eta_e s_e^3=0$. Indeed, weighting the next coordinate of the construction by $\eta_e$ cancels the linear terms, leaving $\sum_e\eta_e xy^2=0$; then use $6xy^2=(x+y)^3-(y-x)^3-2x^3$.

Center the labels by subtracting one $x$ and one $y$ label from their parts and their sum from all $z$ labels. If $r_e=y-x$ is the new difference, $s_e=r_e+c_0$ for a common constant. The weighted sums of $1,r_e,r_e^2$ vanish by vertex balance and $r_e^2=2x^2+2y^2-z^2$. Therefore
$$
\sum_e\eta_e r_e^3=0.
$$
Positive mean relations among the $r_e$ hold with the same coefficients among the $s_e$.

## 2. The exact finite exclusion

The enumeration and algebra below are implemented in [verify-12.js](verify-12.js) and [verify-13.js](verify-13.js) using exact integer arithmetic.

**Enumeration.** For part sizes $(a,b,c)$, use an $a\times b$ row-column array. By linearity there is at most one triple per cell. The $c$ third-part labels partition the occupied cells into induced matchings: cells of a common label are in distinct rows and columns, and neither of the opposite corners can be occupied, as that would create a loose triangle. Enumerate decreasing row degree types with entries between two and four and sum $m$, and all row masks of each size, in increasing order for equal-size rows. A column is pruned only if its degree exceeds four or cannot attain two. An optional column permutation, followed by resorting the rows, discards a support if the transformed comma-separated row vector is lexicographically smaller. The least such vector in every orbit therefore survives. For each third-part degree type, partition the cells into induced matchings, choosing the matching of the lowest unused cell first. Discard if some proper subset of three to $m-1$ edges spans at most its number of edges plus three vertices.

**Convex elimination.** For each retained array choose which part represents $z$. One ordering of the other two parts suffices, because interchanging $x,y$ negates differences and the cubic but preserves the tests. In an integer basis of the centered nullspace of $z=x+y$, each $r_e$ is a linear form. If its coefficient vector lies strictly inside a segment, triangle, or tetrahedron of other coefficient vectors, the corresponding rational positive mean holds on the differences. The verifier obtains its coefficients from coordinate differences or signed minors and checks that the primitive positive integers have total at most three for $m=12$ and at most six for $m=13$. The lemma forces those differences to be equal; append the equalities and repeat. Each step drops the nullity. These exact rational calculations transfer to $\mathbb F_p$ for all sufficiently large $p$: only finitely many matrices, nonzero minors and coefficient denominators occur.

**Cubic tests.** A zero-dimensional nullspace contradicts the choice of a first varying coordinate. For $m=12$, each remaining system has nullity two and a one-dimensional space of vertex-balanced weights. In the two basis coordinates $u,v$, the verifier checks that the left side of the cubic identity is a nonzero multiple of either $uv(u-v)$ or $u(u-v)(2u-v)$. On each vanishing line the difference forms have exactly three distinct scalar coefficients of the line parameter, in arithmetic progression. For a nonzero parameter these give a nontrivial progression among the $s_e$; a zero parameter again contradicts the choice of coordinate.

For $m=13$, the remaining systems have nullity three. The verifier chooses a nonzero stress cubic and certifies that it is a scalar multiple of a product of three integer linear forms. It finds the factors by testing primitive integer normals with coordinates between $-3$ and $3$, and checks the product identity on the entire grid $\{0,1,2,3\}^3$. A polynomial of degree at most three in each coordinate is determined by this grid, so this is a formal polynomial identity. One of the three factors must vanish over $\mathbb F_p$. Restrict the nullspace to each such plane and apply the same convex mean elimination; in every case all remaining directions vanish.

| $m$ | Part sizes | Labelled arrays | Role tests | Convex only | Cubics | Branches |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 12 | $(3,6,6)$ | 4 | 12 | 0 | 12 | 36 |
| 12 | $(4,5,6)$ | 45 | 135 | 135 | 0 | 0 |
| 12 | $(5,5,5)$ | 628 | 1884 | 1794 | 90 | 270 |
| 13 | $(4,6,6)$ | 1932 | 5796 | 5796 | 0 | 0 |
| 13 | $(5,5,6)$ | 2519 | 7557 | 7461 | 96 | 288 |

Run `node verify-12.js` and `node verify-13.js` to reproduce the counts and coefficient bounds. The table counts labelled arrays after the proper-subset test, and branches with factor multiplicity. No configuration survives.

## 3. Every sufficiently large order

Given sufficiently large $n$, set $d=\lfloor(\log n)^{1/3}\rfloor$ and $Q=(n/3)^{1/d}$. Bertrand's postulate gives a prime $Q/2<p\le Q$, which tends to infinity past all finite exclusions and satisfies $3p^d\le n$. Hence
$$
p^d|S|^{d-1}\ge\exp\bigl((2d-1)\log p-O(d\sqrt{\log p})\bigr)
\ge n^2\exp(-O((\log n)^{2/3})).
$$
Add isolated vertices to reach exactly $n$.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. P. Erdős, P. Frankl and V. Rödl. The asymptotic number of graphs not containing a fixed subgraph and a problem for hypergraphs having no exponent. *Graphs Combin.* 2 (1986), 113–121. [doi:10.1007/BF01788085](https://doi.org/10.1007/BF01788085).
2. X. Kong, C. Shangguan and X. Wang. A near-quadratic lower bound for the Brown–Erdős–Sós (9,6)-problem. [arXiv:2611.05261v2](https://arxiv.org/abs/2611.05261v2), 8 November 2026.
3. V. T. Sós, P. Erdős and W. G. Brown. On the existence of triangulated spheres in 3-graphs, and related problems. *Period. Math. Hungar.* 3 (1973), 221–228. [doi:10.1007/BF02018585](https://doi.org/10.1007/BF02018585).
4. F. A. Behrend. On sets of integers which contain no three terms in arithmetical progression. *Proc. Natl. Acad. Sci. USA* 32 (1946), 331–332. [doi:10.1073/pnas.32.12.331](https://doi.org/10.1073/pnas.32.12.331).
