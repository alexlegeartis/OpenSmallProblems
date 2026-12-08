# Full-dimensional contact polytopes for three-dimensional flatness

Alexey Kravatskiy  
8 December 2026

## Abstract

Averkov, Codenotti, Macchia and Santos reduced the determination of the three-dimensional flatness constant to full-dimensional empty lattice contact polytopes and one planar case, the unimodular square. We show that some flatness maximizer has a full-dimensional empty contact polytope, so the planar case can be removed from the extremal search. A first-order argument identifies a deformation of a square-contact tetrahedron that cannot decrease any directional width and can be continued to a new lattice contact. An exact enumeration then leaves at most 62 candidate contact polytopes up to affine unimodular equivalence, each of volume at most $17/6$.

## Statement

For a convex body $K\subset\mathbb R^3$, set
$$
 w_u(K)=\max_{x\in K}u\cdot x-\min_{x\in K}u\cdot x,\qquad
 w(K)=\min_{0\ne u\in\mathbb Z^3}w_u(K).
$$
A body is *hollow* if its interior is disjoint from $\mathbb Z^3$. The maximum lattice width of a hollow convex body is the flatness constant $\operatorname{Flt}(3)$. A lattice polytope is *empty* if its only lattice points are its vertices. Following [2, §5.3], a lattice polytope $P\subseteq K$ is *inscribed* if it contains a lattice point in the relative interior of every facet of $K$.

**Theorem 1.** There is a hollow convex body $K$ with $w(K)=\operatorname{Flt}(3)$ that has a full-dimensional empty inscribed lattice polytope. Consequently the determination of $\operatorname{Flt}(3)$ can be restricted to the full-dimensional contact polytopes of [2, Theorem 5.4].

The theorem removes the planar case. The finite enumeration below narrows the remaining search to 62 candidate contact shapes. The optimization over these candidates remains open.

## Proof

**Reduction to four contacts.** Attainment of the flatness constant follows from [3, Appendix A]. Enlarge a maximizer to an inclusion-maximal closed hollow convex set. Such an extension exists by the usual chain argument: the closure of a chain union is hollow, since a hypothetical interior lattice point would lie in the interior of a simplex whose finitely many vertices belong to a single member of the chain. By Lovász's theorem [1], an unbounded maximal hollow set is, after a unimodular change of coordinates, a product with a nontrivial linear factor. Its quotient would bound the original width by $\operatorname{Flt}(2)=1+2/\sqrt3$, less than the lower bound $2+\sqrt2$ for $\operatorname{Flt}(3)$ from [4]. The extension is therefore bounded. It realizes $\operatorname{Flt}(3)$ and has a lattice point in the relative interior of each facet.

Select one such point per facet. The convex hull of the selected points is empty: a proper convex combination of points in distinct facet interiors is interior to the body. By [2, Theorem 5.4], this hull is either full-dimensional or an affine unimodular square. In the latter case the body has exactly four facets, so it is a tetrahedron $T$. Put the square $Q$ in the plane $z=0$ in standard unit-square coordinates and label its corners $p_0,p_1,p_2,p_3$ cyclically. Write $F_i$ for the facet containing $p_i$ in its relative interior and $v_i$ for its opposite vertex.

If $T$ contains a lattice point off the square plane, take one, $q$, of least nonzero absolute height. Then $\operatorname{conv}(Q\cup\{q\})$ is the required empty inscribed lattice polytope. Its intermediate height levels have no lattice points, and its two end slices have only their stated vertices.

Suppose instead that $T$ contains no off-plane lattice points. Its only lattice points in the plane are the four blockers. Indeed, an additional point $r$ has the parity of exactly one corner $p_i$. If $r$ does not lie on $F_i$, its midpoint with $p_i$ is an interior lattice point. Otherwise write $r-p_i=2^k a$, where $k\ge1$ and $a$ is nonzero modulo $2\mathbb Z^2$. The point $p_i+a$ lies in the relative interior of $F_i$ and has the parity of a different corner $p_j$; its midpoint with $p_j$ is again interior and integral.

**The contact plane is parallel to two opposite edges.** Let $\lambda_i$ be the affine barycentric coordinates of $T$, and put
$$
 n_i=-\nabla\lambda_i,\qquad \beta_{ij}=\lambda_j(p_i).
$$
The only linear relation among the outward conormals $n_i$, up to scaling, is $\sum_i n_i=0$. Let $U$ be the finite set of lattice directions attaining $w(T)$. For each $u\in U$ choose a maximizing vertex $v_{i(u)}$ and a minimizing vertex $v_{j(u)}$, preferring a pair in one of the groups $\{0,2\}$, $\{1,3\}$ whenever available.

For a vertex displacement $\delta=(\delta_0,\ldots,\delta_3)$, write
$$
 G_u(\delta)=u\cdot(\delta_{i(u)}-\delta_{j(u)}),\qquad
 H_i(\delta)=n_i\cdot\sum_j\beta_{ij}\delta_j.
$$
These are, respectively, the first variation of the selected width segment and the first variation of the perturbed barycentric coordinate $\lambda_i$ at the fixed point $p_i$. The second formula follows by differentiating the barycentric representation of $p_i$. There is no displacement with all $G_u>0$ and all $H_i<0$. A small positive step would otherwise exclude every $p_i$, preserve the exclusion of the other lattice points, and increase the lattice width. For the latter assertion, a common inscribed-ball radius bound near $T$ restricts the relevant directions to a finite set, among which the inactive directions have a strict gap.

Gordan's theorem of the alternative therefore gives nonnegative coefficients $c_u,\mu_i$, not all zero, with $\sum_{u}c_u G_u=\sum_i\mu_iH_i$. If $g_j$ is the coefficient of $\delta_j$ on the left, then
$$
 g_j=\sum_i\mu_i\beta_{ij}n_i,\qquad \sum_j g_j=0.
$$
The second equality and $\sum_j\beta_{ij}=1$ give $\sum_i\mu_i n_i=0$, so all $\mu_i$ equal some $\mu$. In fact $\mu>0$, because a uniform expansion makes every $G_u$ positive and precludes a nonzero nonnegative combination of the $G_u$ equaling zero.

Set $v=v_0+v_2-v_1-v_3$. The relation $p_0+p_2=p_1+p_3$ gives $\beta_{0j}+\beta_{2j}=\beta_{1j}+\beta_{3j}$ for each $j$. Since $n_i\cdot v=-1$ for $i=0,2$ and $+1$ for $i=1,3$, this implies $g_j\cdot v=0$. If a selected pair crosses the two groups with maximum in $\{0,2\}$, then $u\cdot v\ge0$, because the selected max–min difference dominates the difference of the other two scores. Equality would put a maximum and a minimum in each group, contrary to the choice of pair. Thus $u\cdot v>0$ in this orientation, and $u\cdot v<0$ in the reverse orientation. Every cross-group pair therefore contributes $c_u|u\cdot v|$ to $(g_0+g_2)\cdot v=0$, so its coefficient vanishes. A same-group pair contributes zero to $g_0+g_2$. We obtain
$$
 0=g_0+g_2=\mu\sum_i(\beta_{i0}+\beta_{i2})n_i.
$$
The conormal relation now implies that $\beta_{i0}+\beta_{i2}$ is constant in $i$. The square plane is therefore a level set of $\lambda_0+\lambda_2$ and is parallel to the opposite edges $[v_0,v_2]$ and $[v_1,v_3]$.

**Stretching to a new contact.** Let $d$ be the difference of the midpoints of those edges, and let
$$
 L_s(x)=x+(s-1)\frac{z(x)}{z(d)}d,\qquad T_s=L_s(T),\qquad s\ge1 .
$$
The map fixes the square plane pointwise, preserves the two edge vectors, and multiplies their midpoint difference by $s$. If the two projected edge lengths in direction $u$ are $a$ and $b$, then
$$
 w_u(T_s)=\max \{a,b,(a+b)/2+s|u\cdot d|\}.
$$
Hence all directional widths are nondecreasing, while $\operatorname{vol}(T_s)=s\operatorname{vol}(T)$.

For $s>1$ sufficiently close to $1$, no off-plane lattice point has entered $T_s$; its original blockers stay in their facet interiors. Some $T_s$ is nonhollow, since otherwise all would be width maximizers, contrary to the uniform volume bound [2, Theorem 5.2]. Let $s_*$ be the infimum of the nonhollow parameters. The body $T_{s_*}$ is hollow by openness of the interior-contact condition. By approaching $s_*$ from nonhollow parameters and using finiteness of the lattice in the uniformly bounded bodies along this sequence, one obtains an off-plane lattice point of $T_{s_*}$. Its original four blockers remain in place. Adjoining a lattice point of least nonzero absolute height to $Q$, as above, gives a full-dimensional empty inscribed lattice polytope. Since $w(T_{s_*})\ge w(T)$, this proves the theorem. $\square$

## An explicit stock of 62 contact shapes

Every full-dimensional empty lattice polytope inside a flatness maximizer lies in a stock of **62** affine-unimodular classes, each of ordinary volume at most **17/6**. Some classes in the stock may not occur in a maximizer. This strengthens the volume limit on the *inscribed polytope* in [2, Theorem 5.4], not the numerical bound on the flatness constant.

A full-dimensional empty lattice polytope in dimension three has lattice width one, by Howe's theorem as used in [2, Theorem 5.4]. After a unimodular change of coordinates it is the convex hull of two planar lattice polytopes $A$ and $B$ at heights $0$ and $1$. An empty planar lattice polytope is a point, a primitive segment, a unimodular triangle or a unit square up to affine-unimodular equivalence. The parity argument bounds the number of vertices by four, and Pick's theorem gives the triangle case. An empty quadrilateral splits across a primitive diagonal into two unimodular triangles; in coordinates with diagonal endpoints $(0,0),(1,0)$ and other vertices $(0,1),(a,-1)$, convexity forces $a=1$.

For a lattice polytope $P$ inside a width maximizer $K$, [2, equation (24)] gives
$$
\lambda_1(P-P)\ge\lambda_1(K-K)\ge
1-\frac{1+2/\sqrt3}{2+\sqrt2}>\frac{46}{125},
$$
where $\lambda_1$ is the first successive minimum. The strict rational comparison follows from $\sqrt2>707/500$, $\sqrt3>400/231$ and $(632/1000)(3414/1000)>2155/1000$. The central section $D=(P-P)\cap\{z=0\}$ is $\operatorname{conv}(A-A,B-B)$: differences at the same height $t$ give $(1-t)(A-A)+t(B-B)$. Hence $(46/125)D$ contains no nonzero lattice point and Minkowski's theorem gives $\operatorname{area}(D)\le4(125/46)^2<30$.

If one layer has area, put it in standard triangle or square position, choosing a square if both types occur. The central section contains $\pm e_1,\pm e_2$. For each difference $w$ in the other layer, the diamond $\operatorname{conv}(\pm e_i,\pm w)$ has area $2|\det(e_i,w)|$, so the coordinates of $w$ lie in $[-14,14]$. A shear fixes the first layer and puts a vertex of the second at the origin. The other layer is then generated by a primitive vector or a pair of vectors of determinant $\pm1$, as appropriate, in the stated box. If both layers are segments, normalize them to $[0,e_1]$ and $[0,(a,b)]$ with $0\le a<b$ and $\gcd(a,b)=1$. Here the diamond has area $2b$, so $b\le14$. This exhausts the layer possibilities.

The exact checker filters these candidates by the area bound and evaluates all integer points in the bounding box of $(46/125)D$ against its supporting edges. It computes volume by integrating the area of the height-$t$ section:
$$
6\operatorname{vol}(P)=\operatorname{area}(A)+\operatorname{area}(B)+\operatorname{area}(A+B).
$$
The largest normalized volume in the surviving stock is $17$, attained by a candidate with two quadrilateral layers.

To deduplicate, if a candidate has a unimodular simplex among its vertices, take the least sorted vertex list over all affine coordinate changes which send such an ordered simplex to the standard simplex. Equivalent vertex sets have the same lists; the normalization gives 53 classes. The remaining candidates are two-segment tetrahedra of determinant greater than one. Testing the affine map determined by every permutation of the target vertices for integrality and determinant $\pm1$ gives nine further classes.

The [integer checker](check-stock.cjs) prints the surviving counts and maximum per layer type; `--objects` prints all 62 representative vertex sets. A second implementation gives the same counts.

## References

1. G. Averkov. A proof of Lovász's theorem on maximal lattice-free sets. *Beiträge zur Algebra und Geometrie* **54** (2013), 105–109. [arXiv:1110.1014](https://arxiv.org/abs/1110.1014).
2. G. Averkov, G. Codenotti, A. Macchia and F. Santos. A local maximizer for lattice width of 3-dimensional hollow bodies. *Discrete Applied Mathematics* **298** (2021), 129–142. [arXiv:1907.06199](https://arxiv.org/abs/1907.06199).
3. G. Codenotti and A. Freyer. Lattice reduced and complete convex bodies. *Journal of the London Mathematical Society* **110** (2024), e12982. [arXiv:2307.09429](https://arxiv.org/abs/2307.09429).
4. G. Codenotti and F. Santos. Hollow polytopes of large width. *Proceedings of the American Mathematical Society* **148** (2020), 835–850. [arXiv:1812.00916](https://arxiv.org/abs/1812.00916).

## AI Usage

This note is part of OpenSmallProblems. OpenAI’s Dot identified the unresolved square case, developed and checked the argument and enumeration, and drafted the manuscript. Alexey Kravatskiy directs and curates the project.

