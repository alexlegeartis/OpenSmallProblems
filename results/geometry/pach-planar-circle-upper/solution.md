# A Circle Upper Bound for Pach’s Planar Selection Constant

Alexey Kravatskiy  
8 December 2026

## Abstract
For three finite planar color classes of equal cardinality, call a choice of three subsets homogeneous if all triangles obtained by taking one point from each subset have a common point. We show that three almost uniformly spaced color classes on a circle admit no homogeneous choice with more than one sixth of every class, up to an additive constant. The constant is sharp for the uniform circle model. Combined with the planar lower bound of Bárány, Füredi, and Lovász, this gives the interval [1/12,1/6] for the closed planar selection constant. The unrestricted value remains open.

## Statement
For each n and each triple of labelled n-point sets $X_1,X_2,X_3\subset\mathbb R^2$, let m(X_1,X_2,X_3) be the largest integer m such that some m-element subsets $Y_i\subseteq X_i$ have a common point in all their closed rainbow triangles. Set $c_2^{\sup}=\inf m(X_1,X_2,X_3)/n$, taking the infimum over n and all configurations. This is the convention of Karasev, Kynčl, Paták, Patáková, and Tancer [3, Theorem 1 and following definition]. Pach's original all-dimensional theorem [2] assumes that the sites are disjoint and in general position, and uses strict interiors. Our upper example has disjoint sites in general position and excludes closed containment, so it bounds both versions. The classical planar bound c_2^sup≥1/12 is [1, Lemma 10]; perturb-and-limit extends it to arbitrary finite labelled sets for closed containment.

**Theorem.** For every n there are three pairwise disjoint n-point sets on a common circle such that $m(X_1,X_2,X_3)\leq n/6+O(1)$, with an absolute implied constant. Moreover, if all three colors are the uniform arc-length distribution on the unit circle, the largest possible common mass of a homogeneous choice is exactly 1/6. The latter is also the supremum with strict interior containment.

## The strict-pin lemma
Suppose a point p is in the interior of every triangle whose vertices are taken from three nonempty finite subsets Y_i of the unit circle. It is then interior to every triangle with its i-th vertex in conv(Y_i): otherwise there would be a closed half-plane through p containing a point of each convex hull, and hence a point of each Y_i. In particular, p is outside each conv(Y_i). The rays from p meeting each conv(Y_i) form a closed arc in the direction circle, contained in an open semicircle by strict separation of p from the hull. These three direction arcs are pairwise disjoint: two points on the same ray from p, with any third point, lie in a closed half-plane through p.

The map sending a site on the unit circle to its direction from p is a circle homeomorphism, since p is inside the disk and every ray meets the circle uniquely. Pulling back the three arcs gives disjoint physical arcs containing Y_i. Every triangle with one vertex in each of these physical arcs still contains p strictly: on each ray the old hull supplies a point, and scaling each vector from p by a positive factor preserves strict containment.

Claim: at least one of these physical arcs has length at most $L=\pi/3$. If all have greater length, truncate each to length L so the complementary gaps g_1,g_2,g_3 are unequal (slide one shortened arc inside its original arc if needed). Index the shortened arcs cyclically, with a_i their starting points and b_i their ending points, and let g_i be the gap from b_i to a_{i+1}. Thus $\sum_i g_i=\pi$.

Let u_i be the unit direction of the midpoint of the positively oriented arc from a_i to b_{i+1} across g_i. The remaining color lies on the complementary side of the chord a_i b_{i+1}. Hence

$$
u_i\cdot p\leq\cos(L+g_i/2),\qquad i=1,2,3.
$$

Indeed the chord is the intersection of the circle with the line of that scalar product; all points of the complementary arc have at most that scalar product, even if the positively oriented arc spans more than a semicircle. The angular distance from u_i to u_{i+1} is L+(g_i+g_{i+1})/2. So the cyclic determinant identity implies

$$
\sum_i\sin(5\pi/6-g_i/2)u_i=0,
$$

and all three coefficients are positive. Multiplying the half-plane inequalities by these coefficients and adding gives

$$
0\leq\sum_i\sin(5\pi/6-g_i/2)\cos(\pi/3+g_i/2)=\tfrac12\sum_i\cos g_i-\tfrac34.
$$

For g_i≥0 summing to π, the trigonometric identity $\sum_i\cos g_i=1+4\prod_i\sin(g_i/2)$, followed by concavity of log sin (or the boundary case of a zero gap), gives $\sum_i\cos g_i\le 3/2$ with equality only if all g_i equal π/3. This contradicts the chosen unequal gaps and proves the claim.

## Finite examples and circle sharpness
Take a copy of a regular n-gon for each color and perturb each angular coordinate by, say, less than 1/n radians so that all sites are different and no three chord lines concur inside the disk. These genericity conditions are attainable: lines through one shared site cannot concur in the interior, and for each triple of chords with six different endpoints, fixing five leaves at most one forbidden position for the sixth if the other two chords meet inside the disk. The forbidden conditions have empty interior, and their closures inside a neighborhood of distinct endpoints still have empty interior. For any circle arc, the number of sites of each color in it is n times its fractional arc length up to an absolute additive constant, because moving the endpoints of the counting arc by at most 1/n encloses or is enclosed by the unperturbed counting interval.

A common pin on the circle has to be one of the vertices of every triangle, by strict convexity of the disk, so some color class contributes at most one point. For an interior common pin, every non-strict triangle has an edge on one of at most two chord lines through the pin. Delete one selected endpoint from each such chord. The remaining box, if nonempty, has a strict pin and therefore one of its colors lies in an arc of length at most π/3 by the strict-pin lemma. Reinsert at most two deleted sites. This proves the finite estimate.

For uniform circle probability, any three measurable color subsets of mass >1/6 pinned in closed triangles would give a strict finite box with all three angular spans greater than π/3, as follows. Each subset has a finite collection of sites not contained in any circle arc of length at most $\pi/3$. This follows by compactness of the family of such arcs, since the whole subset has measure >1/6. One may first discard the finitely many radial directions successively appearing in the three chosen finite collections: choose the first collection, discard all chosen sites and their antipodes through the pin in the second and third subsets, choose the second, and discard its chosen sites and their antipodes before choosing the third. All deletions have zero arc measure. For an interior pin the resulting rainbow triples have no edge through it and are strict, a contradiction. A boundary pin would force a color to be supported on that point. Conversely, divide the circle into six consecutive equal arcs; select the first, third, and fifth for the three colors. Every chosen triangle contains the center, since its largest angular gap is at most π. Taking open arcs makes containment strict at the same measure. This also gives n/6−O(1) for the finite example.

## Comparison

Bárány, Füredi, and Lovász [1, Lemma 10] guarantee one twelfth of each color. Perturbing a finite configuration and taking a limit gives the same guarantee for arbitrary labelled sets and closed triangles. The general-dimensional argument in [3, §4], taken as stated with its factor of $2^d$, gives $2/3$ when specialized to $d=2$. The circle argument instead combines the constraints from all three colors.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot found the question in the literature, developed and checked the circle argument, and drafted the note. Alexey Kravatskiy directs the project and curates the results.

## References

1. I. Bárány, Z. Füredi, and L. Lovász. [On the number of halving planes](https://www.renyi.hu/~barany/cikkek/39.pdf#page=7). *Combinatorica* **10** (1990), 175–183.
2. J. Pach. [A Tverberg-type result on multicolored simplices](https://doi.org/10.1016/S0925-7721(97)00022-9). *Computational Geometry* **10** (1998), 71–76.
3. R. Karasev, J. Kynčl, P. Paták, Z. Patáková, and M. Tancer. [Bounds for Pach’s selection theorem and for the minimum solid angle in a simplex](https://arxiv.org/abs/1403.8147v4). *Discrete & Computational Geometry* **54** (2015), 610–636.
