# Common-neighbor counts in projective norm graphs

**Alexey Kravatskiy**  
7 December 2026

## Statement and primary sources

For fixed $t\ge4$, put $r=t-1$ and $d=r!$. For every fixed $1\le s\le d$, as $q$ tends to infinity through all prime powers, the number of injective labelled embeddings of $K_{t,s}$ into the projective norm graph $\mathrm{NG}(q,t)$ is

$$q^{t^2}+O_t(q^{t^2-1/2}).$$

In particular the number of unlabelled $K_{4,6}$ copies is $q^{16}/(4!6!)+O(q^{31/2})$, and $s(t)=d$ (maximum $s$ for which all sufficiently large $q$ contain $K_{t,s}$). This answers Conjecture 3 and Conjecture 4(i) of Bayer, Mészáros, Rónyai and Szabó [1, Section 4]. Their companion paper [2] proves existence of a copy of $K_{4,6}$ for all $q\geq5$; the result here is an asymptotic count. We use the bound of Alon, Rónyai and Szabó [3] that $t$ distinct vertices have at most $d$ common neighbors. Section 7 proves the independent common-neighborhood Conjecture 2 of [1]. The clique and extremal-number questions in [1] are separate.

## 1. Split common-neighbor family, every characteristic

Work over an arbitrary algebraically closed field $k$. Let the parameters in $B=\mathbb A^{r^2}\times(\mathbb G_m)^r$ be $a_{ij}$ ($i,j=1,\ldots,r$) and $\lambda_i$. Seek

$$F_i(x)=\prod_{j=1}^r(1+a_{ij}x_j)=\lambda_i,\qquad i=1,\ldots,r .$$

Let $I$ be one-solution incidence. Since the $\lambda_i$ are determined by $x,a$, $I$ is an open subset of $\mathbb A^{r+r^2}$, smooth and integral. At any solution, define $M_{ij}=a_{ij}/(1+a_{ij}x_j)$; for fixed $x$ these are independent birational coordinate changes with inverse $a_{ij}=M_{ij}/(1-M_{ij}x_j)$. The Jacobian rows in $x$, divided by their nonzero $\lambda_i$, are the rows of $M$. Hence the generic point is étale over $B$; the base map is dominant and generically finite, separable.

There are generically $d=r!$ solutions. Homogenize in $(\mathbb P^1)^r$ as $\prod_j(H_j+a_{ij}X_j)=\lambda_i\prod_j H_j$. Require every $a_{ij}\ne0$ and entries in each column pairwise distinct. At any alleged solution with some $H_j=0$, that factor is nonzero in every row; finite coordinates can kill at most one row each, and there are fewer than $r$ of them. This excludes all points at infinity. The locus of affine points with a zero coordinate lies in a dimension-one-smaller subvariety of $I$ and does not dominate $B$. Likewise all generic solutions are nonsingular: the determinant vanishes on a proper subvariety of $I$, of dimension one smaller than $B$. Thus $r$ hypersurfaces of multidegree $(1,\ldots,1)$ meet in a zero-dimensional reduced generic fiber. The product of their classes $(H_1+\cdots+H_r)^r=r!H_1\cdots H_r$ gives the count, by multihomogeneous Bézout. This works in characteristic 2 and all others.

## 2. Two-point incidence gives double transitivity

Let $P\ne Q$ be two solutions. For each row set $u_j=a_j(Q_j-P_j)/(1+a_jP_j)$. If $P_j\ne Q_j$, the row coordinate undergoes a Möbius change of variable $a_j\leftrightarrow u_j$. Row equality is $\prod (1+u_j)=1$. If all coordinates differ, the parameter space per row is an open subset of

$$S=\{(u_1,\ldots,u_r):\prod_j(1+u_j)=1\}\cong(\mathbb G_m)^{r-1}.$$

Thus over this open set of pairs, two-point incidence is geometrically irreducible, of dimension $2r+r(r-1)=\dim B$. If exactly $b<r$ coordinates differ, the other $r-b$ row coordinates are free; the product condition on the $b$ varying ratios is a torus of dimension $b-1$, total row dimension at most $r-1$. The base of these pairs has dimension $r+b<2r$, so no such stratum dominates $B$. Since $d\ge2$ and the generic cover is étale, the all-distinct-coordinate stratum is nonempty and the unique dominant generic off-diagonal two-solution incidence component. Its irreducibility means that geometric monodromy is 2-transitive on the $d$ solutions.

## 3. A generically simple branch, including characteristic 2

The ramification locus $R$ in $I$ is $\det M=0$, an irreducible divisor since in coordinates $(x,M)$ it is the open restriction of the generic determinant variety. The generic point has rank $r-1$. It remains true after requiring nonzero coefficients and pairwise distinct entries per column: for fixed x these restrictions delete proper closed sets of the rank-$(r-1)$ determinantal locus (choose a generic rank-$(r-1)$ matrix over the infinite algebraically closed field; its last column may be a general linear combination of $r-1$ others). Restricting to all $x_j\ne0$ also loses no generic point.

At a rank-$(r-1)$ point, let $v$ span the right kernel of $M$ and $h$ span the left kernel. The Hasse quadratic in row $i$ after dividing by $\lambda_i$ is

$$Q_i(v)=\sum_{j<k}M_{ij}M_{ik}v_jv_k .$$

After eliminating $r-1$ transverse variables formally by $r-1$ independent equations, the coefficient of the quadratic term in the remaining equation is, up to a nonzero change of scale, $\sum_i h_i Q_i(v)$. Indeed the second-order displacement of the eliminated variables contributes a linear Jacobian term, killed by $h$. This quantity is generically nonzero. Witness: on the first three rows and columns use $(1,-1,0),(0,1,-1),(1,0,-1)$, pad with an identity on the other rows/columns, and use kernel $v=(1,1,1,0,\ldots,0)$ and relation $h=(1,1,-1,0,\ldots,0)$. All three quadratics are $-1$, giving $-1$ after applying $h$, also nonzero in characteristic 2. Choose $x=0$ initially in the incidence, then use nonvanishing on the irreducible open; the witness itself need not satisfy the eventual generic-coefficient restrictions. Thus a general point of $R$ is isolated of length two in its fiber. The closure $D$ of the image of $R$ is a divisor: the map $R\to B$ has generic fiber dimension zero, because at the generic point of $R$ this point of the fiber is isolated. To identify the inertia action we still need to exclude a second ramified point over the general point of $D$.

## 4. At most one ramified point over the general branch point

For a pair $P,Q$ with all coordinates different, the two determinant conditions in the $S^r$ row variables are

$$D_P=\det(u_{ij})=0,\qquad
D_Q=\det\!\left(\frac{u_{ij}}{1+u_{ij}}\right)=0 .$$

This follows by multiplying each logarithmic derivative column by $Q_j-P_j$. We show $D_P$ irreducible as a divisor of $S^r$ and that $D_Q$ does not vanish on it.

First, for a general linear hyperplane $L$ through zero in $k^r$, $L\cap S$ is irreducible. Indeed put $X_j=1+u_j$, eliminating $X_r=(X_1\cdots X_{r-1})^{-1}$. The section has Laurent polynomial

$$f_l=\sum_{j=1}^{r-1} l_j X_j+l_r(X_1\cdots X_{r-1})^{-1}-\sum_{j=1}^r l_j$$

with Newton polytope the simplex $P_0=\operatorname{conv}\{e_1,\ldots,e_{r-1},(-1,\ldots,-1)\}$, for all $l_j\ne0$. This simplex is integrally Minkowski-indecomposable. Here is a proof: if $P_0=A+B$ are lattice polytopes, each vertex decomposes uniquely into two summand vertices (expose it by a linear functional, and both exposed faces must be points). Along every edge, both summand differences are nonnegative parallel pieces of that edge, by exposing the edge first and then its endpoints. The edge direction is primitive, so exactly one summand carries the whole increment. In any oriented triangular face the three increments sum to zero; no proper nonempty subset can sum to zero, so all three edges belong to the same summand. Every triple of simplex vertices forms a triangular face (including the whole simplex if its dimension is two); thus all edges belong to one summand. Every vertex of either summand occurs in a vertex decomposition, by choosing a generic supporting linear functional, so the other summand is a point. Since multiplication adds Newton polytopes, $f_l$ is irreducible in the Laurent polynomial ring in every characteristic.

Now incidence of a hyperplane $L$ with $r$ points in $S\cap L$ has a single component of maximal dimension $(r-1)+r(r-2)$: the generic fiber over the $(r-1)$-dimensional hyperplane space is a product of irreducible sections, and every exceptional fiber has dimension at most $r(r-2)$, because $S$ is not contained in any linear hyperplane through zero. The latter follows directly from the distinct Laurent monomials in the above formula for nonzero $l$. The rank-$(r-1)$ locus $D_P=0$ is the image with unique hyperplane. The rank-$\le r-2$ tuples have dimension at most $2(r-2)+r(r-3)$: choose an $(r-2)$-dimensional subspace via its Grassmannian, then its intersection with $S$ has dimension at most $r-3$. Indeed $S$ contains no line through zero, since for any nonzero $u_j$, evaluating $\prod_j(1+\alpha u_j)$ at $\alpha=-1/u_j$ gives zero, not one. The small-rank dimension bound is strictly below $\dim(S^r)-1$. Since $\det(u_{ij})$ is a nonzero polynomial (the points of $S$ span $k^r$), its zero set is pure codimension one in $S^r$. These facts prove its irreducibility.

Finally the image of $S\cap L$ under componentwise $u_j\mapsto u_j/(1+u_j)$ is not contained in any hyperplane through zero. This transformation in the Laurent $X$-variables is coordinate inversion followed by $u\mapsto -u$ on the $u$-model. A vanishing linear relation on its image would say that the nonzero Laurent polynomial $f_m(X^{-1})$ vanishes on $f_l=0$, so that $f_l$ divides $f_m(X^{-1})$. The latter's Newton polytope is a subset of $-P_0$. If some $m_j=0$, it misses a vertex and has strictly smaller volume than $P_0$ (the constant monomial is interior to $P_0$ or to $-P_0$); if all $m_j\ne0$ it equals $-P_0$. Adding a nonpoint Minkowski summand to a full-dimensional polytope increases volume strictly (already enough to add a segment of positive length). Thus divisibility would force $-P_0$ to be a translate of $P_0$, impossible for a simplex of dimension at least two. In particular $r$ points of $S\cap L$ can have independent images, and $D_Q$ does not vanish identically on $D_P$.

For all-distinct-coordinate pairs the simultaneous ramification locus therefore has total dimension at most $2r+r(r-1)-2=\dim B-2$. If exactly one coordinate is equal, the unrestricted row coordinate together with the relation on the other $r-1\ge2$ coordinates gives an irreducible row space of dimension $r-1$, spanning the whole ambient $k^r$. The spanning assertion follows from the Laurent monomials for the norm-one equation in the varying coordinates, which are distinct when there are at least two, and the remaining free coordinate. Thus the first determinant at least is a nonzero equation on these rows; together with the lost dimension of the pair coordinate this gives dimension at most $\dim B-2$. If two or more coordinates are equal (but $P\ne Q$), already the pair dimension loss is at least two, each row still having dimension at most $r-1$. This proves the same bound in all strata.

Consequently a geometric general point of $D$ has only one ramified point, of length two, and all its other points are simple. There are no points at infinity by the earlier open coefficient restrictions. It also cannot have a positive dimensional fiber component, since a nonsingular Jacobian gives isolated points and such a component would provide many distinct ramified points. The projective incidence is therefore finite after shrinking to a neighborhood of the generic point of $D$ (proper quasi-finite is finite). Its affine total incidence there is normal.

## 5. Transposition and full monodromy in every characteristic

Pass to the strict henselization of the DVR of $B$ at the generic point of $D$. The incidence algebra there is finite, torsion-free, and normal (normality survives localization and strict hensel base change). It is a product of local normal domains by henselianity; its ranks over the DVR equal the lengths of the respective geometric special fiber components by flatness. Hence one local factor has rank two and the other factors rank one. The rank-two factor is a domain, and its generic extension has degree two and is separable, because the global generic cover is étale. Thus the absolute Galois group of the strict henselized fraction field acts by a transposition on the full generic fiber, fixing all rank-one factors. This argument also covers characteristic 2 and a possible inseparable residual extension at the degree-two factor; it uses neither tame ramification nor discriminants. Together with 2-transitivity this proves geometric monodromy $S_d$: conjugate the transposition by an element taking its ordered pair to any specified ordered pair.

## 6. Finite-field graph count and descent

Vertices are $(A,a)\in\mathbb F_{q^r}\times\mathbb F_q^\times$, with distinct $(A,a),(B,b)$ adjacent when $\mathrm{Norm}(A+B)=ab$. For an ordered list of $t=r+1$ left vertices $(A_i,a_i)$, $i=0,\ldots,r$, translate $Y=B+A_0$, take $U_i=A_i-A_0$, and divide by the equation for left vertex 0. Over an algebraic closure the degree-$r$ etale field algebra splits into $r$ coordinates, and one can set $x_j=Y_j^{-1}$, $a_{ij}=(U_i)_j$, $\lambda_i=a_i/a_0$. The equation for vertex 0 recovers $b=\mathrm{Norm}(Y)/a_0$. Thus this is precisely the above family with $r+1=t$ extra freely varying parameters $(A_0,a_0)$. The left base has dimension $r(r+1)+(r+1)=t^2$. All $x_j$ are nonzero for valid solutions, and none vanish generically by §1. Distinct left vertices and exclusion of coincidences with right vertices remove only proper closed subsets of the dominating component. For the latter it suffices to restrict left parameters further so that $\mathrm{Norm}(2A_i)\ne a_i^2$ for every i, a nonempty open (automatic in characteristic 2).

For $s\le d$, the variety of ordered $s$ distinct geometric solutions over generic left parameters is geometrically connected because $S_d$ acts transitively on ordered $s$-tuples. Therefore the scheme of injective norm-graph configurations has a unique geometrically irreducible component dominating the left base, of dimension $t^2$. It descends to $\mathbb F_q$ by uniqueness. This reasoning avoids any assumption that split coordinates themselves are defined over $\mathbb F_q$; geometric monodromy is computed after splitting, and descent is by uniqueness on the original norm equations. Those equations have bounded degree in the fixed $t(t+s)$ affine coordinates, after choosing any $\mathbb F_q$ basis of the extension. Thus the dominating component has uniformly bounded degree (affine Bézout). Its open part cut out by nonzero scalars and distinctness has the same point count up to $O_t(q^{t^2-1})$. The Lang–Weil estimate [4] gives $q^{t^2}+O_t(q^{t^2-1/2})$ points on this component.

For completeness, the remaining geometric irreducible components of the affine norm incidence that meet the requisite open distinctness and nonzero conditions cannot dominate the left base, by generic uniqueness. Their projection closures have dimension at most $t^2-1$, uniformly bounded degree (linear projection cannot increase degree), so their union has $O_t(q^{t^2-1})$ rational left tuples. For each such valid tuple, at most $d$ possible right vertices by the 1999 ARS theorem, so $O_t(1)$ ordered choices. Components on excluded diagonals need not be considered. This handles possible positive-dimensional vertical geometric fibers without using an unwarranted geometric bound on them; ARS is used only for finite-field valid vertices. The two estimates give the claimed count. In Conjecture 3 the two parts have distinct sizes 4 and 6, so each ordinary subgraph copy has $4!6!$ embeddings. More generally the labelled normalization is the journal's $H$-quasirandom normalization $q^{t|V(H)|-|E(H)|}=q^{t^2}$. As a corollary, for a uniform ordered tuple of $t$ distinct vertices the limiting common-neighbor-count distribution is the fixed-point distribution of a uniform permutation of $d$ objects: for every $0\le s\le d$ the above supplies its $s$-th factorial moment $1+O_t(q^{-1/2})$, and bounded support makes these moments determine the law.

## 7. Conjecture 2, elementary companion

Let $n=q^{t-1}(q-1)$, $4\le \ell<t$, $U$ an independent uniform ordered tuple of $\ell$ vertices (temporarily allow repetition), and $C(U)$ its number of common neighbors. Degrees are $q^{t-1}+O(1)$. For distinct vertices $v=(A,a),w=(B,b)$ with $A\ne B$, $X\mapsto(X+A)/(X+B)$ identifies common-neighbor first coordinates with the norm fiber of $a/b$ in $\mathbb F_{q^{t-1}}^\times$, minus $1$ if applicable and at most two disallowed loops. Thus their codegree is $q^{t-2}(1+O(1/q))$ uniformly. Pairs with $A=B$ but $v\ne w$ have codegree zero, and form $O(q^{-(t-1)})$ of all pairs. Hence

$$\mathbf E C(U)=\sum_v(d(v)/n)^\ell=q^{t-\ell}(1+O_t(1/q)),$$

$$\mathbf E C(U)^2=\sum_{v,w}(\operatorname{codeg}(v,w)/n)^\ell
  =q^{2(t-\ell)}(1+O_t(1/q))+O_t(q^{t-\ell}).$$

The last term consists of diagonal pairs; because $\ell<t$ it is of relative size $O_t(1/q)$. Thus $C(U)/q^{t-\ell}$ has mean $1+O_t(1/q)$ and variance $O_t(1/q)$. By Chebyshev, outside an $O_t(q^{-1/2})$ fraction of tuples, $C(U)=(1+O(q^{-1/4}))q^{t-\ell}$. Repetitions are an $O_t(1/n)$ fraction, and removing them and forgetting order gives the stated $o(n^\ell)$ exceptional-set quantifier. No need to presume independent or generic norm equations for this result.

## AI Usage

OpenAI’s Dot developed the proof, checked the counting and ramification arguments, and drafted the note. Alexey Kravatskiy directs the project and curates the results.

## References

1. T. Bayer, T. Mészáros, L. Rónyai, and T. Szabó, *Subgraphs of the projective norm graph*, Forum of Mathematics, Sigma **14** (2026), e121. [doi:10.1017/fms.2026.10245](https://doi.org/10.1017/fms.2026.10245).
2. T. Bayer, T. Mészáros, L. Rónyai, and T. Szabó, *Singer difference sets and the projective norm graph*, [arXiv:1908.05591](https://arxiv.org/abs/1908.05591), 2019.
3. N. Alon, L. Rónyai, and T. Szabó, *Norm-graphs: variations and applications*, Journal of Combinatorial Theory, Series B **76** (1999), 280–290. [doi:10.1006/jctb.1999.1906](https://doi.org/10.1006/jctb.1999.1906).
4. S. Lang and A. Weil, *Number of points of varieties in finite fields*, American Journal of Mathematics **76** (1954), 819–827. [doi:10.2307/2372655](https://doi.org/10.2307/2372655).

