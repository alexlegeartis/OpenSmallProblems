# The Polynomial Growth of Meyer's Bounded Projection Ratio

**Alexey Kravatskiy · 8 December 2026**

## Question and answer

For a full-dimensional origin-symmetric convex body $K\subset\mathbb R^n$, set
$
 M(K)=\min_{\substack{u,v\in S^{n-1}\\u\cdot v\ne0}}
 \frac{|P_{v,u^\perp}K|_{n-1}}{|K\cap u^\perp|_{n-1}},\qquad M_n=\sup_{K=-K}M(K),
$
where $P_{v,u^\perp}$ is projection along $v$ onto $u^\perp$. Mathieu Meyer asked to “Find an asymptotic bound” in [§2 of the August 2013 AIM proposed-problems list][aim], with the elementary upper bound $2^{n-1}$ and lower bound 1. The source leaves the transversality requirement implicit. This quantity is affine-invariant: after an invertible linear map, both sets are transformed in their common hyperplane by the same linear map and parallel projections commute with affine transport. Sup versus max is immaterial (affine normalization by John's ellipsoid and the Blaschke compactness theorem give attainment; the radial-support representation below gives continuity).

**Theorem.** Absolute $c,C>0$ satisfy
$
 c\sqrt{\frac{n}{\log(n+1)}}\le M_n\le C\sqrt n\qquad(n\ge2).
$
Thus $\log M_n/\log n\to\tfrac12$, and the ratio is not bounded uniformly in dimension. This does not determine the remaining logarithmic factor. For the lower bound we construct a *single* body whose every oblique hyperplane projection is large relative to the corresponding central section.

Ball’s large-shadow theorem [2] compares projection volume to total volume. In this proof, finite symmetry controls all sections of the same body in the coordinates where its projections are large. The problem is distinct from comparing sections of one body with projections of another, as in [3].

## Two preliminary facts

Write $\Pi K$ for the projection body, with support $h_{\Pi K}(v)=|P_{v^\perp}K|_{n-1}$ for unit $v$, extended homogeneously. On $u^\perp$, orthogonal projection to $v^\perp$ has absolute determinant $|u\cdot v|$ (identity on the common $(n-2)$-plane, with singular value $|u\cdot v|$ in the last direction). Its composition with $P_{v,u^\perp}$ is $P_{v^\perp}$. It follows that
$
 \min_{v:u\cdot v\ne0}|P_{v,u^\perp}K|_{n-1}
 =\min_{v:u\cdot v>0}\frac{h_{\Pi K}(v)}{u\cdot v}
 =\rho_{\Pi K}(u).
$
The last equality is the supporting-halfspace description of $tu\in\Pi K$; the optimum is attained since the support is positive on the sphere and the ratio diverges as $u\cdot v\to0$.

If $X$ is uniform in $K$, the density $f_u$ of $X\cdot u$ is symmetric log-concave by Brunn–Minkowski and satisfies $f_u(0)=|K\cap u^\perp|_{n-1}/|K|$. If its standard deviation is $\sigma_u$, then
$
 c_0/\sigma_u\le f_u(0)\le C_0/\sigma_u.
$
For the lower inequality, Chebyshev puts at least $3/4$ mass in $[-2\sigma_u,2\sigma_u]$, whose mass is at most $4\sigma_u f_u(0)$. For the upper, writing $M=f_u(0)$, monotonicity and normalization give $f_u(1/M)\le M/2$, hence $f_u(t)\le M2^{-Mt}$ for $t\ge1/M$ by log-concavity, including the zero-density boundary case. Integrating $2\int_0^\infty t^2 f_u(t)\,dt$ gives $\sigma_u^2\le C_0^2/M^2$.

## Upper bound, elementary

Choose a linear image with covariance $\sigma^2 I$, where $\sigma>0$, using affine invariance. Since $|X\cdot u|\le h_K(u)$, each $h_K(u)\ge\sigma$, so $\sigma B_2^n\subset K$. The divergence theorem, or first Minkowski formula $n|K|=\int h_K\,dS_K$, gives $S(K)\le n|K|/\sigma$. Cauchy's surface-area formula and $\mathbb E |U\cdot v|\le \sqrt{\mathbb E (U\cdot v)^2}=n^{-1/2}$ for uniform spherical $U$ show
$
 \min_u |P_{u^\perp}K|_{n-1}\le \frac{S(K)}{2\sqrt n}\le\frac{\sqrt n\,|K|}{2\sigma}.
$
The same $u$ has central section at least $3|K|/(16\sigma)$; take $v=u$.

## Lower construction with finite symmetry

Let $d\ge2$ be a dimension with a finite $G\le O(d)$ of size polynomial in $d$, such that every invariant real symmetric matrix is a scalar. By Ball [2], Lemma 7, choose $2d$ unit vectors $u_i$ with $\sum_i|\langle x,u_i\rangle|\ge\delta\sqrt d\|x\|_2$ for all $x$, where $\delta>0$ is absolute. Form the indexed multiset $w_j=(g u_i)_{g,i}$, $m=2d|G|$. The same estimate applied to each $g^{-1}x$ gives $m^{-1}\sum_j|\langle x,w_j\rangle|\ge\delta\|x\|_2/(2\sqrt d)$.

Apply Ball [2], Lemma 6, with the equal weights $1/m$. There is a unique maximum-volume body $L$ of the form $\{x:\,|\langle x,w_j\rangle|\le t_j\}$ for positive $t_j$ with mean 1, and
$
 h_{\Pi L}(x)=\frac{d|L|}{2m}\sum_j|\langle x,w_j\rangle|
 \ge (\delta/4)\sqrt d\,|L|\,\|x\|_2 .
$
One can handle coincident normals by merging their positive weights, or equivalently prescribe surface-area measure proportional to $\sum_j(\delta_{w_j}+\delta_{-w_j})$ by the classical Minkowski existence and uniqueness theorem. In the latter setup prescribe scaling by $m^{-1}\sum_j h_L(w_j)=1$; Minkowski's first inequality gives $|L|\ge|L_0|$ since $V_1(L,L_0)=(1/d)\int h_{L_0}\,dS_L\le |L|$, with $L_0$ as below. In either formulation uniqueness (translation fixed by central symmetry) makes $L$ invariant under $G$, so its covariance is $\sigma_L^2 I$.

The all-ones competitor is $L_0=\{x:\ |\langle x,w_j\rangle|\le1\ \forall j\}$. For $a=\sqrt{2\log(4m)}$ and $Z$ standard Gaussian in dimension $d$, the elementary Gaussian tail bound and union bound give $\Pr(Z\in aL_0)\ge1/2$. The Gaussian density is everywhere at most $(2\pi)^{-d/2}$, so $|L|^{1/d}\ge |L_0|^{1/d}\ge (2\pi)^{1/2}2^{-1/d}/a$. Euclidean balls minimize $\int |x|^2 dx$ among equal-volume measurable sets (compare inside and outside the equal-volume ball); therefore
$
 \sigma_L^2=\frac1{d|L|}\int_L |x|^2 dx\ \ge\ \frac1{d+2}\bigl(|L|/\omega_d\bigr)^{2/d}\ \ge\ c_1 |L|^{2/d},
$
where $\omega_d=|B_2^d|$ and the last inequality also follows from $\omega_d\le(2\pi e/d)^{d/2}$ by integrating a Gaussian over $B_2(\sqrt d)$. After rescaling to $K=L/\sigma_L$, $\operatorname{Cov}(K)=I$ and
$
 \frac{h_{\Pi K}(x)}{|K|}=\sigma_L\,\frac{h_{\Pi L}(x)}{|L|}
 \ \ge\ c_2\sqrt{\frac{d}{\log(d+1)}}\,\|x\|_2.
$
This lower support inclusion also bounds the radial function from below: $\Pi K$ contains the corresponding Euclidean ball of radius multiplied by $|K|$. The central sections are all at most $C_0|K|$ by the marginal bound. The preliminary radial formula therefore proves the desired lower estimate in dimension $d$.

## The symmetry groups and all dimensions

* In any even dimension $d=2r$, use $\mathbb C^r$ as a real Euclidean space. The cyclic shifts $S e_j=e_{j+1}$, modulations $T e_j=e^{2\pi i j/r}e_j$, and $J=iI$ generate a finite group of order at most $4r^3$, since $ST$ and $TS$ differ by a scalar phase of order dividing $r$. A real symmetric matrix commuting with $J$ is complex-linear Hermitian; commuting with $T$ makes it diagonal, and commuting with $S$ makes it scalar. The $r=1$ case follows directly from commuting with $J$.
* In dimensions $d=q-1,\ q=2^k\ge4$, use the zero-sum subspace of $\mathbb R^{\mathbb F_q}$ with the affine permutation group $x\mapsto ax+b$ ($a\ne0$). Its order is $q(q-1)$ and it acts doubly transitively. Extend an invariant real symmetric operator by zero on the constant vector; its matrix is constant on the diagonal and on the off-diagonal entries, hence scalar on the zero-sum subspace.
* For all larger odd $n$, choose $q$ the largest power of two at most $(n+1)/2$. Then $d=q-1$ and $e=n-d$ are both positive and comparable to $n$ (take $n\ge7$ and absorb smaller dimensions via the ball). Take the constructed covariance-$I$ bodies $K_d,K_e$ and $K=K_d\times K_e$. Its covariance is $I$. By the splitting of boundary surface measure, Cauchy's formula gives
$
 \frac{h_{\Pi K}(x,y)}{|K|}
 =\frac{h_{\Pi K_d}(x)}{|K_d|}+\frac{h_{\Pi K_e}(y)}{|K_e|}
 \ge c_3\sqrt{\frac{n}{\log(n+1)}}\sqrt{\|x\|_2^2+\|y\|_2^2}.
$
Indeed all faces of positive boundary area are a facet of one factor times the other body; the proof uses polytopes already, otherwise extend by approximation. Marginal upper + radial inclusion again finishes. This does not require monotonicity in dimension of $M_n$.

## References

1. American Institute of Mathematics, [List of Proposed Problems for the August 2013 A.I.M. Meeting on Sections of Convex Bodies, §2][aim], compiled by Patrick Spencer, 2013.
2. Keith Ball, [Shadows of convex bodies](https://doi.org/10.1090/S0002-9947-1991-1035998-3), *Trans. Amer. Math. Soc.* **327** (1991), 891–901. [Open manuscript](https://arxiv.org/pdf/math/9201204).
3. Johannes Hosle, [The isomorphic section-projection problem for convex bodies](https://arxiv.org/abs/2607.10881), arXiv:2607.10881, 2026.

[aim]: https://aimath.org/pastworkshops/sectionsconvexproblems.pdf#page=2

## AI Usage

OpenAI’s Dot identified the question, developed and checked the argument, and drafted this note. Alexey Kravatskiy directed and curated the work.
