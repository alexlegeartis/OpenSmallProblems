# The optimal order in Koldobsky's discrete slicing problem

Alexey Kravatskiy · 8 December 2026

## Question

For $n\ge2$, let $d_n$ be the smallest constant such that every origin-symmetric convex body $K\subset\mathbb R^n$ whose integer points span $\mathbb R^n$ has a central hyperplane $H$ with
$
 |K\cap\mathbb Z^n|\le d_n\,\operatorname{vol}_n(K)^{1/n}|K\cap H\cap\mathbb Z^n|.
$
## Answer

$d_n=\Theta(n)$. The upper bound gives a rational central hyperplane and holds for every such $K$ in every dimension. It settles the linear-order question explicitly left open by Regev (2016) and Freyer–Henk (2024), not an assertion of a dimension-independent constant or of an exact leading coefficient.

Freyer–Henk’s all-volume bound is $O(n^3\log^2 n)$ (Corollary 1.2). Koldobsky's lattice slicing question dates to the 2013 AIM workshop *Sections of convex bodies*. The contemporaneous workshop summary used the language of a universal constant for lattice polytopes; the crosspolytope already precludes a dimension-independent one even with symmetry. Alexander–Henk–Zvavitch gave a dimension-dependent bound and the linear lower bound; the later literature asks for the optimal order in the origin-symmetric setting above.

## 1. A shortest width direction controls the parallel central section

For a symmetric body $B$ in the span of a full-rank lattice $\Lambda$, set $w_\Lambda(B)=2\min_{u\in\Lambda^*\setminus\{0\}}h_B(u)$, where $h_B$ denotes the support function and $\Lambda^*$ is the dual lattice in that span. Write $w=w_{\mathbb Z^n}(K)$ and take an integer vector $v\ne0$ attaining it. It is primitive: a nontrivial integer divisor would give smaller width by homogeneity. Put $H=v^\perp$, $\Gamma=\mathbb Z^n\cap H$, and $B=K\cap H$. Then
$
 w_\Gamma(B)\ \ge\ w/2. \tag{1}
$

Indeed, any nonzero $u\in\Gamma^*\subset H$ has an integral lift $u+t_0v\in\mathbb Z^n$. To see this, choose $z\in\mathbb Z^n$ with $v\cdot z=1$ and use the direct sum $\mathbb Z^n=\Gamma\oplus\mathbb Z z$: extend $x\mapsto u\cdot x$ to the lattice by declaring its value on $z$ to be zero. All other real extensions have representatives $u+tv$; they are integral exactly for $t\in t_0+\mathbb Z$. The Hahn–Banach extension theorem applied to the norm with unit ball $K$ gives
$
 h_B(u)=\min_{t\in\mathbb R}h_K(u+tv).
$
Choose an integral-lift parameter within $1/2$ of a minimizer. Subadditivity and $K=-K$ give that lift support at most $h_B(u)+h_K(v)/2$. The lift is nonzero (its projection onto $H$ is $u$), so its support is at least $h_K(v)$. This proves (1). The same direct sum shows $\det\Gamma=\|v\|_2$: the height of $z$ over $H$ is $1/\|v\|_2$, and the ambient lattice determinant is one.

## 2. Three comparisons

First, writing $M=\operatorname{vol}_n(K)^{1/n}$, Minkowski's first theorem for $K^\circ$ and Kuperberg's reverse Blaschke–Santaló inequality give
$
 w=2\lambda_1(K^\circ,\mathbb Z^n)
 \le4|K^\circ|^{-1/n}
 \le \frac4\pi(n!)^{1/n}M\le \frac4\pi nM. \tag{2}
$
Here $|K^\circ|$ denotes $n$-volume, and $K^\circ=\{u:h_K(u)\le1\}$.

Second, in any dimension $m\ge1$, for any symmetric convex body $D$ and a full-rank lattice $L$ in its span, its covering radius $\mu_L(D)=\inf\{s:sD+L=\mathbb R^m\}$ satisfies
$
 \mu_L(D)\,w_L(D)\le m^{3/2}. \tag{3}
$
Both quantities are invariant under applying the same linear isomorphism to the body and lattice. In symmetric John's position one has $B_2^m\subseteq D\subseteq\sqrt m B_2^m$, so the product is at most $2\sqrt m\,\mu_L(B_2^m)\lambda_1(B_2^m,L^*)$. This is at most $m^{3/2}$ by Banaszczyk's Euclidean transference theorem.

Third, if $\mu=\mu_L(D)<1$, comparison of lattice count and volume gives
$
 (1-\mu)^m\operatorname{vol}_m(D)
 \le \det(L)\,|D\cap L|
 \le(1+\mu)^m\operatorname{vol}_m(D). \tag{4}
$
For completeness, take a measurable nearest-lattice-point map in the norm with unit ball $D$, breaking the finite ties by a translation-invariant order on lattice points (e.g. lexicographic order of integer basis coordinates). Its cell $F$ assigned to zero is a measurable fundamental domain contained in $\mu D$. The union of the translates $F+x$ for $x\in D\cap L$ lies in $(1+\mu)D$ and contains $(1-\mu)D$: if $y$ is in the latter and $y\in F+x$, then $x\in (1-\mu)D+\mu D=D$. Each cell has volume $\det L$, giving (4).

## 3. The three regimes

Write $G=|K\cap\mathbb Z^n|$. The span assumption implies $nM\ge2$, since the crosspolytope spanned by $n$ independent integer points and their negatives has volume at least $2^n/n!$.

**Moderate volume.** If $M\le4^n$, Regev's Theorem 3.1 supplies a nonzero integer normal $y$ with
$
 \frac{|K\cap y^\perp\cap\mathbb Z^n|}{G}
 \ge \min\left\{1,\frac{c_R}{n M^{\,n/(n-1)}}\right\},
$
where $c_R>0$ is absolute. As $M^{1/(n-1)}\le16$, the ratio $G/|K\cap y^\perp\cap\mathbb Z^n|$ is at most $\max(1,16nM/c_R)$, hence $O(nM)$.

For the two remaining regimes $M>4^n$; use the fixed shortest-width normal $v$ from Section 1, and put $G_H=|K\cap\Gamma|$.

**Large volume, smaller width.** If $w<8n^{5/2}$, there are at most $w+1$ integer levels of $v\cdot x$ meeting $K$. In each nonempty level the lattice points form a subset of a translate of $\Gamma$. Partition it into the $2^{n-1}$ residue classes modulo $2\Gamma$. With $x_0$ one member of a nonempty class, $x\mapsto(x-x_0)/2$ injects that class into $K\cap\Gamma$ by symmetry and convexity. Consequently
$
 \frac{G}{G_H}\le(1+w)2^{n-1}
 <(1+8n^{5/2})2^{n-1}\le5 n4^n<5nM.
$
We used $n^{3/2}\le2^n$ for $n\ge2$, which follows by induction.

**Large volume, larger width.** If $w\ge8n^{5/2}$, (1) and (3) imply $\mu_{\mathbb Z^n}(K)\le1/(8n)$ and $\mu_\Gamma(B)\le1/(4n)$. Brunn–Minkowski and symmetry give that the central parallel section has the largest $(n-1)$-volume. Integrating the sections along the unit normal $v/\|v\|_2$ therefore gives
$
 \operatorname{vol}_n(K)\le\frac{w}{\|v\|_2}\operatorname{vol}_{n-1}(B).
$
Apply the upper count estimate (4) in dimension $n$ and the lower one in $H$, recalling $\det\Gamma=\|v\|_2$. Then
$
 \frac{G}{G_H}\le
 \frac{(1+1/(8n))^n}{(1-1/(4n))^{n-1}}\,w<2w
 \le \frac8\pi nM.
$
The prefactor is less than $(4/3)e^{1/8}<2$ by Bernoulli's inequality. This proves the indicated uniform upper bound. In particular one may take $d_n\le Cn$ with $C=\max(5,16/c_R)$, and when $M>4^n$ the hyperplane may always be chosen perpendicular to a shortest width direction.

## 4. The matching order from below

For $K=\operatorname{conv}\{\pm e_i:1\le i\le n\}$, there are $2n+1$ lattice points and the largest central hyperplane contains $2n-1$ of them, attained by any coordinate hyperplane. Since $|K|=2^n/n!$, this example gives
$
 d_n\ge\frac{2n+1}{2n-1}\,\frac{(n!)^{1/n}}{2}=\Omega(n).
$
The crosspolytope lower bound is known from Alexander–Henk–Zvavitch. It establishes optimality of the order, not of the upper constant.

## References

1. A. Koldobsky, V. Yaskin and A. Zvavitch, [Sections of convex bodies](https://aimath.org/pastworkshops/sectionsconvexrep.pdf#page=2), AIM workshop summary, August 2013, p. 2.
2. M. Alexander, M. Henk and A. Zvavitch, [A discrete version of Koldobsky's slicing inequality](https://doi.org/10.1007/s11856-017-1589-5), *Israel J. Math.* **222** (2017), 261–278.
3. O. Regev, [A note on Koldobsky's lattice slicing inequality](https://arxiv.org/abs/1608.04945), arXiv:1608.04945 (2016), Introduction and Theorem 3.1.
4. A. Freyer and M. Henk, [Polynomial bounds in Koldobsky's discrete slicing problem](https://doi.org/10.1090/proc/16753), *Proc. Amer. Math. Soc.* **152** (2024), 3063–3074, [arXiv](https://arxiv.org/abs/2303.15976), Corollary 1.2 and Eq. (2.8).
5. W. Banaszczyk, [New bounds in some transference theorems in the geometry of numbers](https://doi.org/10.1007/BF01445125), *Math. Ann.* **296** (1993), 625–635, Theorem 2.2.
6. G. Kuperberg, [From the Mahler conjecture to Gauss linking integrals](https://doi.org/10.1007/s00039-008-0669-4), *Geom. Funct. Anal.* **18** (2008), 870–892, [arXiv](https://arxiv.org/abs/math/0610904), Corollary 1.6.

## AI Usage

This work is part of OpenSmallProblems. OpenAI's Dot identified the linear-order question, developed the shortest-width section argument and the combination of regimes, and drafted the proof. Alexey Kravatskiy directed and curated the research.

