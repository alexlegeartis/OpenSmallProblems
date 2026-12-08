# A lower bound for the Euclidean vertex index

Alexey Kravatskiy · 8 December 2026

## Result and scope

Write $B_2^d$ for the Euclidean unit ball. For *any* finite $b_1,\dots,b_m\in\mathbb R^d$ with $B_2^d\subseteq\operatorname{conv}\{b_i\}$, set $S=\sum_i |b_i|$. Then
$$
 S\ge c_*d^{3/2},\qquad
 c_*=\min_{t>1}\frac{\log t}{(1-1/t)^{3/2}}
 =1.95675586925582\ldots.
$$
The unique minimizer $t_*=2.14403284127551\ldots>1$ satisfies $2(t_*-1)=3\log t_*$. Numbers are illustrative; exact minimum is the theorem. The conjectured sharp value $2d^{3/2}$ is attained by the circumscribed cross-polytope, with vertices $\pm\sqrt d\, e_j$, and is still open here. The bound is unrestricted in number, lengths, centering and symmetry of vertices; only the comparison body $B_2^d$ is centered.

* K. Bezdek and A. E. Litvak, “On the vertex index of convex bodies”, Adv. Math. 215 (2007), 626–641, DOI https://doi.org/10.1016/j.aim.2007.04.016, primary https://arxiv.org/pdf/1110.4334 (Conjecture B; Theorem 4.1 proves equality in dimensions two and three). Their general ball lower bound uses coefficient $1/\sqrt{2\pi e}$.
* E. D. Gluskin and A. E. Litvak, “A remark on vertex index of the convex bodies”, GAFA Seminar, LNM 2050 (Springer, 2012), 255–265, https://www.math.ualberta.ca/~alexandr/OrganizedPapers/GLveinnew6.pdf (Eq. (4), §5), improves the unrestricted Euclidean coefficient to $1/\sqrt3$. It uses a one-sided norm inequality followed by a weighted map and an eigenflag of cube sections; the weighted polar map below is the same normalization in dual coordinates, and the new ingredient is exact per-index averaging in powers.
* G. Ivanov, “Zong's problem on $2d$ half-spaces containing the unit ball”, 2026, latest v3 Nov 16, https://arxiv.org/pdf/2609.38394v3. Theorem 1.1 settles the $2d$ equal-length special case by polarity, and Theorem 1.2 gives the Gaussian normal-cone radius estimate for a tangential polytope with $m$ facets. Neither is an unrestricted sum-of-lengths bound. §4.1 lists the full vertex-index problem as Conjecture 4.3, and separately Conjecture 4.1 for *squared* norms of exactly $2d$ arbitrary vertices. Theorem 5.1 and Corollary 5.1 are the precise predecessors of our eigenflag and Cartesian powers; at $m=2d$ they imply $\sum|b_i|^2\ge (2d\log2)^2\approx1.921812\,d^2$ before the equal-length improvement. Our vertex-index theorem by Cauchy–Schwarz gives only $c_*^2d^2/2\approx1.914447d^2$ in that squared-norm problem, so it does not improve their bound on that separate quantity.

## Proof

Delete zero vertices (the origin is already in the interior of the hull because it contains the ball). Set $r_i=|b_i|>0$ and
$$
 A=\sum_i\frac{b_i b_i^{\mathsf T}}{r_i},\qquad Q=A^{-1},\qquad
 C=A^{1/2}(\operatorname{conv}\{b_i\})^\circ.
$$
The $b_i$ span, so $Q$ is positive definite; $\operatorname{tr} Q^{-1}=\sum_i r_i=S$. With $y_i(z)=\langle b_i,A^{-1/2}z\rangle$ we have
$$
 C=\{z:y_i(z)\le1\ \forall i\},\quad
 |z|^2=\sum_i y_i(z)^2/r_i,\quad
 z^{\mathsf T}Qz\le1\quad(z\in C),
$$
the last inequality since the original polar lies in $B_2^d$. Also $m>d$ because the hull is full-dimensional and contains the origin in its interior.

### Balance each normal in Cartesian powers

For integer $N\ge2$ take the convex polytope
$$
 C_N=C^N\cap E_N,\qquad E_N=\{(z_1,\ldots,z_N):\sum_{\nu=1}^N z_\nu=0\}.
$$
It is full-dimensional relative to $E_N$, with the origin in its relative interior. On it all $m$ per-index balances $\sum_{\nu=1}^N y_i(z_\nu)=0$ hold. Its product quadratic form $Q_N=Q\oplus\cdots\oplus Q$ is bounded above by $N$ and has on $E_N$ each eigenvalue of $Q$ repeated *exactly $N-1$ times*, since $E_N=\mathbf1^\perp\otimes\mathbb R^d$.

Take any $k$-dimensional linear subspace $H\subseteq E_N$ and a vertex $Z$ of $C_N\cap H$. At least $k$ of the inequalities $y_i(z_\nu)\le1$ are active there: otherwise a nonzero vector of $H$ preserves all active equalities and both sufficiently small signed moves preserve the rest, contradicting extremality. Choose exactly $k$ active pairs $(i,\nu)$ and set $n_i$ to the number chosen in index $i$. Then $n_i<N$ by the balance, and the remaining entries for index $i$ sum to $-n_i$, even if some unchosen entries equal $1$. Cauchy–Schwarz gives
$$
 |Z|^2=\sum_{i,\nu}\frac{y_i(z_\nu)^2}{r_i}
 \ge\sum_i\frac{n_i+n_i^2/(N-n_i)}{r_i}
 =N\sum_i\frac{n_i/N}{r_i(1-n_i/N)}\ge N F(k/N),
$$
where $F(s)=\min_{\sum x_i=s,\,0\le x_i<1}\sum_i x_i/[r_i(1-x_i)]$, $0\le s<m$. The minimum exists and is unique: the objective is strictly convex and diverges when any single $x_i$ reaches 1; the equal-entry point is feasible. $F(0)=0$, and $F$ is increasing and continuous on $[0,m)$.

### Eigenflag amplification

For clarity this is the full step of Ivanov Thm. 5.1 in the form needed. Suppose a polytope $D$ contains 0 in the interior and all vertices of every $k$-dimensional linear section have squared norm at least $f(k)$. If a positive quadratic form has ordered eigenvalues $\alpha_1\ge\cdots\ge\alpha_D>0$, set $\alpha_{D+1}=0$ and use the first $k$ eigenvectors as $H_k$. Write $q_k(z)=\sum_{\ell\le k}(\alpha_\ell-\alpha_{k+1})z_\ell^2$. Start at $z_0=0$, and let $z_k$ be a vertex of $D\cap H_k$ maximizing the convex function $q_{k-1}$; a maximizing vertex exists. Then
$$
 q_k(z_k)\ge q_{k-1}(z_{k-1})+(\alpha_k-\alpha_{k+1})f(k)
$$
because $z_{k-1}$ is feasible and $q_k=q_{k-1}+(\alpha_k-\alpha_{k+1})|z|^2$ on $H_k$. Sum over $k$.

Apply with $f(k)=N F(k/N)$, $D=C_N$, and $Q_N|E_N$. If $\lambda_1\ge\cdots\ge\lambda_d>0$ are the eigenvalues of $Q$, $\lambda_{d+1}=0$, the spectral differences only occur at indices $k=(N-1)j$. Hence dividing the quadratic bound $N$ by $N$, then letting $N\to\infty$, gives
$$
 1\ge\sum_{j=1}^d(\lambda_j-\lambda_{j+1}) F(j)
  =\sum_{j=1}^d\lambda_j\big(F(j)-F(j-1)\big).
$$
Multiplication by $\sum_j\lambda_j^{-1}=S$ and Cauchy–Schwarz imply the sharper instance-specific inequality
$$
 S\ge\left(\sum_{j=1}^d\sqrt{F(j)-F(j-1)}\right)^2
 \ge\left(\int_0^d\sqrt{F'(s)}\,ds\right)^2.
$$
The second inequality is Cauchy–Schwarz on each unit interval.

### Water filling and the constant

The minimizing coordinates at $0<s<m$ are
$$
 x_i(s)=(1-q(s)/\sqrt{r_i})_+,\qquad
 \sum_i(1-q(s)/\sqrt{r_i})_+=s .
$$
Indeed the coordinate derivative is $1/[r_i(1-x_i)^2]$, which equals $q(s)^{-2}$ on positive coordinates and is at least that at inactive ones. This proves optimality by convexity; differentiating on each of the finitely many intervals between threshold changes proves $F'(s)=q(s)^{-2}$. Continuity at the changes suffices for the integral and $F$ is absolutely continuous on $[0,d]$ as $d<m$.

Put $q=q(d)>0$, and on indices with $\sqrt{r_i}>q$ set $t_i=\sqrt{r_i}/q>1$, $p_i=1-1/t_i$. Then $\sum p_i=d$, and changing variables on the same intervals gives
$$
 I:=\int_0^d\sqrt{F'(s)}\,ds
   =\sum_{\sqrt{r_i}>q}\frac{\log(\sqrt{r_i}/q)}{\sqrt{r_i}}
   =q^{-1}\sum_i\frac{\log t_i}{t_i},\qquad
 S\ge q^2\sum_i t_i^2.
$$
All sums with $t_i,p_i$ are over the positive indices. Since $S\ge I^2$,
$$
 S\ge \sqrt S\, I
   \ge \Big(\sum_i t_i^2\Big)^{1/2}\sum_i\frac{\log t_i}{t_i}.
$$
Hölder in the form $\left(\sum a_i b_i\right)^{3/2}\le(\sum a_i^3)^{1/2}(\sum b_i^{3/2})$, with $a_i=(t_i^2)^{1/3}$ and $b_i=(\log(t_i)/t_i)^{2/3}$, bounds the last expression below by $(\sum_i(\log t_i)^{2/3})^{3/2}$. By definition of $c_*$, $(\log t_i)^{2/3}\ge c_*^{2/3}p_i$; the claim follows.

For the scalar minimum, differentiate $\log t/(1-1/t)^{3/2}$: its derivative has the sign of $2(t-1)-3\log t$. This sign function vanishes at 1, has derivative $2-3/t$, decreases on $(1,3/2)$, then strictly increases without bound. Therefore there is exactly one interior zero and it gives the global minimum. The ratio tends to infinity at both ends (near 1 as $(t-1)^{-1/2}$). No numeric computation is needed for the theorem.

## Exact isotropic case

If $Q$ is scalar, the $j=d$ flag term alone gives the exact conjectural bound: at $s=d$, $F(d)\ge4d^2/S$ by Cauchy–Schwarz on the selected entries and their balancing complements, so $1\ge(d/S) F(d)\ge4d^3/S^2$. There is no argument that a minimizing unrestricted configuration must have $A$ scalar. The global theorem above uses no such assumption and does not close the remaining 2.16% gap. Prior sources concern either the smaller unrestricted Euclidean coefficient or stronger restrictions (equal norms/the squared norm sum), and are credited in their exact scope.

## AI Usage

OpenAI’s Dot developed and checked the argument and drafted the note. Alexey Kravatskiy directs OpenSmallProblems and curates its results.

