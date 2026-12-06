# Explicit Planar Dense Forests from a Fixed Number of Grids

Alexey Kravatskiy · 6 December 2026

## Abstract

For every integer $k\ge2$ we construct $k$ square lattices whose union has visibility $O_k(\epsilon^{-(k+1)/(k-1)})$ under arbitrary independent translations. This gives an explicit version of the exponent in the generic planar estimate for $k$ rotated grids, without an arbitrarily small exponent loss. The proof uses a determinant built from short normals: reduction modulo a prime certifies nonvanishing, while two real embeddings force complementary rank losses.

## Statement

**Theorem.** For every integer $k\ge2$ there is an explicit choice of $k$ planar square lattices whose union, with entirely arbitrary independent translations, has
$$
V(\epsilon)=O_k\!\left(\epsilon^{-(k+1)/(k-1)}\right).
$$
Here $V(\epsilon)$ is the infimum of lengths guaranteeing that every segment comes within $\epsilon$ of the set. In particular four explicit grids suffice for $O(\epsilon^{-5/3})$. The lattices below may be independently dilated by further fixed positive real factors; only the implied constant changes. We do not assert matching lower bounds for this new family.

Choose a prime $p\equiv3\bmod4$ with $p>2k$ (e.g. the least one), set $D=p-1$, and write $S=\sqrt D$ and $\mathbf i=\sqrt{-1}$. The lattices are
$$
\Lambda_j=w_j\mathbb Z[\mathbf i],\qquad
w_j=(j+1)+(1-j)S\mathbf i,\qquad 1\le j\le k.
$$
Such a prime exists: if the list of primes congruent to 3 modulo 4 were finite, $4$ times their product minus $1$ would have a prime divisor of the same residue outside the list. Their angles are distinct modulo 90°: their tangents $S(1-j)/(1+j)$ are strictly decreasing and angles lie in $(-90^\circ,0^\circ]$. The construction is explicit without a search over rotations.

## Short primitive normal to a missed square grid

For a unit square grid, if a segment of length $L\ge6/\epsilon$ misses the closed $\epsilon$-neighbourhood and $0<\epsilon\le1$, there is a nonzero primitive integral vector $u$ of length $<3/\epsilon$ with $|u\cdot e|\le 2/L$, for the segment's unit direction $e$.

To see this translate the grid to the origin and exchange coordinates if needed so $|e_x|\ge1/\sqrt2$. At the $N\ge L/\sqrt2-1\ge L/2$ consecutive integer $x$ slices, the other coordinate has fractional parts $\beta+j\alpha$, with $\alpha=e_y/e_x$, $|\alpha|\le1$. No slice is within $\epsilon$ of an integer. Dirichlet with denominator cap $N$ yields $p'/q$ with $1\le q\le N$ and $|q\alpha-p'|\le1/N$. Divide out the exact gcd of $p',q$; both inequalities persist. The first $q$ points are within $1/N$ of the evenly spaced $q$-point progression for $p'/q$. Thus $\epsilon<1/(2q)+1/N$; since $N\ge2/\epsilon$ this gives $q<1/\epsilon$. Take $u=(-p',q)$, so $\|u\|<3/\epsilon$ and $|u\cdot e|\le1/N\le2/L$. Rotate the coordinate swap back. This is a planar elementary form of the transference used in [1, Proposition 1.4].

Now consider grids $t_j+\Lambda_j$ with arbitrary $t_j$, and put $M=\max_j |w_j|^2$. For $0<\epsilon\le1$ and a jointly missed $L\ge6M/\epsilon$, apply the lemma in the coordinate system of each square whose scale is $|w_j|$; length and radius there are $L/|w_j|$ and $\epsilon/|w_j|$. We obtain Gaussian integers $u_j=m_j+n_j\mathbf i$, each primitive in the sense $\gcd(m_j,n_j)=1$, and set $z_j=w_j u_j$. With the fixed physical $e$ we have
$$
|z_j|\le Q=3M/\epsilon,\qquad |z_j\cdot e|\le E=2M/L.
$$
The extra scale $|w_j|$ in these bounds comes from using $w_j u_j$ instead of a physical dual vector; it keeps coordinates integral in a fixed number field. For independently dilated grids $t_j+\alpha_j w_j\mathbb Z[\mathbf i]$, $\alpha_j>0$, use $0<\epsilon\le\min(1,\min_j\alpha_j|w_j|)$, and $L\ge6\max_j(\alpha_j^2|w_j|^2)/\epsilon$. The same $z_j=w_j u_j$ then obey $Q=3\max_j(\alpha_j|w_j|^2)/\epsilon$, $E=2\max_j(\alpha_j|w_j|^2)/L$, without changing the arithmetic. This proves the claimed dilation extension. In particular any fixed rational basis shape in each prescribed frame can be used as well by restricting to a square subgrid of a suitable scale, because a fixed rational-basis lattice in local coordinates contains an integer multiple of the standard square lattice.

## A determinant whose reduction is always nonsingular

Set $r=\lceil(k-2)/2\rceil$, $s=\lfloor(k-2)/2\rfloor$, so $r+s+2=k$. Over the biquadratic field $\mathbb Q(S,\mathbf i)$ use complex conjugation $\bar{\ }$ and the other conjugation $\sigma(S)=-S,\ \sigma(\mathbf i)=\mathbf i$. The positive nonsquare $D=p-1\equiv2\bmod4$ ensures it has degree four. Put
$$
\tau_j=(w_j/\bar w_j)^2,\quad X_j=z_j,\quad Y_j=\bar z_j.
$$
Let $P$ be the determinant of the $k\times k$ matrix whose row $j$ is
$$
\bar w_j^{\,2r}
\left[X_j\tau_j^0,\ldots,X_j\tau_j^s\ \middle|\ 
Y_j\tau_j^0,\ldots,Y_j\tau_j^r\right].
$$
Every row entry has the integral factor $\bar w_j^{2r}\tau_j^\ell=\bar w_j^{\,2(r-\ell)}w_j^{2\ell}$ with $0\le\ell\le r$. Thus the determinant is calculated entirely in $\mathbb Z[S,\mathbf i]$, with no division during reduction. The row multiplier itself reduces to $2^{2r}\ne0$ modulo $p$; the $\tau_j$ notation is consequently also valid in the reduction.

**Nonvanishing, all primitive rows.** Reduce the coefficient ring modulo $p$, mapping both $S$ and $\mathbf i$ to $I$ with $I^2=-1$ in $\mathbb F_{p^2}$. This is a ring map because $D\equiv-1\bmod p$ and $p\equiv3\bmod4$. Then $w_j$ reduces to $2j$, $\bar w_j$ to $2$, and $\tau_j$ to $j^2$. These $k$ elements of $\mathbb F_p^\times$ are distinct since $k<p/2$. Both $X_j,Y_j$ reduce nonzero: the rational-coordinate primitive pair $(m_j,n_j)$ does not reduce to $(0,0)$, and $I\notin\mathbb F_p$. Also
$$
\operatorname{Nm}_{\mathbb F_{p^2}/\mathbb F_p}(X_j/Y_j)=j^2,
$$
because $X_j/Y_j=j(m_j+In_j)/(m_j-In_j)$ in the residue field and the second factor has norm one.

If the reduced matrix were singular, there would be polynomials $A,B\in\mathbb F_{p^2}[u]$, not both zero, of respective degrees at most $r,s$, such that
$$
A(j^2)=(X_j/Y_j)B(j^2)\quad(1\le j\le k).
$$
This handles denominator zeros too, because the row equation is homogeneous before writing the quotient (and only $Y_j$, known nonzero, is divided out). Denote coefficientwise Frobenius by a tilde. Then
$$
A(u)\widetilde A(u)-u B(u)\widetilde B(u)
$$
vanishes at all $k$ distinct $j^2$ and has degree at most $\max(2r,2s+1)=k-1$. It must vanish identically, impossible: nonzero terms have respectively even and odd degree, and if one vanishes the other must too. Thus $P\ne0$ in characteristic zero for every actual choice of primitive normals.

## Real ranks and the visibility exponent

Take unit $n$ perpendicular to the segment direction $e$, and write $z_j=b_j n+a_j e$ in complex notation, with $a_j,b_j$ real, $|a_j|\le E$, $|b_j|\le Q$. In the physical embedding replace $z_j$ by its baseline $b_j n$. Its $X_j,Y_j$ are then proportional with a common constant, independent of $j$; equivalently the baseline rows are row factors times evaluations of the polynomials of degree at most $r$. Thus the baseline rank is at most $r+1$ and its deficiency is at least $s+1$.

Under $\sigma$, the actual entries satisfy
$$
\sigma(X_j)=(\bar w_j/w_j)X_j,\quad
\sigma(Y_j)=(w_j/\bar w_j)Y_j,\quad
\sigma(\tau_j)=\tau_j^{-1}.
$$
These equalities follow because $u_j,\bar u_j$ have rational real and imaginary coefficients. Consequently the conjugated embedding's baseline (using the same geometric projections $b_j n$) has $X,Y$ proportional with the common factor times $\sigma(\tau_j)$. Its columns therefore have degrees at most $s+1$ and $r$, so its rank is at most $\max(r,s+1)+1$. No application of $\sigma$ to the real numbers $a_j,b_j,n,e$ is involved: the exact formulas on actual entries are followed by analytic linear approximation in each embedding.

If a $k\times k$ base matrix has rank at most $k-d$, expanding its determinant in error rows leaves only terms with at least $d$ such rows. The moduli of $\tau_j,\sigma(\tau_j),\bar w_j/w_j$ are one; row factors in both embeddings have modulus at most $M^r$. Baseline row norm is at most $\sqrt{k}M^r Q$; error row norm is at most $\sqrt{k}M^r E$. Using $E\le Q$ and Hadamard gives $|\det|\le H E^d Q^{k-d}$ with $H=2^k k^{k/2}M^{rk}$. Here the two rank deficiencies add to $k-1$ in either parity:

- $k=2m+2$: $r=s=m$, deficiencies at least $m+1,m$.
- $k=2m+3$: $r=m+1,s=m$, deficiencies at least $m+1,m+1$.

The product $P\bar P\,\sigma(P)\overline{\sigma(P)}$ belongs to $\mathbb Z[S,\mathbf i]$ and is fixed by both sign involutions. In the rational basis $1,S,\mathbf i,S\mathbf i$, that forces its last three coefficients to vanish, so it is a nonzero integer, equal to $|P|^2|\sigma(P)|^2\ge1$. Hence
$$
1\le |P\,\sigma(P)|\le H^2 E^{k-1}Q^{k+1}
= H^2(2M)^{k-1}(3M)^{k+1}L^{-(k-1)}\epsilon^{-(k+1)}.
$$
This proves the assertion, including the ignored short case $L<6M/\epsilon$; for $0<\epsilon\le1$ one may take
$$
C=\max\!\left\{6M,\left[H^2(2M)^{k-1}(3M)^{k+1}\right]^{1/(k-1)}\right\}.
$$
No special translation, probability, or numerical grid is used. It also follows that for each fixed $\eta>0$, some explicit finite union of square grids has visibility $O_\eta(\epsilon^{-(1+\eta)})$, simply by choosing $k$ large enough, without a claim about the limiting exact exponent 1.

## Relation to prior results and scope

Shirandami [1, Theorem 1.1] gives a qualitative criterion for unions of grids, and [1, Theorem 1.2] gives $O_\eta(\epsilon^{-(k+1)/(k-1)-\eta})$ for almost every $k$-tuple of planar rotations. The construction above instead uses a specified finite list of rotations and removes the $\eta$ loss. It does not assert that the exponent is optimal for the constructed family or among all unions of $k$ grids. For the separate three-grid construction of Peres, Adiceam, Solomon and Weiss [2, Section 7.1] prove $O(\epsilon^{-3})$. Stronger deterministic visibility estimates outside the finite-grid restriction, such as those of Tsokanos [3], concern a different class. The exact exponent one relevant to Danzer's problem [4] is not established.

The unscaled example unions are not uniformly discrete. Indeed the difference group of the first two linear lattices contains $(2\mathbb Z+2S\mathbb Z)^2$: use $w_1=2$ and $2w_2-3w_1=-2S\mathbf i$, followed by multiplication by $\mathbf i$. This group is dense and gives arbitrarily close distinct pairs for any translations. The unions have finite density since each lattice does.

The supplementary checker exhausts primitive projective input directions for $k=2,3,4$ in the reduction modulo $p$. The determinant proof above is symbolic for every $k$ and does not rely on that check.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. V. Shirandami, *Dense forests constructed from grids*, Math. Z. **305** (2023), article 15. [DOI](https://doi.org/10.1007/s00209-023-03331-5).
2. F. Adiceam, Y. Solomon and B. Weiss, *Cut-and-project quasicrystals, lattices, and dense forests*, J. London Math. Soc. **105** (2022), 1167–1199. [DOI](https://doi.org/10.1112/jlms.12534).
3. I. Tsokanos, *Danzer's problem, effective constructions of dense forests and digital sequences*, Mathematika **68** (2022), 1014–1029. [DOI](https://doi.org/10.1112/mtk.12153).
4. L. Danzer, *Convexity*, Proc. Coll. Copenhagen (1965), p. 310; cited in R. P. Bambah and A. C. Woods, *On a problem of Danzer*, Pacific J. Math. **37** (1971), 301–306. [Journal PDF](https://msp.org/pjm/1971/37-2/pjm-v37-n2-p02-p.pdf).
