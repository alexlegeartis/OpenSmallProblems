# A Visibility Exponent Below Five for a Uniformly Discrete Three-Grid Forest

Alexey Kravatskiy · 6 December 2026

## Abstract

We give a union of three explicit translated planar lattices with minimum separation at least $1/8$ and visibility $O(\epsilon^{-4999/1000})$ with an ineffective implied constant. The construction is a cubic specialization of the lattice scheme of Adiceam, Solomon and Weiss. The strict improvement uses the Subspace Theorem and finiteness of almost-unit equations: a putative very long empty tube forces an integer plane whose primitive normal has two coordinates with a large common divisor, contrary to the height estimates for ratios of cubic conjugates. For the same lattices, powers of a cubic unit give a lower bound of order $\epsilon^{-2}$. Both visibility bounds hold for arbitrary shifts.

## Main theorem

For a set $F\subset\mathbb R^2$, let $V_F(\epsilon)$ be the infimum of lengths for which every segment comes within $\epsilon$ of $F$. Here a grid is a translate of a full-rank planar lattice; uniform discreteness means a positive minimum separation between distinct sites.

Let $\alpha=\sqrt[3]{2}$, $v=(\alpha,\alpha^2)$, and let

$$
\Gamma_0=\mathbb Z^2,\quad
\Gamma_1=\mathbb Z e_2+\mathbb Z v,\quad
\Gamma_2=\mathbb Z e_1+\mathbb Z v.
$$

Use physical lattices $\Lambda_j=\Gamma_j^*$. For every choice of translations $t_j$, their union $F=\bigcup_j(t_j+\Lambda_j)$ has

$$
\epsilon^{-2}\ll V_F(\epsilon)\ll\epsilon^{-4999/1000}
$$

uniformly in the translations as $\epsilon\downarrow0$. The lower power two is not asserted sharp; the upper constant is not effective. For the particular shifts $t_0=0,t_1=(0,1/2),t_2=(1/2,1/2)$, the union is uniformly separated with pairwise distance at least $1/8$ between distinct sites. Uniform separation is not asserted for arbitrary shifts.

This triple is a cubic specialization of the lattice scheme of Adiceam, Solomon, and Weiss [1, §6.1], not their specific biquadratic example of Prop. 6.7. Their Theorem 1.3 gives $O_\eta(\epsilon^{-(5+\eta)})$ for the latter. The cubic norm already removes $\eta$ in the same §6.1 argument for the present specialization, as discussed below. Their §8(1) question about the particular originally presented example is not resolved. Our upper bound uses the Subspace Theorem and the almost-unit finiteness lemma stated by Xiao [2, Theorem 2.1 and Lemma 2.11]. The theorem concerns this one triple, and its separation statement uses the shifts specified above.

## Geometry and prior-art identification

Sharing a dual vector $w$ forces the two associated translated physical grids onto phases differing by $w\cdot(t_i-t_j)$ modulo one, so pairwise distance is at least the circular phase difference divided by $\|w\|$. Use $e_2,e_1,v$ for the pairs (0,1), (0,2), (1,2), giving differences $1/2,1/2,\alpha/2$ modulo one respectively (up to sign). Since $1<\alpha<4/3$, $\operatorname{dist}(\alpha/2,\mathbb Z)>1/3$, $\|v\|<8/3$. Any two distinct sites in a single grid are separated by at least the reciprocal operator norm of its dual basis matrix: this follows from $\|B^T(y-y')\|\ge1$. These dual matrices have norms below $8/3$, via the Frobenius bound $1+\alpha^2+\alpha^4<64/9$; thus the claimed $1/8$ holds.

Physical bases for the other two grids are $\left(\begin{smallmatrix}1/\alpha&-\alpha\\0&1\end{smallmatrix}\right)$ and $\left(\begin{smallmatrix}1&0\\-1/\alpha&1/\alpha^2\end{smallmatrix}\right)$. By subtracting one integral generator from the shear column in each, the ASW parameters are

$$
(A,B,C,D)=(-\alpha-1/\alpha,\ -1/\alpha-1/\alpha^2,\ 1/\alpha,\ 1/\alpha^2).
$$

Then $(A+C)(B+D)=1$ and $C/[D(A+C)]=-1$. Both $(1,A,C)$ and $(1,B,D)$ are linearly independent over $\mathbb Q$ since $1/\alpha=\alpha^2/2$, $1/\alpha^2=\alpha/2$. The cubic norm gives $\|PA+QC\|,\|PB+QD\|\gg\max(|P|,|Q|)^{-2}$ for nonzero integer pairs (clear denominators by 2, and bound the two conjugates of the nearest-integer difference by $O(\max(|P|,|Q|))$). Thus their §6.1 visibility proof specializes to the exact power five here, but the strict saving below five is not an output of that argument.

## Integer plane forced by a long empty segment

For any fixed full-rank planar lattice, a missed segment of direction $e$, length $L\gg\epsilon^{-1}$, admits a primitive physical dual vector $z$ with $\|z\|\ll\epsilon^{-1}$ and $|z\cdot e|\le 2/L$. For completeness, pull back by the primal basis $T^{-1}$. The radius becomes $\epsilon/\|T\|$ and the length $L\|T^{-1}e\|$; their tube is guaranteed to be missed. In unit lattice coordinates take the coordinate with directional component of modulus at least $1/\sqrt2$: at least half the normalized length in consecutive integer slices gives a modular progression $\beta+j\theta$. Dirichlet with the slice-count cap $N$ produces a reduced rational $p/q$ with $1\le q\le N$ and $|q\theta-p|\le1/N$. The first $q$ points are within $1/N$ of an evenly spaced circle grid, so a missed radius $\eta$ with $N\ge2/\eta$ requires $q<1/\eta$. The primitive perpendicular $(-p,q)$ has norm $<3/\eta$ and longitudinal component at most $2$ divided by the normalized length. Transforming back by $T^{-T}$ gives the stated physical bounds, with height at most $3\|T\|\|T^{-1}\|/\epsilon$; primitivity is in the lattice basis. Everything is uniform in shifts.

Fix $\kappa=1/1000$. Suppose there are missed segments $L\ge Q^{5-\kappa}$ for unbounded $Q=C/\epsilon$, where $C$ dominates the three fixed short-normal extraction constants. The primitive integer preimages under $\phi(a,b,c)=(a+\alpha c,b+\alpha^2c)$ lie in a rational plane of rank exactly two since their integer determinant is $O(Q^2/L)=o(1)$, and a common nonzero line cannot lie in all three coordinate planes. Their primitive plane normal $H=(a,b,c)$ has $\|H\|\ll Q^2$. Let $\Delta_0=c-\alpha a-\alpha^2b$, $\Delta_1,\Delta_2$ its other conjugates, $N=|\Delta_0\Delta_1\Delta_2|\ge1$, $g=\gcd(a,b)$, $x=\Delta_1/\Delta_0$, $y=\Delta_2/\Delta_0$, $T=|\Delta_1/\Delta_0|$.

For any independent pair of preimages the physical determinant is $m\Delta_0$ with $m\in\mathbb Z\setminus\{0\}$. For the transformed determinant, the map $u\mapsto(\phi(u)\cdot e,\phi(u)\cdot e^\perp,u_3)$ has determinant of modulus one. Its first row is $O(1/L)$ and the other two are $O(Q)$. The rational rank argument then gives the cross product $mH$ for an independent pair, with $m$ a nonzero integer by primitivity. Cauchy–Binet evaluates its physical determinant as $(-\alpha,-\alpha^2,1)\cdot(mH)$. The extraction bounds give $|\Delta_0|\ll Q^{-4+\kappa}$. The conjugates have equal absolute values between a constant times $Q^{2-\kappa/2}$ and a constant times $Q^2$, by their coefficient bound and $N\ge1$. Since the primitive first dual normal has coordinates $(b,-a)/g$, this gives $g\gg Q^{1-\kappa/2}$,. In particular

$$
\begin{aligned}
\log g&\ge(1-\kappa/2)\log Q-O(1),\\
0\le\log N&\le\kappa\log Q+O(1),\\
 (6-3\kappa/2)\log Q-O(1)&\le\log T\le6\log Q+O(1).
\end{aligned}
\tag{1}
$$

In the degree-six splitting field, take normalized absolute values and let $S$ be the archimedean places. At the three places the log-modulus exponents for $x,y$, in units $\tfrac13\log T$, are $(1,1),(0,-1),(-1,0)$. For each conjugate the nonarchimedean mass $\sum_{w\notin S}-\log|\Delta_i|_w$ is $(1/3)\log N$. Also at each place dividing the rational integer $g$, both $x,y$ are units congruent to 1 modulo $g$, since $\Delta_i\equiv c\bmod g$ and $\gcd(c,g)=1$.

### A Subspace-Theorem estimate

Use all 48 monomials $t_{a,b}=x^a y^b$ with $0\le a,b\le7,\ 4\le a+b\le11$. The count is $64-10-6=48$. Divide each by the same anchor $x^4$, and call the resulting monomials $\tau$; the anchor becomes 1. Form the vector $U$ of the $D=47$ values $\tau-1$ for the other monomials. They are linearly independent Laurent polynomials. $U$ is nonzero for the points here because, for example, the ratio of $x^5$ to $x^4$ is $x$ and $|x|=T$ tends to infinity.

At each archimedean place $v$, choose the monomial $\tau_v$ of least modulus. The $D$ differences $\tau-\tau_v$, $\tau\ne\tau_v$, are independent linear forms $L^v_j$ on the vector $U$: they are obtained by changing the anchor to another one of the same distinct monomials. Their values have modulus at most a fixed place constant times $|\tau|_v$. The ordinary Schmidt Subspace Theorem (e.g. Xiao [2, Theorem 2.1]) therefore gives, outside finitely many proper linear subspaces for each choice of forms,

$$
\sum_{v\in S}\sum_j\log\frac{|U|_v}{|L^v_j(U)|_v}\le (D+1)h(U)+O(1),
\tag{2}
$$

where $|U|_v=\max_j|U_j|_v$ and $h(U)$ is its projective height. There are finitely many possible anchors, so all exceptional subspaces are one fixed finite family; zero form values may also be placed in its proper hyperplanes.

At a finite place set $B_w=|\log|x|_w|+|\log|y|_w|$. Every shifted monomial has both exponents of absolute value at most seven, so $|\log|\tau|_w|\le7B_w$, and $\sum_{w\notin S} B_w\le(4/3)\log N$. At $w\mid g$ all coordinates of $U$ are divisible by $g$ in the local ring and $B_w=0$. Thus

$$
\sum_{w\notin S}\log|U|_w\le-\log g+\tfrac{28}3\log N,\qquad
 \sum_{w\notin S}\log^+|U|_w\le\tfrac{28}3\log N.
\tag{3}
$$

The unshifted archimedean exponents $a+b,-b,-a$ have maxima $11,0,0$ and minima $4,-7,-7$. The three exponent shifts from dividing by the anchor sum to zero. Consequently

$$
h(U)\le\tfrac{11}3\log T+\tfrac{28}3\log N+O(1),\qquad
 \sum_{v\in S}\log|\tau_v|_v=-\tfrac{10}3\log T.
$$

Also, by the product formula for each monomial,

$$
-\sum_{v\in S}\sum_{\tau\ne\tau_v}\log|\tau|_v
=\sum_{w\notin S}\sum_{\tau}\log|\tau|_w+\sum_{v\in S}\log|\tau_v|_v
\ge-\tfrac{28}3 D\log N-\tfrac{10}3\log T;
$$

the anchor 1 contributes nothing at every place. Inserting these inequalities and (3) into (2) and cancelling $D h(U)$ yields

$$
\log g\le\tfrac7{47}\log T+\tfrac{28}3(2+1/47)\log N+O(1).
\tag{4}
$$

Under (1), the right coefficient of $\log Q$ is $42/47+(28/3000)(2+1/47)<.92$, whereas the left coefficient is at least $1-\kappa/2=.9995$. Thus an infinite subsequence must lie in the fixed finite family of exceptional subspaces.

### Eliminating the exceptional subspaces

If infinitely many $U$ lie in a proper linear subspace, a nonzero fixed linear form annihilating the subspace gives a nonzero Laurent polynomial relation with at most 48 terms. Pass to a fixed minimal vanishing subset of these terms and divide by minus one term, obtaining a nondegenerate equation $\sum_{j=1}^m w_j=1$ in $1\le m\le47$ summands. Each $w_j$ is a fixed nonzero constant times $x^r y^s$ with $(r,s)\ne(0,0)$.

Put $M=\max(|r+s|,|r|,|s|)$. The positive parts of the three zero-sum archimedean exponents $r+s,-s,-r$ sum to $M$, so the height of $x^r y^s$ is at least $(M/3)\log T$. The nonarchimedean mass of each $\Delta_i$ is $\log N/3$, giving

$$
h_{\bar S}(x^r y^s)\le\tfrac13(|r+s|+|r|+|s|)\log N
 =\tfrac{2M}3\log N.
$$

Multiplication by fixed coefficients changes the bounds by $O(1)$ only, or else add their finitely many exceptional places to $S$. Thus every summand has unbounded height but relative non-$S$ height at most

$$
2\log N/\log T+o(1)\le 2\kappa/(6-3\kappa/2)+o(1)<1/2500.
$$

The Evertse almost-unit finiteness statement, as formulated in Xiao [2, Lemma 2.11], applies because $1/2500<1/(47\cdot48)\le1/(m(m+1))$ and no proper subsum vanishes. It contradicts the unbounded heights. Hence no such sequence of missed segments exists, proving the explicit $4.999$ power uniformly in translations.


## A lower bound of power two, using the cubic unit

Let $u=\alpha-1\in(1/4,1)$, a cubic unit with norm 1. Write $u^n=c_n-\alpha a_n-\alpha^2b_n$ with integer $a_n,b_n,c_n$, and $Q_n=u^{-n/2}$. The complex conjugates of $u^n$ have absolute value $Q_n$; discrete Fourier inversion in the three embeddings shows $|a_n|,|b_n|,|c_n|\le Q_n$. The physical duals

$$
z_0=(b_n,-a_n),\quad z_1=(-\alpha b_n,c_n-\alpha^2b_n),\quad
 z_2=(-c_n+\alpha a_n,\alpha^2a_n)
$$

are all nonzero: a zero would leave the positive $u^n<1$ as an integer multiple of one of $1,\alpha,\alpha^2$, impossible. They have norms $<5Q_n$ and the last two determinants with $z_0$ are $b_nu^n,-a_nu^n$. Thus along a unit direction perpendicular to $z_0$ the longitudinal components are at most $u^n=Q_n^{-2}$ in absolute value.

For arbitrary shifts choose a common centre where the three dual phases $\operatorname{dist}(z_j\cdot(x-t_j),\mathbb Z)$ are all at least $1/8$. Indeed along any line nonorthogonal to all three normals the three excluded phase sets have density $1/4$ each on long intervals, with a bounded endpoint error. The centred segment of half-length $Q_n^2/16$ has phase drift at most $1/16$; its tube of radius $\epsilon\le1/(160Q_n)$ changes phases by less than another $1/32$. Thus the entire tube is empty. Choose the largest $n\ge1$ with $Q_n\le1/(160\epsilon)$, available for $\epsilon\le1/320$; the consecutive ratio $u^{-1/2}<2$ gives $Q_n>1/(320\epsilon)$. Therefore $V_F(\epsilon)>1/(8\cdot320^2\epsilon^2)$, uniformly in shifts.


## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. F. Adiceam, Y. Solomon and B. Weiss, *Cut-and-project quasicrystals, lattices, and dense forests*, J. Lond. Math. Soc. **105** (2022), 1167–1199, Theorem 1.3, §6.1 and §8. [Preprint](https://arxiv.org/html/1907.03501v2).
2. Z. Xiao, *Greatest common divisors for polynomials in almost units and applications to linear recurrence sequences*, Math. Z. **306** (2024), 61. [DOI](https://doi.org/10.1007/s00209-024-03453-4) · [Preprint](https://arxiv.org/html/2110.01751v3).
