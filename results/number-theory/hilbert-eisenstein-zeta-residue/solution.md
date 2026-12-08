# Exact Hilbert Eisenstein Congruences from a $p$-adic Zeta Residue

Alexey Kravatskiy · 8 December 2026

## Abstract

For a totally real field $K$ and an odd prime $p$, we determine all even weights for which the normalized standard Hilbert Eisenstein series has principal-cusp expansion congruent to $1$ modulo $p^m$. The criterion involves the tame cyclotomic norm image and the valuation of Colmez's $p$-adic zeta residue. Reinhart's counterexample to the Ankeny–Artin–Chowla conjecture gives an explicit counterexample to the unconditional special-value formula in Andreatta and Goren's 2003 preprint, Proposition 14.2.

## The exact criterion

Let $D=(p-1)/[K\cap\mathbb Q(\zeta_p):\mathbb Q]$ and $\rho=\operatorname{Res}_{s=1}\zeta_{K,p}(s)$, where the $p$-adic zeta function is normalized by interpolation with all Euler factors over $p$ removed. Use $v_p(0)=+\infty$. Let $E_{K,k}$ denote the constant-term-one standard level-one Hilbert Eisenstein series at the principal cusp, in even weight $k\ge2$ ($k\ge4$ if $K=\mathbb Q$). Then, for every integer $m\ge1$,
$
 E_{K,k}\equiv1\pmod{p^m}
 \quad\Longleftrightarrow\quad
 D\mid k\quad\text{and}\quad v_p(k)\ge m+v_p(\rho).
$
Congruence includes coefficientwise $p$-integrality. Consequently a congruence modulo $p$ of this Eisenstein type exists at some even weight if and only if Leopoldt's conjecture holds for $(K,p)$. In the affirmative case the smallest permissible weight is the least multiple of $D p^{\max(0,m+v_p(\rho))}$ satisfying the displayed restriction on $k$.

**Proof.** Write $Z_k=\zeta_K^{(p)}(1-k)$ for the value after deleting the Euler factors over $p$. Those factors at $1-k$ are $1-(N\mathfrak p)^{k-1}$, hence $p$-units. Thus $v_p(Z_k)=v_p(\zeta_K(1-k))$. The unnormalized Eisenstein series has constant coefficient $2^{-[K:\mathbb Q]}\zeta_K(1-k)$, integral nonconstant coefficients and coefficient $1$ at $q^1$. See [1, equation (15)] and [2, Theorem 18.3 in the author's 105-page version]. Therefore the desired congruence is precisely $v_p(Z_k)\le-m$.

The image of the cyclotomic norm $N$ on the abelian Galois group unramified outside $p$ at finite places is $\operatorname{Gal}(K(\mu_{p^\infty})/K)\subseteq\mathbb Z_p^\times$. Its tame image has order $D$: restriction to $\mathbb Q(\zeta_p)$ is the automorphism group over the intersection with $K$. Its wild part is $1+p^b\mathbb Z_p$ for an integer $b\ge1$. These are direct factors of the image, since their orders are prime to $p$ and pro-$p$, respectively. In particular, $D$ is even because $K$ is totally real. Take $u$ a topological generator of the wild part and an element $g$ with $N(g)=u$.

We use Deligne and Ribet's integrality theorem [3, (0.4)], in the formulation of [4, §1]. For any fixed $g$, if $\sum_i c_i N(x)^{k_i-1}$ is $p$-integral for all $x$, with constant test functions $c_i$ and positive even weights $k_i$, then
$
 \sum_i c_i(1-N(g)^{k_i})Z_{k_i}\in\mathbb Z_p .
$
For $D\nmid k$, choose $g$ with $N(g)^k\not\equiv1\pmod p$. A single test $c_1=1$ proves $v_p(Z_k)\ge0$.

For $D\mid k$, define $A(k)=(1-u^k)Z_k$, which is integral by the same single test. If $D\mid k,\ell$, the tame factors of $N(x)^{k-\ell}$ are $1$, so $N(x)^{k-1}-N(x)^{\ell-1}$ is divisible by $p^{b+v_p(k-\ell)}$ for every $x$. Applying the two tests $c_1=-c_2=p^{-b-v_p(k-\ell)}$ gives
$
 v_p(A(k)-A(\ell))\ge b+v_p(k-\ell).
$
Let $\ell=(p-1)p^j$ tend to zero $p$-adically. Interpolation and Colmez's residue formula [5, pp. 371–372] give
$
 A(\ell)\longrightarrow \rho\log_p(u),\qquad
 v_p(A(k)-\rho\log_p(u))\ge b+v_p(k).
$
Here $v_p(\log_p(u))=b$ and $v_p(1-u^k)=b+v_p(k)$. If $v_p(\rho)<v_p(k)$, the inequality gives $v_p(Z_k)=v_p(\rho)-v_p(k)$. Otherwise it gives $v_p(Z_k)\ge0$, including when $\rho=0$. This proves the criterion. Colmez's formula expresses $\rho$ as $2^{[K:\mathbb Q]-1}h_KR_p(K)\prod_{\mathfrak p\mid p}(1-N\mathfrak p^{-1})/\sqrt{\operatorname{disc}K}$; the non-regulator factors are nonzero. Thus $\rho\ne0$ is Leopoldt's conjecture in its regulator form. $\square$

## The explicit exception

Suppose $p\equiv1\pmod4$, $K=\mathbb Q(\sqrt p)$, and $\varepsilon=(t+u_0\sqrt p)/2$ is the fundamental unit. Then $D=(p-1)/2$ and $v_p(\rho)=v_p(u_0)-1$. To see the latter, the single prime above $p$ has norm $p$, and Colmez's formula reduces in valuation to
$
 v_p(\rho)=v_p(h_K)+v_p(\log_p\varepsilon)-\tfrac12-1.
$
The Minkowski bound $X=\sqrt p/2$ gives $h_K\le\sum_{n\le X}\tau(n)\le X(1+\log X)<p$. Also $t$ is a $p$-unit by the norm equation and
$
 \varepsilon/\overline\varepsilon=1+\frac{2u_0\sqrt p}{t-u_0\sqrt p}.
$
The deviation on the right has valuation $v_p(u_0)+1/2>1/(p-1)$, so its logarithm has the same valuation. That logarithm is $2\log_p\varepsilon$ because the norm is $\pm1$.

Reinhart [6, Theorem 2.3] exhibits $P=331914313984493$ with $P\mid u_0$. Therefore $\zeta_K(1-(P-1)/2)$ is $P$-integral. This contradicts the valuation $-1$ asserted in [2, Proposition 14.2] at $r=1$ (Proposition 20.2 in the author's 105-page version). That proof treats $\zeta(1-(p-1)/2)$ as a $p$-unit; by the Ankeny–Artin–Chowla congruence its positive valuation is precisely the possible obstruction. The attached integer checker refines the known divisibility to $v_P(u_0)=1$: the ordinary continued fraction for $\sqrt P$ has odd period $4453237$, and the square-root coefficient $y$ of its fundamental Pell unit satisfies $y/P\equiv85987431746628\pmod P$. Since $P\equiv5\pmod8$, the reduction of units modulo $2\mathcal O_K$ is in $\mathbb F_4^\times$; the fundamental Pell unit is either $\varepsilon$ or $\varepsilon^3$. In the cube case its coefficient is $u_0(3t^2+Pu_0^2)/8$, so the valuation is unchanged. The exact criterion then gives smallest weight $P^m(P-1)/2$ modulo $P^m$.

Goren [1, §3] already connected Eisenstein lifting in high weights to Leopoldt and gave the unit criterion for certain unramified fields and weights prime to $p$ after division by $p-1$. The result here is an exact boundary for all even weights and every totally real field, including ramification, and the explicit failure above. It concerns the normalized standard Eisenstein series, not arbitrary lifts. It does not give a conclusion about Vandiver's conjecture or a new Ankeny–Artin–Chowla counterexample.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identified the literature connection, developed and checked the weight criterion, replayed the Pell arithmetic, and drafted this note. Alexey Kravatskiy directs the project and curates its results.

## References

1. E. Z. Goren, [Hasse invariants for Hilbert modular varieties](https://www.math.mcgill.ca/goren/PAPERSpublic/Hasse.pdf#page=13), *Israel J. Math.* **122** (2001), 157–174, §3 and (15).
2. F. Andreatta and E. Z. Goren, [Hilbert modular forms: mod $p$ and $p$-adic aspects](https://arxiv.org/pdf/math/0308040#page=61), arXiv:math/0308040 (2003), Proposition 14.2; [author's 105-page version](https://www.math.mcgill.ca/goren/PAPERSpublic/congruences07112003.pdf#page=103), Proposition 20.2. *Mem. Amer. Math. Soc.* **173**, no. 819 (2005), [DOI: 10.1090/memo/0819](https://doi.org/10.1090/memo/0819).
3. P. Deligne and K. A. Ribet, [Values of abelian $L$-functions at negative integers over totally real fields](https://math.berkeley.edu/~ribet/Articles/deligne-ribet.pdf#page=3), *Invent. Math.* **59** (1980), 227–286, Theorem (0.4).
4. J. Ritter and A. Weiss, [Congruences between abelian pseudomeasures](https://arxiv.org/pdf/0711.0589#page=2), *Math. Res. Lett.* **15** (2008), 715–725, §1.
5. P. Colmez, [Résidu en $s=1$ des fonctions zêta $p$-adiques](https://webusers.imj-prg.fr/~pierre.colmez/residu.pdf#page=2), *Invent. Math.* **91** (1988), 371–389.
6. A. Reinhart, [A counterexample to the Conjecture of Ankeny, Artin and Chowla](https://arxiv.org/abs/2410.21864v3), arXiv:2410.21864 (2024, v3 2025), Theorem 2.3; forthcoming in *Algebra & Number Theory*.
