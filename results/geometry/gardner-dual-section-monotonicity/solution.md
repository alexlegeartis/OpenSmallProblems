# A counterexample to dual affine quermassintegral monotonicity

**Question.** Does Gardner's monotonicity inequality for moments of central sections hold if both section dimensions are at least two?

**Answer.** No. In dimension five, smooth origin-symmetric strictly convex bodies arbitrarily close to the Euclidean ball have a strictly larger normalized fifth moment for two-dimensional sections than for three-dimensional sections, after taking the root prescribed by the section dimension.

## Statement

For Haar probability measure on \(G_{n,j}\) and unit-ball volume \(\kappa_j\), put
\[
 M_{j,r}(K)=\left(\int_{G_{n,j}}
      \left(\frac{|K\cap F|_j}{\kappa_j}\right)^r\,dF\right)^{1/(rj)}.
\]
Gardner's proposed monotonicity is \(M_{m,r}\le M_{k,r}\) for \(m<k\) and \(0<r\le n\). His 2007 Theorem 7.4 establishes the case \(r\le k\). His Theorem 7.7 gives counterexamples at \(r=n\) when \(m=1\). In the November 28, 2025 update to *Geometric Tomography*, printed p. 44, Eq. (42) and the surrounding text expressly leave open whether the inequality holds on excluding line sections.

**Theorem.** If \(2\le m<k\le n-1\) and
\[
 3(r-1)\left(\frac{(n+2)(n+4)}{(m+2)(k+2)}-1\right)> n^2-1,
 \qquad 0<r\le n,
\]
then some smooth origin-symmetric strictly convex \(K\subset\mathbb R^n\) arbitrarily close to the ball satisfies \(M_{k,r}(K)<M_{m,r}(K)\). At \(r=n\), the condition simplifies to \((m+2)(k+2)<3(n+2)\); in particular it holds for \((m,k,n)=(2,3,5)\).

In Gardner's codimension notation \(\widetilde\Phi_{n-j,r}=\kappa_n M_{j,r}^j\). Thus the five-dimensional example directly reverses Eq. (42) at \(n=r=5\) and indices \(i=2,\ j=3\), which meet \(j\le n-2\).

## Proof

Use the zonal polynomial
\[
 Y(u)=u_1^4-\frac{6u_1^2}{n+4}+\frac{3}{(n+2)(n+4)},
 \qquad u\in S^{n-1},
\]
of zero spherical mean. Put \(\rho_{K_t}=1+tY\). This gives an origin-symmetric smooth strictly convex body for both signs of sufficiently small \(t\): \(h_{K_t^\circ}=1/(1+tY)\) is positive and \(C^2\)-close to the constant \(1\), hence its spherical curvature matrix is positive definite. The polar of this smooth strictly convex positive-curvature body is again smooth and has positive curvature. The formula for \(Y\) and the Grassmannian moment computation below also occur in the different projection problem of Chen–Li–Wang (2026, Lemma 4.1).

Write \(R_j f(F)\) for the probability spherical average of \(f\) over \(F\cap S^{n-1}\). Radial integration in \(F\) and the binomial formula give the normalized section volume
\[
 V_j(F,t)=\frac{|K_t\cap F|_j}{\kappa_j}
   =R_j(1+tY)^j
   =1+j tR_jY+\frac{j(j-1)}2 t^2R_j(Y^2)+O(t^3).
\]
The expansions are uniform in \(F\) because \(Y\) is bounded and \(V_j(F,t)\) is bounded away from zero for sufficiently small \(|t|\). Fubini and rotation invariance give \(\int R_jY\,dF=0,\ \int R_j(Y^2)\,dF=\|Y\|_2^2\), with probability measure on the full sphere. Hence
\[
 \log M_{j,r}(K_t)=
 \left(\frac{j-1}{2}\|Y\|_2^2+\frac{r-1}{2j}
                  \int_{G_{n,j}}(jR_jY)^2\,dF\right)t^2+O(t^3).
\]

For completeness, put \(q=|P_Fe_1|^2\). The conditional spherical coordinate moments are \(R_j(u_1^2)=q/j\) and \(R_j(u_1^4)=3q^2/[j(j+2)]\), so that
\[
 jR_jY=\frac{3q^2}{j+2}-\frac{6q}{n+4}+\frac{3j}{(n+2)(n+4)}.
\]
The random variable \(q\) has the same law as the sum of the first \(j\) coordinate squares of a uniform point on \(S^{n-1}\). For \(\ell=0,\dots,4\) its moments are \(\mathbb E q^\ell=\prod_{a=0}^{\ell-1}(j+2a)/(n+2a)\). Squaring the displayed quadratic and inserting these moments gives
\[
 \frac{\int(jR_jY)^2\,dF}{j\|Y\|_2^2}
 =\frac{3(n-j)(n-j+2)}{(j+2)(n-1)(n+1)}.
\]
Here \(\|Y\|_2^2=24(n-1)(n+1)/[n(n+2)^2(n+4)^2(n+6)]\), obtained by the same moments at \(j=1\). Subtracting the coefficients at \(k\) and \(m\) gives
\[
 \log\frac{M_{k,r}(K_t)}{M_{m,r}(K_t)}
 =\frac{(k-m)\|Y\|_2^2}{2}
 \left[1-\frac{3(r-1)}{n^2-1}
   \left(\frac{(n+2)(n+4)}{(m+2)(k+2)}-1\right)\right]t^2+O(t^3).
\]
The coefficient is strictly negative under the theorem's hypothesis. For \(n=r=5\), \(m=2\), \(k=3\), the two moment ratios before differencing are \(15/32\) and \(1/5\), and the coefficient is exactly \(-4/40425\). This is a strict violation for every sufficiently small nonzero \(t\).

## References

1. R. J. Gardner, [The dual Brunn–Minkowski theory for bounded Borel sets: Dual affine quermassintegrals and inequalities](https://doi.org/10.1016/j.aim.2007.05.018), *Adv. Math.* **216** (2007), 358–386, Eq. (41), Theorems 7.4 and 7.7. The article identifies the original question as Problem 9.6 in the 1995 first edition of *Geometric Tomography*.
2. R. J. Gardner, [Geometric Tomography, second edition: Corrections and Update](https://faculty.gardner.wwu.edu/Update%20Version%202_1.pdf#page=44), version 2.1, November 28, 2025, printed p. 44, Eq. (42) and following text.
3. S. Chen, Y. Li, X. Wang, [On the monotonicity of affine quermassintegrals](https://arxiv.org/html/2604.26828v3), arXiv:2604.26828v3, May 1, 2026, Lemma 4.1 (projection setting).

## AI Usage

This note is part of OpenSmallProblems. OpenAI's Dot identified Gardner's open comparison, developed and checked the radial perturbation argument, and drafted the note. Alexey Kravatskiy directs and curates the project.
