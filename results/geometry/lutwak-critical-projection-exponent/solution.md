# Counterexamples at the critical exponent for affine quermassintegral monotonicity

**Question.** How far does Lutwak's proposed projection-moment comparison fail at, and near, its quadratic threshold?

**Answer.** Along the entire threshold in the original range of exponents, except for one ten-dimensional endpoint, a third-order perturbation resolves the comparison negatively. Let \(1\le m<k\), \(n=(m+2)(k+2)-2\), and \((m,k)\ne(1,2)\). In particular, there are origin-symmetric smooth strictly convex bodies in \(\mathbb R^n\), arbitrarily close to the ball, with
\[
 I_{m,-n}(K)^{1/m}<I_{k,-n}(K)^{1/k}.
\]
Here \(I_{j,p}(K)=\big(\int_{G_{n,j}}|P_FK|^p \,dF\big/\int_{G_{n,j}}|P_FB_K|^p\,dF\big)^{1/p}\), with probability Haar measure and \(B_K\) the equal-volume ball. This is the critical dimension missing from Chen–Li–Wang's strict condition \(n>(m+2)(k+2)-2\). The following statement includes all critical exponents, not just \(p=-n\).

**Theorem.** Set \(S=(m+2)(k+2)\). If \(n\ge S-2\), define
\[
 r_c=\frac{(n+1)(n+3)S}{(n+2)(n+4)-S}-1.
\]
For every \(r_c\le r\le n\), there exist origin-symmetric smooth strictly convex bodies arbitrarily close to the ball with \(I_{m,-r}^{1/m}<I_{k,-r}^{1/k}\), except that this result does not cover \((m,k,n,r)=(1,2,10,10)\). Here \(r_c>0\) because \(S\ge12\): the comparison between the numerator of \(r_c+1\) and its denominator reduces to \(S(n+2)^2>(n+2)(n+4)\). Also \(r_c\le n\) exactly when \(S\le n+2\).

## Proof

Put \(Y(u)=u_1^4-6u_1^2/(n+4)+3/[(n+2)(n+4)]\) and \(h_t=1+tY\), the zonal family used by Chen–Li–Wang. It is the support function of a smooth strictly convex centrally symmetric body \(K_t\) for both signs of sufficiently small \(t\): \(h_t>0\) and the curvature matrix \(I+t(D^2Y+YI)\) is positive definite uniformly on the sphere. For a \(j\)-plane \(F\), put \(q=|P_Fe_1|^2\) and \(x=(u\cdot P_Fe_1/|P_Fe_1|)^2\), using any axis when \(q=0\). On the unit sphere of \(F\) let
\[
 A=q^2,\quad B=-6q/(n+4),\quad C=3/[(n+2)(n+4)],\quad f=A x^2+B x+C.
\]
For \(j\ge2\), the two curvature eigenvalue fields of \(D_F^2 f+fI\) are
\[
 a=C-Bx-3Ax^2\quad(j-2\text{ copies}),\qquad
 b=C+2B+(12A-3B)x-15Ax^2\quad(1\text{ copy}).
\]
Indeed, in the unsquared height coordinate \(z=\sqrt{x}\) (choose signed \(z\)), the eigenvalue \(f-zf_z\) occurs off the meridian, and the meridional eigenvalue is \(f-zf_z+(1-z^2)f_{zz}\). They coincide at the poles. Normalized projection volume is
\[
 V_j(F,t)= \mathbb E_x[(1+tf)(1+ta)^{j-2}(1+tb)]
 =1+v_{j,1}t+v_{j,2}t^2+v_{j,3}t^3+O(t^4).
\]
For \(j=1\) the formula is interpreted formally at \(x=1\): \(a=b\), so the two curvature factors cancel, giving exactly the normalized length. The curvature determinant integral has no missing factor: \(|P_F K|=(1/j)\int_{S_F}h\det(D_F^2h+hI)\,d\omega_F\) and \(|S_F|=j\kappa_j\), where \(\kappa_j\) is unit-ball volume in dimension \(j\).

All finite coefficient calculations use the two moment substitutions
\[
 \mathbb E_x x^\ell=\prod_{r=0}^{\ell-1}\frac{1+2r}{j+2r},\qquad
 \mathbb E_F q^\ell=\prod_{r=0}^{\ell-1}\frac{j+2r}{n+2r}.
\]
They follow from the coordinate squares of a uniform sphere (equivalently independent Gaussian squares divided by their sum); the first also holds at \(j=1\). In particular \(\mathbb E_F v_{j,1}=j\mathbb E_{S^{n-1}}Y=0\).

For \(p=-r<0\), all dependence on the equal-volume reference ball cancels in the log-ratio: each \(\log I_{j,-r}(K_t)^{1/j}\) is \(-(rj)^{-1}\log \mathbb E_F V_j^{-r} - n^{-1}\log V_n\). Thus its comparison is the difference of the uniform binomial-log coefficients of \(-(rj)^{-1}\log \mathbb E_F V_j^{-r}\). In orders 2 and 3 these are respectively
\[
 Q_j=\frac{\mathbb E v_{j,2}-(r+1)\mathbb E v_{j,1}^2/2}{j},\qquad
 S_j=\frac{\mathbb E v_{j,3}-(r+1)\mathbb E (v_{j,1}v_{j,2})+(r+1)(r+2)\mathbb E v_{j,1}^3/6}{j}.
\]
The support polynomials and derivatives are uniformly bounded on the compact incidence bundle; projection volumes are uniformly near 1 after normalization, so all fourth-order remainders survive Grassmannian integration and log, as stated. At \(r=n\), the second-order difference \(Q_m-Q_k\) vanishes for the given critical relation, also directly from Chen–Li–Wang Eq. (1.7).

The quadratic coefficient of the comparison is
\[
 Q_m-Q_k=\frac{3(k-m)\|Y\|_2^2}{2(n-1)}
 \left[n+3-\frac{r+1}{n+1}\left(\frac{(n+2)(n+4)}{S}-1\right)\right].
\]
This follows also by combining the incidence averages and fourth-mode Radon moment in Chen–Li–Wang, Proposition 3.2 and Lemma 4.1, replacing the binomial exponent by \(-r\). It is negative for \(r>r_c\), which proves the strict range. Hereafter set \(r=r_c\).

Put \(T=m+k+4\), \(D_0=(n+2)(n+4)-S\). The cubic coefficient \(S_m-S_k\) is
\[
 \frac{288(k-m)(n+1)(n+3)P(n,S,T)}
 {nS(n+2)(n+4)^3(n+6)(n+8)(n+10)D_0^2},
\]
where the polynomial is
\[
\begin{aligned}
 P(n,S,T)={}&(n-8)TS^3-(7n^2+30n+32)TS^2\\
 &+(-n^4-n^3+46n^2+184n+192)TS\\
 &+(6n^4+84n^3+432n^2+960n+768)T\\
 &+(-3n^2+14n+80)S^3+(n^4+18n^3+63n^2+20n-80)S^2\\
 &-(13n^4+168n^3+832n^2+1872n+1600)S.
\end{aligned}
\]
This identity follows by applying the two moment substitutions to the exact polynomial coefficients \(v_{j,a}\); the accompanying symbolic arithmetic checker verifies it as an identity after clearing denominators. At \(n=S-2\), \(P=S(S-12)(S+1)(S+2)^2(S-T+1)\), giving the simpler endpoint coefficient
\[
 S_m-S_k
 =\frac{288(k+1)(k-m)(m+1)(n-10)(n+1)}
 {n(n+2)^3(n+4)(n+6)(n+8)(n+10)}.
\]

**Nonvanishing in the full critical exponent range.** Write \(z=n-S+2\ge0\) and \(P=\sum_{i=0}^4 P_i(S,T)z^i\). Each \(P_i\) is affine in \(T\). If \(m\ge2\) then \(S\ge20\) and \(T\le S/4+4\) by \((m+2-4)(k+2-4)\ge0\); the coefficients of both \(-\partial_TP_i(S,T)\) and \(P_i(S,S/4+4)\), expanded in \(S-20\), are strictly positive, as verified by the elementary polynomial expansion in the checker. Hence \(P>0\). If \(m=1,k\ge5\), all coefficients of \(P\) in \(z\) and \(k-5\) are positive. The cases \(m=1\), \(k=2,3,4\) give, respectively,
\[
\begin{aligned}
 &-54z(z+2)(z+8)(z+10),\\
 &-6(z+12)(7z^3-67z^2-3622z-23120),\\
 &-18(z^4-125z^3-6362z^2-94416z-456000).
\end{aligned}
\]
For \(k=3\) and \(k=4\) there is one positive root by Descartes' rule and the respective exact changes of sign between 30 and 31, and between 166 and 167. Neither has a nonnegative integer root. For \(k=2\) the only nonnegative root is \(z=0\), the excluded triple. In all other cases the cubic coefficient is nonzero, and choosing the sign of \(t\) to make its cubic term negative proves the theorem.

## Primary sources and limits

- E. Lutwak, [Inequalities for Hadwiger's harmonic quermassintegrals](https://doi.org/10.1007/BF01474188), *Math. Ann.* **280** (1988), 165–175. R. J. Gardner, [*Geometric Tomography*](https://doi.org/10.1017/CBO9781107341029), second edition (2006), Problem 9.5, recorded the endpoint conjecture.
- E. Milman and S. Yehudayoff, [Sharp isoperimetric inequalities for affine quermassintegrals](https://doi.org/10.1090/jams/1013), *J. Amer. Math. Soc.* **36** (2023), 1061–1101, Conjecture 1.6 gives the broader \(-n\le p<0\) question.
- S. Chen, Y. Li, X. Wang, [On the monotonicity of affine quermassintegrals, v3 (May 1, 2026)](https://arxiv.org/html/2604.26828v3), Theorem 1.1 strict \(n>(m+2)(k+2)-2\), Theorem 1.2 positive 3D, §7 first comparison positive in 4D. Eq. (1.7) is second order with cubic remainder, not the boundary theorem here. Its quartic zonal harmonic was reused with attribution. Our distinct contribution is the full critical-exponent family (with the one stated exception), including the missing integer-dimensional boundary at \(r=n\). We do not determine monotonicity for any comparison outside the stated range.

## AI Usage

This note is part of OpenSmallProblems. OpenAI's Dot developed the cubic expansion, checked the exact polynomial identities and signs, and drafted the proof. Alexey Kravatskiy directs and curates the project.
