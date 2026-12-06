# Minimizing the Variance of Distances: Balls and Spherical Shells

Alexey Kravatskiy · December 6, 2026

## Abstract

We minimize the variance of the distance between two independent uniform points in a measurable set of fixed volume. The ball is the unique minimizer, up to translation and null sets, in dimensions one through four. In every higher dimension the minimum is attained and every minimizer is a spherical shell with positive inner radius. We characterize all optimal radii and the sharp constant by a finite one-variable prescription, answering the question in Section 28 of Steinerberger's open-problem list.

## Result

For each integer $d\ge 1$ and fixed volume, the minimum is attained. Up to null sets and translations, the unique minimizing shape is the ball for d=1,2,3,4. For every $d\ge 5$, **no convex domain minimizes**. Every minimizer is a concentric spherical annulus with positive inner radius. There is an exact finite scalar formula below for the sharp constant and all extremizing annuli in each dimension; no assertion that the scalar root is unique in every dimension. In d=5 the root is unique and algebraic by the check below.

Normalize the comparison ball to radius 1, with $\omega_d=|B_1^d|$. A domain of volume $V$ is rescaled by the factor $(\omega_d/V)^{1/d}$; the distance variance scales as length squared. Write $M(f)=\mathbb E|X-Y|$, $I(f)=\mathbb E|X|^2$ for centered unit-mass laws, $F(f)=2I(f)-M(f)^2$, and relax the domain class to probability densities $0\le f\le1/\omega_d$, of finite second moment. The optimizer below is always saturated, so this relaxation has no gap. If a uniform law on a finite-volume set does not have a second moment, then $\mathbb E|X-Y|^2=\infty$ (restrict $Y$ to a bounded ball of positive probability). Its variance in the extended quadratic sense $\inf_a\mathbb E(|X-Y|-a)^2$ is infinite, hence cannot minimize.

## Strict radialization, coercivity, existence

The distance kernel is strictly conditionally negative definite: on finite zero-mass signed measures $\eta$ with finite first absolute moment,
$$
\mathcal E(\eta)=-\iint |x-y|\,d\eta(x)d\eta(y)
=c_d'\int_{\mathbb R^d}|\widehat\eta(\xi)|^2|\xi|^{-d-1}\,d\xi\ge0,
$$
with equality exactly when $\eta=0$. This follows from rotation/scaling in $|z|=c_d'\int (1-\cos(\xi\cdot z))|\xi|^{-d-1}d\xi$, absolute Fubini by finite first moment, and uniqueness of Fourier transforms of finite measures. For the rotation average $\bar f$, $I(\bar f)=I(f)$ and $M(\bar f)-M(f)=\mathcal E(f-\bar f)$, because the potential of $\bar f$ is radial and its integral against $f-\bar f$ vanishes. Thus radialization strictly improves unless already radial, and a minimizer is radial after centering.

Let $K_d(r,s)=\mathbb E|r\Theta-s\Phi|$ for independent uniform sphere directions. For $d\ge 3$, $K_d(\sqrt u,s)$ is concave in $u$. In d=3, directly,
$$
K_3(r,s)=
\begin{cases}
s+r^2/(3s),&0\le r\le s,\\
r+s^2/(3r),&r\ge s.
\end{cases}
$$
The derivative in $u=r^2$ is constant at $1/(3s)$ initially, then $1/(2r)-s^2/(6r^3)$, strictly decreasing for $r>s$. For d>3, average orthogonal projection onto a uniformly random 3-plane: $\mathbb E_P|\pi_P v|=c_d''|v|$. A radial law projects to a radial 3D law independent of the chosen plane after identifying coordinates, and the projected evaluation radius is $r|\pi_P e_1|$. This expresses the d-dimensional radial distance potential, or shell kernel, as a positive average of 3D potentials composed with a linear scaling in $u$. For d=3, the potential $U_f(r)=\int|re_1-y| f(y)dy$ is strictly concave in $u$ above the innermost support radius squared, by the 3D derivative formula. For d>3, the projected radius of any radial law has positive mass below each $\rho>0$ (on every nonzero-radius sphere, directions can have projection norm arbitrarily small), and $|\pi_P e_1|>0$ a.s. This gives strict concavity for all $u>0$. The ball case is strictly concave there in d=3 also.

Write $\kappa_d=K_d(1,1)$. For $d\ge 3$ Jensen in the two radial variables separately gives $M(f)\le\kappa_d\sqrt{I(f)}$ for radial $f$. Also $\kappa_d<\sqrt2$ by strict Jensen of sqrt for the nondegenerate squared sphere distance. Thus $F\ge(2-\kappa_d^2)I$ after radialization. In d=1, any centered law $Z$ satisfies $\mathbb E|Z-Z'|\le(2/\sqrt3)\sqrt{\mathbb E Z^2}$: the quantile formula is $2\int_0^1(2t-1)Q_Z(t)dt$, and use Cauchy–Schwarz. In d=2, $|v|=(\pi/2)\mathbb E_\theta|\theta\cdot v|$, so this 1D inequality and Jensen yield $M\le(\pi/\sqrt6)\sqrt I$. Both squared factors are <2. These estimates yield a positive isoperimetric constant via $I\ge d/(d+2)$ under the density cap: the mass-balanced swap to $B_1$ decreases the integral of $|x|^2$.

A radial minimizing sequence has bounded I, hence tight. Weak limits preserve the cap (test against compactly supported nonnegative continuous functions) and radial symmetry, and I is lower semicontinuous. Bounded I yields uniform integrability of $|x|$, so M converges along the weakly converging sequence (independent product measures converge and their linear growth tail is uniformly integrable). Thus a relaxed minimizer is attained.

## Annulus shape for every $d\ge 3$ and finite formula

At a radial relaxed minimizer $f$, the first variation over any other radial density satisfying the cap and mass shows that f minimizes the linear functional with potential
$$
V(r)=2r^2-4M(f)U_f(r).
$$
The bathtub principle (or exchange equal small masses between differing potential levels) fills at the cap strictly below a threshold, is zero strictly above it and allows a partial occupation only on the threshold. Coercivity of V follows from $U_f(r)\le r+\mathbb E |X|$. Concavity above makes $V(\sqrt u)$ convex in $u$, strictly convex for $u$ larger than the square of the innermost support radius. Below that innermost radius, $f=0$ a.e. by definition; above it, every level set of a strictly convex function on an interval has at most two points. Consequently any possible partly occupied threshold is null as far as $f$ is concerned. Thus $f$ is exactly constant on one spherical annulus $a<r<b$ with $b^d-a^d=1$, possibly $a=0$. In particular every relaxed minimizer is an actual domain up to null sets.

For a positive inner radius, optimality requires $V(a)=V(b)$. Set $x=a/b$, let $f_x$ denote the uniform probability on $x<|y|<1$, and define $M_x=M(f_x)$, $I_x=d(1-x^{d+2})/[(d+2)(1-x^d)]$, $U_x(r)=U_{f_x}(r)$. Then the equality at the annular boundaries is
$$
q_d(x):=\frac{2M_x[U_x(1)-U_x(x)]}{1-x^2}=1.
$$
Here are explicit scalar quadratures. Denote by $H(t)=K_d(1,t)$, equivalently the integral average of $\sqrt{1+t^2-2t z}$ against density proportional to $(1-z^2)^{(d-3)/2}$ on [-1,1]. Put
$$
A(x)=\int_x^1 t^{d-1}H(t)\,dt,\qquad
B(x)=x^{d+1}\int_x^1 t^{-d-2}H(t)\,dt .
$$
Then $U_x(1)-U_x(x)=d[A(x)-B(x)]/(1-x^d)$ and
$$
M_x=\frac{2d^2}{(2d+1)(1-x^d)^2}[A(x)-x^d B(x)].
$$
For the latter, order the two radii $r\ge s$, substitute $t=s/r$, then integrate $r$ from $x/t$ to 1. The kernel H is real analytic on (0,1) (bounded-away-from-zero distance integrand in local complex neighborhoods), and the integrals with fixed upper endpoint 1 are analytic in their moving lower limit on (0,1). Also $q_d(x)\to \kappa_d^2/2<1$ as $x\to1$: $\partial_r K_d(r,s)$ converges as $(r,s)\to(1,1)$ by dominated convergence (its angular integrand has absolute value $\le 1$ and is continuous except the probability-zero exact coincident direction), and homogeneity and symmetry give $\partial_r K_d(1,1)=\kappa_d/2$, i.e. derivative in $r^2$ equal to $\kappa_d/4$.

For $d\ge 5$, the dimension test below shows the ball is not a minimizer and $q_d(0)>1$. Thus $Z_d=\{x\in(0,1):q_d(x)=1\}$ is nonempty and finite: its endpoints are excluded by these strict limits and zeros of a non-identically-zero real analytic function are isolated. Therefore the exact sharp constant in $F\ge C_d |\Omega|^{2/d}$ is
$$
C_d=\omega_d^{-2/d}\min_{x\in Z_d} \frac{2I_x-M_x^2}{(1-x^d)^{2/d}}  \qquad (d\ge5).
$$
All minimizing domains are precisely translates of the stated volume-rescaled annuli for the $x$'s in this finite set achieving the least listed value. This is a finite scalar specification via explicit one-variable functions, not an infinite-dimensional variational characterization. It does not assert uniqueness of the positive ratio in all dimensions. In odd d, H is an explicit polynomial in $t^2$ (from the hypergeometric expression, or integrating the angular polynomial $(1-z^2)^{(d-3)/2}$), so all candidate ratios and constants are algebraically specified apart from the volume factor. In $d\le 4$ the sole extremizer is the ball; the same formula at $x=0$ applies, i.e. $C_d=\omega_d^{-2/d}(2d/(d+2)-M_d^2)$ with $M_d$ below. Since a spherical shell with positive inner radius is not even equal a.e. to a convex set, the convexity question is answered negatively already in d=5.

## Excluding the ball in every $d\ge 5$, exact dimension test

For the unit ball the mean distance is
$$
M_d = \frac{2^{d+1}d}{d+1}\frac{\Gamma(d/2+1)^2}{\sqrt\pi\,\Gamma(d+3/2)}.
$$
To verify this, the intersection volume of unit balls with centers distance r is $2\omega_{d-1}\int_{r/2}^1(1-t^2)^{(d-1)/2}dt$; multiply by $d\omega_d r^d/\omega_d^2$ and integrate $r\in[0,2]$, then swap the integrals and use the beta integral. The potential difference from center to boundary is
$$
T_d=U_B(1)-U_B(0)=(1+1/(2d))M_d-\frac{d}{d+1}.
$$
The center value is $d/(d+1)$. For the boundary value, the mean distance for a uniform ball of radius $R$ is $RM_d$. Differentiating at $R=1$ with respect to the radius, using radial volume growth and the normalization factor, gives $M_d=2d(U_B(1)-M_d)$.

The first-variation potential at radius 0 exceeds that at radius 1 iff $2M_dT_d>1$. When so, remove a sufficiently small inner ball and add an equal-volume outside collar: first variation strictly decreases the variance. Equivalently its derivative with respect to removed volume, parameterized by $t=a^d$, at t=0 is $2-4M_d T_d<0$.

Let $m_d=(d+1)M_d/d$. From the gamma expression,
$$
\frac{m_{d+2}}{m_d}=\frac{(2d+4)^2}{(2d+4)^2-1}>1,\qquad
2M_dT_d = Q(d,m_d),\quad Q(d,m)=\frac{d(2d+1)m^2-2d^2m}{(d+1)^2}.
$$
For $d\ge3,m\ge4/3$, $Q$ strictly increases in d and m: derivative in d is $m[(3d+1)m-4d]/(d+1)^3>0$; derivative in m is manifestly positive in this range. Now $M_3=36/35$, $M_4=16384/(4725\pi)$, $M_5=800/693$, $M_6=16384\cdot1080/(4725\cdot1001\pi)$. These give $m_3,m_4>4/3$, and $Q(5,m_5)>1$, $Q(6,m_6)>1$ (the last already from $\pi<22/7$). Hence $2M_dT_d>1$ for every $d\ge 5$.

## Global ball optimality for $d\le 4$ (local first variation alone does not suffice)

A reusable bound: for any centered competitor $f$ under the cap put $p=I(f)-I_B\ge0$, $\delta=M(f)-M_d$. Conditional negative definiteness implies $\delta\le 2\int U_B (f-f_B)$. In $d\ge 3$, concavity of $U_B(\sqrt u)$ puts its graph above the secant line on $0\le u\le 1$ and below its extension on $u\ge 1$. Since $f-f_B\le 0$ inside the unit ball and $\ge 0$ outside, this gives
$$
\delta \le 2T_d p.
$$
If $\delta\le0$, directly $F(f)-F_B\ge2p$. Otherwise
$$
F(f)-F_B =2p-\delta(M(f)+M_d).
$$
A strict positive lower bound for p>0 therefore suffices. At $p=0$, the mass swap argument for I is strict unless $f=f_B$ a.e.

**d=1.** From the quantile bound $F\ge(2/3)I$. The interval uniquely minimizes I and its quantile linear in t attains equality in Cauchy–Schwarz.

**d=2.** We have $M^2\le(\pi^2/6)I$ as established above. For $F\le F_B=1-M_2^2$, $M_2=128/(45\pi)>0.9$, this gives $M^2\le (1-M_2^2)(\pi^2/6)/(2-\pi^2/6)<.95<1$, using $\pi^2<10$. Also $M_2<1$. Here $\Delta U_B=|\cdot|^{-1}*f_B$ is radial decreasing (layer cake of intersecting balls), maximized at the origin with value 2. The radial ODE thus gives $dU_B(\sqrt u)/du\le1/2$ for all u>0. Using the tangent-line slope 1/2 on both sides of u=1 (integral of the derivative), the same sign argument proves $\delta\le p$ instead. Hence $F(f)>F_B$ if $p>0$, since $M+M_2<2$.

**d=3.** $\kappa_3=4/3$, $M_3=36/35$, $T_3=9/20$. For radial $f$ with $F\le F_B$ the coercivity bound gives $I<.64$ and $M<1.067$. Thus $2T_3(M_3+M)<.9(1.029+1.067)<2$, proving strictness.

**d=4.** A minimizer is an annulus by the annulus classification, so it suffices to exclude a non-ball annular minimizer. $\kappa_4=64/(15\pi)$ by the sphere angular integral. The same coercivity bound and explicit $M_4,T_4$ show that if $F\le F_B$, then $I<.741$, $M<1.170$, $M_4<1.104$, $2T_4<.884$. These follow already from $3.14159<\pi<3.14160$: e.g. $M_4>1.1037$, $\kappa_4<1.35813$, $I\le(4/3-M_4^2)/(2-\kappa_4^2)<.741$. If $p\le .06$, then $2T_4(M+M_4)\le .884(2\cdot1.104+.884\cdot .06)<2$.

For the remaining $p>.06$, improve the supporting line strictly inside the ball. In d=4 the radial potential $U=U_B$ satisfies (distributionally, hence by the radial identities in the interior)
$$
\Delta^2 U=-3 J,\qquad J(r)= (|\cdot|^{-3}*f_B)(r).
$$
Indeed in dimension 4 the distributional identity $\Delta|\cdot|^{-1}=-|\cdot|^{-3}$ has no atom: its flux at radius $\varepsilon$ is $O(\varepsilon)$. The locally integrable $J$ is continuous, and by layer cake radial nonincreasing. At r=1, polar coordinates centered at the boundary evaluation point yield $J(1)=2\omega_3/\omega_4=16/(3\pi)>5/3$: radial integration cancels the r^3 Jacobian and integrates the segment up to $2\cos\theta$ on the inward hemisphere. Thus for $L=\Delta U$, $L'(r)=-3r^{-3}\int_0^r t^3J(t)dt\le-5r/4$ on (0,1), and radial integration once more gives, for $u=r^2$,
$$
\frac{d^2}{du^2} U(\sqrt u)=\frac{1}{4r}\int_0^1 t^4 L'(rt)\,dt\le-\frac5{96}.
$$
The possible homogeneous radial singular term is absent (both smoothed potentials are finite and continuous at 0; equivalently integrate their distributional equations). By comparison with the chord, for $0\le u\le 1$,
$$
U(\sqrt u)\ge U(0)+T_4 u+\frac5{192}u(1-u).
$$
A competitor annulus removes the ball of radius a and adds an equal-volume collar $1<r<b$, $b^4=1+a^4$. Here $a^2\le I<.741$, $b^2<1.25$, and $p\le a^4 b^2$, so $p>.06$ forces $a^2>\sqrt{.048}>.219$ and $a^4/p>.8$. On the removed ball the average of $u(1-u)$ equals $2a^2/3-a^4/2>.12$ throughout $.219\le a^2\le .741$ (concave quadratic, verify endpoints). The same signed integration as above, using the strengthened inner chord, now gives
$$
\delta\le .884p -2(5/192)(.12)(.8)p = .879p .
$$
Consequently $\delta(M+M_4)\le .879(1.170+1.104)p<2p$, ruling out $p>0$. All decimals here are exact rationals.

## Exact uniqueness in dimension five

In dimension 5, $H(t)=1+(2/5)t^2-(1/35)t^4$, checked by integrating the density proportional to $1-z^2$ or via the terminating hypergeometric expression. With $A,B$ as above, the numerator of $q_5(x)-1$ has the sign of
$$
4\cdot 5^3(A-x^5B)(A-B)-11(1-x^5)^3(1-x^2).
$$
Clear positive denominators, remove factor $(1-x)^4$, substitute $x=y/(1+y)$, and multiply by $(1+y)^{16}$. Up to a positive factor the ascending coefficients are
\[
\begin{gathered} 341,\ 6820,\ 58049,\ 267402,\ 627972,\ -131940,\\ -6919320,\ -29125545,\ -74163375,\ -133905915,\ -179507790,\\ -180641340,\ -135235980,\ -73235745,\ -27153225,\ -6179085,\ -650430. \end{gathered}
\]
There is exactly one sign change; Descartes' rule plus existence gives exactly one root in (0,1). These coefficients were computed by integer arithmetic from the displayed formula; they can be checked by elementary expansion only. Thus dimension 5 has a unique nonconvex optimum up to translation/scaling.

For the d=5 exact root, numerical readout (only for orientation): $a/b\approx 0.2293197771$, $a\approx 0.2293488738$ and $b\approx 1.0001268828$ at unit-ball volume. The minimum variance is about 0.09592663736 versus 0.09592940329 for the ball at the same volume. The strict gap follows from the analytic variation, not numerical rounding.

For any dimension there is also a direct certified approximation strategy without finding all scalar stationary roots. In fixed-volume variable $t=a^d$, all optimizers satisfy $t\le [F(f_B)/(2-\kappa_d^2)]^{d/2}$ by coercivity, an explicit finite number, and the scalar integrals have computable uniform moduli of continuity there. Minimize over finer grids with rigorous continuity errors. The finite root formula itself is the exact characterization; uniqueness of the minimizer within this finite list is proved here in dimension five; no uniqueness assertion is made in every dimension.


## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. Stefan Steinerberger, *Some Open Problems*, June 10, 2024 revision, §29, p. 32, [archived copy](https://pdfcoffee.com/open-problems-pdf-free.html).
2. Stefan Steinerberger, *Some Open Problems*, §28, p. 30, [revision of March 31, 2026](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30). The variance and convexity questions are posed here; the author’s June 2024 version already posed them.
3. Göran Björck, *Distributions of positive mass, which maximize a certain generalized energy integral*, Arkiv för Matematik 3 (1956), 255–269. [Journal article](https://doi.org/10.1007/BF02589412).
4. Gilles Bonnet, Anna Gusakova, Christoph Thäle and Dmitry Zaporozhets, *Sharp inequalities for the mean distance of random points in convex bodies*, Advances in Mathematics 386 (2021), 107813. [Preprint](https://arxiv.org/abs/2010.03351). This concerns the mean, not the variance.
