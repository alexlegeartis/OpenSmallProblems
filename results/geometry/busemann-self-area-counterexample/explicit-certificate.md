# One explicit rational-radial counterexample to the Busemann self-area minimum guess

This interval certificate fixes an explicit parameter and upper bound. The main analytic proof does not need computation.

Take the centered radial body with
$$
r(z)=1-\frac1{25}P_6(z)=\frac{405-105z^2+315z^4-231z^6}{400},\quad z=\theta_3.
$$
Its Busemann/Hausdorff unit-sphere area is less than \((9997/10000)\,4\pi<12.563\). The first comparison is exact and independent of a decimal approximation to π; the second follows from π<355/113 (or standard decimal bounds).

## Convexity and integration

For a zonal function p(z), the two spherical Hessian eigenvalues are (1−z²)p''−zp' and −zp' (endpoint formulas by continuity). For p=1/r, multiplying \(pI+\nabla^2p\) by \(r^3\) gives positive-definiteness precisely when both quantities below are positive:
$$
T=r^2+r z r',\qquad M=r^2+2(1-z^2)(r')^2-r[(1-z^2)r''-z r'].
$$
The checker certifies r,T,M>0 on [0,1], and all are even. Thus p is a smooth strongly convex support function and its polar is the desired smooth even radial body.

Let G=(1−z²)(r')², U=r²+G and W=(1−z²)(r+zr')². The outward unit normal at z has third component
$$
\xi=\frac{rz-(1-z^2)r'}{\sqrt U},\qquad 1-\xi^2=W/U.
$$
If r(z)²=Σ a_j z^(2j), the normalized Funk section factor at that normal is
$$
D(z)=\sum_{j=0}^6 a_j\frac{\binom{2j}{j}}{4^j}\left(\frac{W}{U}\right)^j>0;
$$
this follows by parametrizing the equator as coordinate \(\sqrt{1-\xi^2}\cos\phi\) from 0 to 2π and using the standard even cosine moments. The radial area element is r√U times spherical area. Since \((r^2+G/2)^2\ge r^2U\), symmetry and the spherical measure 2πdz give
$$
\frac{\operatorname{Area}_{Bus}(\partial K)}{4\pi}
=\int_0^1\frac{r\sqrt U}{D}\,dz
\le \int_0^1\frac{r^2+G/2}{D}\,dz .
$$

## Finite certificate

The companion [`verify-explicit.cjs`](verify-explicit.cjs) uses integer intervals of denominator 2^50, rounding both endpoints outward for multiplication and reciprocation. It divides [0,1] into 1024 equal intervals and checks the displayed curvature and positivity conditions on each entire interval, not just at sample points. It simultaneously evaluates the rational upper integrand, representing its value and first derivative and half of its second derivative by truncated formal jet arithmetic. All Taylor coefficients are enclosed exactly. If F is the upper integrand, on each interval of length h with center z_c, the midpoint upper bound is
$$
\int F\le h F(z_c)+\frac{h^3}{12}\sup |F''/2|.
$$
Summing the exact rational bounds gives
$$
\frac{\operatorname{Area}_{Bus}(\partial K)}{4\pi}
\le\frac{14502439444576617421323423}{14507109835375550096474112}
<\frac{9997}{10000}.
$$
The remainders are rigorous by Taylor with bounded second derivative plus cancellation of the linear term. Run the checker with `node verify-explicit.cjs`. The published target is Martini–Mustafaev (2012), Conjecture 9, together with the clearly phrased earlier 2004 survey guess; this does not determine the true minimum in dimension 3.
