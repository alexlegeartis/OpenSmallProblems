## Question

Is the Busemann area of a normed unit sphere at least \(n\kappa_n\), the area of the Euclidean sphere, for every \(n\ge3\)? This is the proposed lower bound in Álvarez Paiva–Thompson (2004, §6.2) and [Martini–Mustafaev (2012), Conjecture 9](https://www.impan.pl/shop/en/publication/transaction/download/product/87738#page=8).

## Answer

No. In \(\mathbb R^3\), take the norm whose unit ball \(K_t\) has radial function
\[
\rho_t(u)=1+tP_6(u_3),\qquad
P_6(z)=\frac{231z^6-315z^4+105z^2-5}{16}.
\]
For sufficiently small nonzero \(t\), this is a smooth strictly convex origin-symmetric ball, and its Busemann area is
\[
\mathcal A(K_t)=4\pi-\frac{231\pi}{208}t^2+O(t^3)<4\pi .
\]
The explicit parameter \(t=-1/25\) has \(\mathcal A(K_t)<(9997/10000)\,4\pi\), as checked in the [exact interval certificate](explicit-certificate.md).

In contrast, in dimensions \(n\ge4\) the Euclidean ball is a strict local minimizer in Banach–Mazur distance, with equality only for ellipsoids. The global minimum in those dimensions is not determined here.

## Proof

For a unit ball \(K\), the Busemann surface element at Euclidean unit normal \(v\) is Euclidean surface area multiplied by \(\kappa_{n-1}/\operatorname{vol}_{n-1}(K\cap v^\perp)\). Here \(\kappa_j\) is the Euclidean unit-ball volume in dimension \(j\). In particular the norm used to measure the surface changes when \(K\) changes.

Let \(m=n-1\), \(\mathcal F\) be normalized equatorial averaging on \(\mathbb S^m\), and write the radial function as \(\rho=1+f\). The Euclidean area factor of the radial graph is \(J=\rho^m\sqrt{1+|\nabla\log\rho|^2}\), with unit normal
\[
\nu(u)=\frac{u-\nabla\log\rho}{\sqrt{1+|\nabla\log\rho|^2}}.
\]
The central section volume is \(\kappa_m\,\mathcal F(\rho^m)(v)\). Expand \(J/(\mathcal F(\rho^m)\circ\nu)\) at \(f=0\). The linear term integrates to zero because \(\mathcal F\) preserves integrals, as does the second-order difference \(\binom m2(f^2-\mathcal F(f^2))\). The normal displacement contributes \(m\langle\nabla\mathcal Ff,\nabla f\rangle\). Thus the quadratic term in the total area is
\[
\mathcal Q(f)=\tfrac12\|\nabla f\|_2^2+m\langle\nabla\mathcal Ff,\nabla f\rangle
+m^2\bigl(\|\mathcal Ff\|_2^2-\langle f,\mathcal Ff\rangle\bigr).
\]

For degree \(\ell\) let \(L=\ell(\ell+m-1)\) be the eigenvalue of \(-\Delta\) and \(\lambda\) be the eigenvalue of \(\mathcal F\). The coefficient of the harmonic's squared norm is
\[
c_\ell=L/2+m(L-m)\lambda+m^2\lambda^2.
\]
In dimension three \(\lambda_6=P_6(0)=-5/16\) and \(L_6=42\), so \(c_6=-231/64\). Integrating \(P_6^2\) on the Euclidean unit sphere gives \(4\pi/13\), yielding the stated coefficient for \(K_t\).

For even \(\ell=2k\), the eigenvalue is \((-1)^k(2k-1)!!/[m(m+2)\cdots(m+2k-2)]\). The coefficients of degrees zero and two vanish. In dimension three the coefficient for degree six is the only negative one: the remaining negative transform eigenvalues satisfy \(|2\lambda|<1/2\). For \(m\ge3\), every degree at least six satisfies \(|m\lambda|\le3/7\), so \(c_\ell\ge L/14\); degree four also has this bound. Removing degrees zero and two by a near-identity linear change of variables and controlling the remainder by \(O(\|f\|_{C^2}\|f\|_{H^1}^2)\) proves the local minimum in dimensions four and higher. To obtain the same conclusion without a smoothness assumption, interpolate the polar support function with that of the Euclidean ball. The Jacobian of the resulting angular normal map is bounded below by a constant times \((1-s)^m\). The Funk transform gains \((m-1)/2\) derivatives, giving integrable Taylor errors along this path and a remainder \(O(\sqrt{\|f\|_\infty}\|f\|_{H^1}^2)\) controlled only by uniform radial closeness and convexity. The [PDF proof](note.pdf) gives this estimate and the passage to nonsmooth bodies.

## AI Usage

OpenAI’s Dot identified the question in the literature, developed and checked the argument, and drafted the note. Alexey Kravatskiy directs OpenSmallProblems and curates its results.

## References

1. J. C. Álvarez Paiva and A. C. Thompson, [Volumes on normed and Finsler spaces](https://library.slmath.org/books/Book50/files/02AT.pdf#page=39), in *A Sampler of Riemann-Finsler Geometry*, MSRI Publications **50**, Cambridge University Press, 2004, 1–48.
2. H. Martini and Z. Mustafaev, [On unit balls and isoperimetrices in normed spaces](https://doi.org/10.4064/cm127-1-10), *Colloquium Mathematicum* **127** (2012), 133–142.
