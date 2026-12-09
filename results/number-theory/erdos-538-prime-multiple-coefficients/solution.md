## Abstract

Let \(M_r(N)\) be the largest reciprocal mass of a set \(A\subseteq[1,N]\) for which every integer has at most \(r\) representations \(pa\) with \(p\) prime and \(a\in A\). We give explicit leading lower bounds proportional to \(r\) on the known scale \(\log N/\log\log N\). For \(r=2\) the coefficient is at least \(1/[e(1+\sqrt2)]\), and for \(r=3\) it is at least \(1/e\). The optimal constants are not determined.

## Main result

For every fixed integer \(r\ge2\), let
\[
 C_r=\frac{\lfloor r/3\rfloor}{e}+
 \frac{\mathbf1_{r\equiv2\ (\mathrm{mod}\ 3)}}{e(1+\sqrt2)}.
\]
Then
\[
 C_r\le \liminf_{N\to\infty}\frac{M_r(N)\log\log N}{\log N}
 \le \limsup_{N\to\infty}\frac{M_r(N)\log\log N}{\log N}\le r .
\]
Erdős [1, p. 124, (4.5)] gave the upper order in 1973. Snyder [2] gave a matching lower order for fixed \(r\) using an isotropic-line construction, and obtained a density at least \(1/(64k)\) in the underlying finite uniform families. The proof below retains this method for quadratic forms, computes its leading coefficient, and uses cubic forms to obtain the stronger cap-three coefficient.

## Relations on a finite palette

Fix \(d\in\{2,3\}\). On a palette of \(m\) vertices give each vertex independent uniform labels \((v_i,c_i)\in\mathbb F_q^{k-1}\times\mathbb F_q\), with prime \(q>d\). A \(k\)-set is favorable if its matrix of vectors has rank \(k-1\), its one-dimensional kernel has a generator \(\lambda\) with no zero coordinate, and \(\sum_i c_i\lambda_i^d=0\). It is safe if no external palette vertex extends it to a \((k+1)\)-set on whose kernel the diagonal form vanishes identically as a polynomial. For \(d=2\) discard favorable sets with all \(c_i=0\).

Keep the favorable safe sets. If some \((k+1)\)-set has any retained facet, its kernel is two-dimensional. Every retained facet gives a projective zero of the degree-\(d\) binary form on this plane. Different facets give different zeros, since the unique zero coordinate of an extended generator identifies the deleted vertex. Safety makes the form nonzero, so there are at most \(d\) such facets.

The favorable probability before the quadratic discard is exactly
\[
 \frac1q(1-1/q)^{k-1}\prod_{j=1}^{k-1}(1-q^{-j}).
\]
Indeed, the first \(k-1\) columns must form a basis, the last column must have every basis coordinate nonzero, and one independent scalar equation is imposed on the coefficients. The quadratic discard multiplies this expression by \(1-q^{-(k-1)}\).

Given the child matrix, draw \(\mu\) uniformly on \(\mathbb F_q^k\) and take the new column to be the negative of the child matrix applied to \(\mu\). This gives the required uniform outside column; changing \(\mu\) by a multiple of \(\lambda\) only changes the kernel basis. The binary form in the basis \((\lambda,0),(\mu,1)\) is
\[
 \sum_{i=1}^k c_i(\lambda_i X+\mu_i Y)^d+c_{\mathrm{new}}Y^d.
\]
For \(d=2\) the mixed coefficient vanishes with probability \(1/q\) for each fixed favorable child with nonzero \(c\), and the last coefficient fixes \(c_{\mathrm{new}}\) uniquely. Thus the exact safe probability conditional on this child is \((1-q^{-2})^{m-k}\).

For \(d=3\), put \(x_i=\mu_i/\lambda_i\); these are independent uniform field elements. If at least three distinct values occur, the coefficient equations for \(X^3,X^2Y,XY^2\) are independent by the Vandermonde determinant. The coefficient vector is uniform subject to the first equation, so the mixed equations cost \(q^{-2}\); the final one costs \(q^{-1}\) independently. The chance of fewer than three distinct \(x_i\) is at most \(q^2(2/q)^k\). A union bound over outside vertices therefore loses at most \((m-k)[q^{-3}+q^2(2/q)^k]\) of the favorable probability.

## Transfer to all integers and constants

Color each vertex of an arbitrary finite ground set independently by the palette. Keep only rainbow \(k\)-sets with retained color image. A nonrainbow \((k+1)\)-set has at most two rainbow facets: it must have exactly one repeated pair, and one of that pair must be removed. Thus the cap is preserved. The additional retention factor for each set is \((m)_k/m^k\).

For the quadratic case write \(q/k\to c>0\) and \(m/k^2\to s>0\). The retention probability multiplied by \(k\) tends to
\[
 c^{-1}\exp[-1/(2s)-1/c-s/c^2].
\]
The optimum is attained at \(s=c/\sqrt2\), \(c=1+\sqrt2\), giving \(1/[e(1+\sqrt2)]\). For the cubic case choose \(q\sim k\) and \(m=\lfloor k^{5/2}\rfloor\). Rainbow and safety losses tend to zero; the retention probability is \((1/e+o(1))/k\). The prime choices follow from the prime number theorem.

Write \(\Omega(n)\) for the number of prime factors with multiplicity. Encode every integer \(a\) by
\[
 T(a)=\{(p,j):p\text{ prime},\ 1\le j\le v_p(a)\}.
\]
For each distinct prime divisor \(p\mid m\), \(T(m/p)\) is a different facet of \(T(m)\), obtained by deleting \((p,v_p(m))\). This transfers the cap to every integer, without a squarefree restriction. Separate \(\Omega\)-layers can be united since all representations of a given \(m\) come from one layer. In each layer take the union of \(\lfloor r/3\rfloor\) independent cubic selections, and one additional quadratic selection if \(r\equiv2\pmod3\). Its cap is at most \(r\) and each member of the layer is selected with probability \((C_r+o(1))/k\).

For every fixed \(\varepsilon>0\), the integers with \(\Omega(a)=(1+O(\varepsilon))\log\log N\), within relative error \(\varepsilon\), carry \((1-o(1))\log N\) reciprocal mass. To see this, apply the Hardy–Ramanujan normal order [3] and partial summation on \([N^\delta,N]\) for fixed \(\delta>0\). Uniformly there \(\log\log x=\log\log N+O_\delta(1)\); the mass of the exceptional set is \(o(\log N)\) on that interval, while \([1,N^\delta]\) costs at most \(\delta\log N+O(1)\). Let \(\delta\downarrow0\). Averaging the selected reciprocal mass and then letting \(\varepsilon\downarrow0\) proves the lower bound.

For the upper bound use Erdős's weighted incidence count with primes only up to \(Y=N^{1/\log\log N}\):
\[
 M_r(N)\sum_{p\le Y}p^{-1}\le r\sum_{m\le NY}m^{-1}.
\]
Mertens's prime reciprocal estimate [4] and \(\log(NY)\sim\log N\) give the stated leading upper coefficient.

## References

1. P. Erdős, *Problems and results on combinatorial number theory*, in *A Survey of Combinatorial Theory*, North-Holland, 1973, pp. 117–138, [p. 124, equation (4.5)](https://erdosproblems.ai/wiki/library/additive_combinatorics/erdos_1973_problems_results_combinatorial_number_theory/inequality_4_5).
2. C. Snyder, [*Erdős Problem #538: the matching-order bound*](https://www.starfleetmath.com/), 2026. See also the [matching-order Lean statement](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-538/Research/FinalMatchingOrder.lean).
3. G. H. Hardy and S. Ramanujan, [*The normal number of prime factors of a number n*](https://doi.org/10.1093/qmath/os-48.1.76), Quart. J. Math. **48** (1917), 76–92.
4. F. Mertens, [*Ein Beitrag zur analytischen Zahlentheorie*](https://doi.org/10.1515/crll.1874.78.46), J. Reine Angew. Math. **78** (1874), 46–62.

## AI Usage

This note is part of OpenSmallProblems. OpenAI's Dot developed the coefficient estimates and drafted the proof. Alexey Kravatskiy directs the project and curates the results.
