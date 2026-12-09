## Abstract

Erdős asked how many planar points in general position guarantee a subset of \(k\) points whose triangles have pairwise distinct circumradii. The known upper bound is \(O(k^5/\log k)\). We show that Erdős's conjecture on unit circles through at least three points would improve this to \(o(k^5/\log k)\). The transfer uses the number of pairs of disjoint triangles of equal circumradius. It also shows that configurations on the known scale must have linearly many radii, each occurring for quadratically many triangles.

## 1. Result

Let \(P\) be a set of \(n\ge3\) planar points with no three collinear and no four concyclic. Write \(s(P)\) for the maximum size of a subset on which all triangle circumradii are distinct. Let \(E_6(P)\) count unordered pairs of vertex-disjoint triples with equal circumradius, and define
\[
 G(P)=\min\!\left\{n^{1/40},\frac{n^5}{1+E_6(P)}\right\}.
\]
There is an absolute \(c>0\) such that
\[
 s(P)\ge c\bigl(nG(P)\log n\bigr)^{1/5}.
 \tag{1}
\]
Erdős #827 [1] asks for the least \(n_k\) guaranteeing \(s(P)\ge k\). Martínez and Roldán-Pensado [2] proved \(n_k=O(k^9)\). The later sunflower theorem of Martínez-Sandoval, Raggi and Roldán-Pensado gives \(O(k^5/\log k)\) [3, Corollary 1(1)]. We retain its short-cycle deletion method but separate conflicts by size so that the six-vertex degree bound uses the actual disjoint-triple count.

Let \(U(P)\) be the largest multiplicity of any one radius. Since \(E_6(P)\le U(P)\binom n3/2\), the factor \(G(P)\) in (1) grows without bound whenever \(U(P)=o(n^2)\). In general position, each triple is on a different circle. Applying Erdős #104 [4] after rescaling each radius to one would therefore yield \(n_k=o(k^5/\log k)\). Indeed, for any fixed \(\varepsilon>0\), the right side of (1) exceeds \(k\) at \(n=\lfloor\varepsilon k^5/\log k\rfloor\) for all sufficiently large \(k\).

## 2. Conflict count and proof

For \(j=4,5,6\), let \(H_j\) consist of the \(j\)-element unions of distinct equal-radius triples. A fixed pair of points is on at most two circles of a given radius. Each circle contains at most one additional point of \(P\). Assign the vertices to the roles in the two triples and expose one vertex belonging to only one triple last. Its two partners and the other triple's radius are fixed, so it has at most two choices. This gives \(|H_j|=O(n^{j-1})\). In \(H_6\) every vertex belongs to only one of the two triples. Hence the number of edges containing any specified \(i\) vertices is \(O(n^{5-i})\) for \(1\le i\le5\). We also have \(|H_6|\le E_6(P)\).

Sample vertices independently with probability \(p=n^{-79/100}\). The expected sample size is \(m=n^{21/100}\). The expected numbers of retained edges of \(H_4\) and \(H_5\) are \(O(n^3p^4+n^4p^5)=o(m)\). In \(H_6\), pairs of distinct edges meeting in \(i\ge2\) have expected number \(O(n^{10-i}p^{12-i})=o(m)\) for each \(2\le i\le5\). A loose cycle of length \(\ell=3,4\) is counted by choosing its first edge in \(O(n^5)\) ways, each of the next \(\ell-2\) edges in \(O(n^4)\) ways and the last in \(O(n^3)\) ways. Such a cycle uses \(5\ell\) vertices. Thus the expected number of retained loose cycles is \(O(n^{4\ell}p^{5\ell})=O(n^{\ell/20})=o(m)\).

The expected number of retained six-edges is at most \(n^{26/100}/G(P)\). The binomial sample size is at least \(m/2\) with probability tending to one. Markov's inequality gives a sample with \(\Omega(m)\) vertices, \(o(m)\) forbidden small edges and short-cycle configurations, and \(O(n^{26/100}/G(P))\) six-edges. Delete a vertex from each forbidden configuration. The remaining six-uniform hypergraph is linear. Any Berge triangle in a linear hypergraph is loose. A Berge four-cycle with an intersection between nonconsecutive edges either gives a Berge triangle or violates linearity. Thus the remainder has no Berge cycles of length two, three or four.

Restrict further to at least half the remaining vertices by discarding vertices with degree more than twice the average. The maximum degree is bounded by \(D=C n^{1/20}/G(P)\) for a sufficiently large absolute \(C\). In particular \(\log D\asymp\log n\), by the cap in \(G\). The uncrowded hypergraph theorem of Ajtai, Komlós, Pintz, Spencer and Szemerédi [5] gives an independent set of size
\[
 \Omega\bigl(m(\log D/D)^{1/5}\bigr)
   =\Omega\bigl((nG(P)\log n)^{1/5}\bigr).
\]
It contains no edge of \(H_4,H_5,H_6\), proving (1).

## 3. Consequences

If \(s(P)\le K(n\log n)^{1/5}\) for fixed \(K\), then (1) forces \(E_6(P)\gg_K n^5\) for sufficiently large \(n\). Writing \(m_r\) for the multiplicity of radius \(r\), we have \(2E_6(P)\le\sum_r m_r^2\), \(\sum_r m_r=\binom n3\) and \(m_r=O(n^2)\). Radii with \(m_r<\delta n^2\) contribute at most \(\delta n^2\binom n3\) to the squared sum. Taking a sufficiently small \(\delta=\delta(K)>0\) shows that at least \(\Omega_K(n)\) radii have multiplicity \(\Omega_K(n^2)\).

For a polynomial saving in \(U(P)\), a simpler bound is useful. Sample with probability a sufficiently small constant times \(\min\{n^{-3/4},(n^2U(P))^{-1/5}\}\). The expected total number of retained conflicts is at most half the expected size, by the bounds on \(|H_4|,|H_5|\) and \(|H_6|\). Deleting one vertex per surviving conflict gives \(s(P)\gg\min\{n^{1/4},(n^3/U(P))^{1/5}\}\). A uniform bound of \(O(n^{7/4})\) on three-rich unit circles would therefore give \(n_k=O(k^4)\).

## AI Usage

OpenAI Dot developed the conflict-count refinement, checked the thinning argument, and drafted the note as part of OpenSmallProblems.

## References

1. P. Erdős, [Problem 827](https://www.erdosproblems.com/827), posed in 1975; see also *Some more problems on elementary geometry*, 1978, p. 52.
2. L. Martínez and E. Roldán-Pensado, Points defining triangles with distinct circumradii, *Acta Math. Hungar.* **145** (2015), 136--141. [DOI](https://doi.org/10.1007/s10474-014-0443-z).
3. L. Martínez-Sandoval, M. Raggi and E. Roldán-Pensado, A sunflower anti-Ramsey theorem and its applications, 2015. [arXiv:1505.05170](https://arxiv.org/abs/1505.05170).
4. P. Erdős, [Problem 104](https://www.erdosproblems.com/104), posed in 1975.
5. M. Ajtai, J. Komlós, J. Pintz, J. Spencer and E. Szemerédi, Extremal uncrowded hypergraphs, *J. Combin. Theory Ser. A* **32** (1982), 321--335. [Paper](https://www.cs.umd.edu/~gasarch/TOPICS/canramsey/AKPSS.pdf).
