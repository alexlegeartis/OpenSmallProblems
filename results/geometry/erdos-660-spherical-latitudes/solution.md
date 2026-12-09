## Abstract

Let \(n\) points on a sphere consist of regular polygons on \(r\) distinct latitudes and up to two poles. They determine at least \((n-\#\mathrm{poles}-r)/2-44\binom r2\) distances, with no restrictions on polygon orders or phases. For a common order \(m\) with no prime factor below seven, rational heights and radii, and phases in the \(2m\)-th roots of unity, we obtain at least \(g(m-1)/2\) distances, where \(g\ge r\) counts distinct pairs of offset and amplitude. In this arithmetic case there is no restriction on the number of latitudes. These are special cases of the distinct-distance problem for convex polyhedra recorded as Erdős problem 660 [1].

## Arbitrary orders and phases

Scale to the unit sphere. The polygon on latitude \(z_i\) has radius \(R_i=\sqrt{1-z_i^2}>0\), order \(m_i\ge3\), and phase \(\theta_i\). Each point is an exposed vertex of the convex hull. Ignore the poles in the lower bound. Squared distances from rings \(i,j\) are values of
\[
 C_{ij}-A_{ij}(\eta X+\eta^{-1}X^{-1}),\qquad
 (C_{ij},A_{ij})=(2-2z_i z_j,R_iR_j),\quad
 \eta=e^{\mathrm i(\theta_i-\theta_j)}.
\]
Here \(X\) ranges over the \(\operatorname{lcm}(m_i,m_j)\)-th roots of unity. The within-ring list omits \(X=1\) and has \(\lfloor m_i/2\rfloor\) values. A cross-ring list has at least \(\lceil\operatorname{lcm}(m_i,m_j)/2\rceil\) values, since each cosine has at most two preimages on a circle.

**Overlap bound.** Lists with different \((C,A)\) share at most 44 values. Setting their displayed Laurent expressions equal gives a curve in \(X,Y\) with Newton polygon a diamond of area two. By Beukers and Smyth [2, §4.1], it has at most 44 root-of-unity points unless it contains a component parametrized by \(X=u t^s,\ Y=v t^q\), with \(u,v\) roots of unity and \(s,q\) not both zero. In such a component the largest exponent of \(t\) cannot cancel unless \(|s|=|q|>0\). Then cancellation at that power requires equal amplitudes, by taking absolute values of the coefficients, and the constant term requires equal offsets. This would give the same \((C,A)\). Distinct common values correspond to distinct torsion points by choosing one representative from each list.

Every radius occurs at most twice. For each radius retain one within-ring list, choosing the larger order, and if the radius occurs twice also retain the cross-ring list. The latter has the same amplitude but a larger offset. Different radius groups have different amplitudes. The \(r\) retained lists have total size at least \((n-\#\mathrm{poles}-r)/2\). Subtracting at most 44 for each pair proves the first bound. It gives the conjectured \((1-o(1))n/2\) lower bound whenever \(r=o(\sqrt n)\).

## Equal orders and sparse cyclotomic relations

On the sphere the pair \((C,A)\) recovers \(z_i z_j=(2-C)/2\) and \(z_i^2+z_j^2=1+(z_i z_j)^2-A^2\). Let \(a\) count distinct positive absolute heights, \(u\) count those present with only one sign, and \(e\in\{0,1\}\) indicate the equator. Then
\[
g=r+2\binom a2-\binom u2+ea.
\]
An absolute height gives one within-ring pair and one additional pair if both signs occur. Two distinct positive absolute heights give two offsets unless both heights occur with only one sign. An equator–nonequator pair gives one offset.

Suppose the common order \(m\) has least prime factor at least seven, all offsets and amplitudes are rational, and the phases lie in \(\mu_{2m}\). Fewer than seven distinct \(m\)-th roots are linearly independent over \(\mathbb Q\). To see this, split \(m=p^j d\) with \((p,d)=1\), and group a putative relation by powers of a primitive \(p^j\)-th root. Its minimal polynomial over \(\mathbb Q(\zeta_d)\) remains
\[
 \Phi_{p^j}(X)=1+X^{p^{j-1}}+\cdots+X^{(p-1)p^{j-1}},
\]
by the cyclotomic degree formula and multiplicativity of \(\varphi\). A nonzero multiple of degree below \(p^j\) has at least \(p\) terms, because the quotient has degree below \(p^{j-1}\). Thus all grouped coefficients vanish, and induction over the prime factors shows that the initial coefficients vanish separately.

Since \(m\) is odd, each cosine list is a fixed sign times \(\zeta_m^j+\zeta_m^{-j}\) for \(j\bmod m\). For \(j\ne0\) the resulting squared distance is irrational. Equating two such distances uses at most five distinct powers. Independence forces the same index pair \(\{j,-j\}\), the same signed amplitude, and the same offset. Thus each of the \(g\) distinct pairs contributes \((m-1)/2\) disjoint irrational values. Without the arithmetic assumptions, for equal orders each of any \(g'\) distinct lists still contributes at least \(\lfloor m/2\rfloor\), with at most \(44\binom{g'}2\) lost in overlaps. Taking \(g'\) a small constant times \(\min(g,m)\) gives \(D/n\to\infty\) when \(r\to\infty\) and \(r=o(m)\).

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot develops and checks proofs and drafts notes. Alexey Kravatskiy directs the project and curates the results.

## References

[1] T. F. Bloom, [Erdős Problem 660](https://www.erdosproblems.com/660), *Erdős Problems*, accessed 9 December 2026.

[2] F. Beukers and C. J. Smyth, [Cyclotomic points on curves](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf), in *Number Theory for the Millennium, I*, A K Peters, 2002, 67–85.
