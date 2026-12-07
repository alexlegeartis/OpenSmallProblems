---
title: "The classical Ewald conjecture implies Nill’s conjecture in dimensions three and four"
author: Alexey Kravatskiy
date: 7 December 2026
abstract: >-
  Assume that the classical Ewald conjecture holds for smooth reflexive polytopes in all dimensions. We prove that the symmetric lattice points of every smooth lattice polytope with the origin in its interior generate its lattice. In dimensions three and four they contain a lattice basis, proving the corresponding cases of Nill’s generalized conjecture conditionally. The new dimension-four step is a general convex-basis theorem, established by a quotient classification and exact computational certificates. The Lean material applies to the dimension-three argument.
geometry: margin=1in
fontsize: 11pt
colorlinks: true
---

# Dimension three and the integral-generation step

### Primary formulation and comparison

Ewald's original [1988 paper, Conjecture 2](https://doi.org/10.1007/BF02187895) is stated in dual coordinates: every dual of a smooth reflexive polytope can be carried by a unimodular map into the cube. Equivalently, the symmetric lattice points \(E(P)=M\cap P\cap(-P)\) contain an \(M\)-basis for every smooth reflexive \(P\), in arbitrary dimensions. See Crespo–Pelayo–Santos, [*Ewald's Conjecture and integer points in algebraic and symplectic toric geometry*, PLMS 132 (2026), e70144](https://doi.org/10.1112/plms.70144), Conjecture 1.2 and its dual-form footnote. Their Conjecture 1.5 records Nill's 2009 extension of the same **unimodular basis** claim to every smooth lattice polytope with the origin in its interior. They state that ordinary Ewald implies the real spanning property for general smooth P (not dimension by dimension); Section 7 proves dimension two and only partial results for higher dimension, Proposition 7.7 covering dimension three when the origin is at lattice height one from both facets of an edge.

**Theorem:** Assuming classical Ewald in arbitrary dimension, \(E(P)\) generates \(M\) as an abelian group for every smooth lattice \(P\) with \(0\in\operatorname{int}P\). Consequently all such \(P\) in dimension at most three have a unimodular basis in \(E(P)\), proving the entire dimension-three case of Nill's generalized conjecture conditionally.

**Lean scope.** The coordinate-model check proves the symmetric lattice projection and the basis-extraction argument in ranks one through three. The quotient and determinant model, convex closure and the existence of an outside representative are explicit inputs; the real-polytope bridge and classical Ewald remain in the mathematical statement.

### Part I: smooth reflexive lift, exact projection of symmetric lattice points

The lift below is the polytope form of Voskresenskii and Klyachko’s iterated elementary suspension (1984/1985, [Proposition 9](https://www.mathnet.ru/links/9f08e605f2538e06615e6a5fe8011317/im1445_eng.pdf#page=23)).

Let \(M=\mathbb Z^n\) and write the irredundant facet system in primitive outward coordinates as
\[
 P=\{x:\langle a_i,x\rangle\le c_i,\ i=1,\ldots,m\},\quad
 c_i\in\mathbb Z_{\ge1}.
\]
Set \(r_i=c_i-1\), \(R=\sum_i r_i\). Add \(r_i\) private variables \(y_{ij}\) for each facet. Set
\[
 Q=\{(x,y): y_{ij}\ge-1,\quad
  \langle a_i,x\rangle+\sum_{j=1}^{r_i}y_{ij}\le1\quad(1\le i\le m)\}
 \subset\mathbb R^{n+R}.
\]
Put \(t_{ij}=1+y_{ij}\). The projection onto \(x\) is exactly \(P\), and the fiber is \(\prod_i(c_i-\langle a_i,x\rangle)\Delta_{r_i}\), with \(\Delta_r=\operatorname{conv}(0,e_1,\ldots,e_r)\) and trivial zero-dimensional blocks allowed. Fibers bounded, \(Q\) bounded, and the origin meets every displayed inequality strictly in \((x,y)\)-coordinates.

A vertex of \(Q\) projects to a vertex \(v\) of \(P\): if \(x\) is in the relative interior of a positive-dimensional face, take distinct nearby \(x_\pm\) in that same face with midpoint \(x\) and preserve the barycentric coordinate weights of each \(t\)-simplex fiber; the fiber radii vary affinely in \(x\), so the proposed point is the midpoint of distinct lifts. A vertex above \(v\) is a product of fiber vertices. For each non-tight block at \(v\) its \(r_i\) active coordinate or sum rows form an integral basis of that fiber coordinate lattice (either the signed identity, or one coordinate row is replaced by the all-ones row). For each tight block, all \(r_i\) coordinate inequalities and the sum inequality are tight, the fiber is zero, and an integer row operation on the sum row leaves its primitive base normal \(a_i\). The \(n\) tight base normals form a unimodular basis by smoothness of \(P\). This gives exactly \(n+R\) tight rows with determinant \(\pm1\) at every vertex (including \(r_i=0\)), and all right sides are integral, hence \(Q\) is a smooth lattice polytope. Each actual facet comes from the displayed system and its normal is primitive, either a coordinate vector or a row containing \(+1\) fiber coefficients or the original primitive \(a_i\) for \(r_i=0\). Thus all facet distances from the origin equal one, so \(Q\) is reflexive (in particular no extra interior lattice point). No fan-refinement or genericity hypothesis on the \(c_i\) is required.

The projection \(\pi:\mathbb Z^{n+R}\to\mathbb Z^n\) is a surjection of lattices. Moreover
\[
 \pi(E(Q))=E(P).
\]
The forward containment follows from \(Q\) projecting to \(P\) and commutation with negation. Conversely if \(x\in E(P)\), then \(|a_i\cdot x|\le c_i=r_i+1\). The sum over a block of \(r_i\) integers each in \(\{-1,0,1\}\) can be any integer in \([-r_i,r_i]\). Choose it to bring \(|a_i\cdot x+\sum_j y_{ij}|\) down to at most one. Independently in each block this gives \((x,y)\in E(Q)\). (For lattice-generation implication only the forward containment was needed.) A classical Ewald basis of \(E(Q)\) projects to a set generating all of \(M\) over \(\mathbb Z\). In general it need not project to a subcollection of size \(n\) with determinant \(1\); lattice generation only certifies gcd of maximal minors equal to one.

### Part II: elementary rank-three convex basis lemma

**Lemma.** Let \(K=-K\) be a convex subset of a real vector space with lattice \(L\) of rank at most three, and suppose \(K\cap L\) generates \(L\). Then \(K\cap L\) contains a basis of \(L\).

Ranks one and two: choose independent vectors in \(K\cap L\) of minimal positive index \(D\) and let \(U\) be their sublattice. If there is a nonidentity coset in \(L/U\), choose a representative with coordinates in \([-1/2,1/2]\) in the chosen basis. The \(\ell_1\) sum in ranks at most two is at most one, so this representative lies in the centered crosspolytope on the chosen vectors, a subset of \(K\). It has a nonzero coordinate of absolute value at most \(1/2\), hence replacing that basis column yields a positive determinant strictly smaller than \(D\), contradiction.

Rank three: choose \(v_1,v_2,v_3\in K\cap L\) minimizing the positive index \(D\) of \(U=\sum \mathbb Z v_i\). Let \(H=L/U\) in \((\mathbb R/\mathbb Z)^3\) in these coordinates. Every nonzero \(h\in H\) has Lee sum \(\|h\|_{\mathrm{Lee}}=\sum_i \min_{m\in\mathbb Z}|h_i-m|>1\): a representative with sum at most one would belong to the same crosspolytope and swapping one nonzero coordinate would reduce the index. For each coordinate, the uniform average of its distance to the nearest integer is at most \(1/4\), since the projection of \(H\) is uniform on a cyclic subgroup of order \(m\) and the exact average is \(1/4\) for even \(m\), \((m^2-1)/(4m^2)\) for odd \(m\) (including zero for \(m=1\)). Hence the average Lee sum is at most \(3/4\), incompatible with strict \(>1\) for the \(D-1\) nonzero cosets if \(D\ge4\). If \(D=3\), every coordinate distance is \(0\) or \(1/3\), so the Lee sum cannot exceed one. The only remaining nontrivial possibility is \(D=2\), with its unique nonzero coset precisely \((1/2,1/2,1/2)\) modulo \(\mathbb Z^3\): any zero coordinate otherwise gives Lee sum at most one.

Since \(K\cap L\) generates \(L\), pick \(u\in(K\cap L)\setminus U\). Flip signs of the \(v_i\) so its coordinates \(a_i\) are positive half-integers, each at least \(1/2\). Write \(A=\max_i a_i\), \(\theta=1/(2A)\). The lattice vector \(w=(1/2,1/2,1/2)\) in these signed coordinates is a convex combination of \(\theta u\) and the unit crosspolytope with remaining weight \(1-\theta\): indeed all \(1/2-\theta a_i\ge0\) and their sum is
\[
 3/2-\theta\sum_i a_i\ \le\ 1-\theta
\]
because the two coordinates other than a maximum sum to at least one. This also covers \(\theta=1\) when all are \(1/2\). Thus \(w\in K\cap L\). Replacing any \(v_i\) by \(w\) gives index \(D/2=1\). This proves the lemma.

Apply the lemma with \(K=P\cap(-P)\) and Part I. This is a complete implication to the full \(n=3\) case, not just the origin-next-to-edge subcase. The assumption is Ewald for the generally higher-dimensional smooth reflexive \(Q\); dimension-three Ewald alone does not suffice.

### Lean replay

[Lean source and replay instructions](lean/README.md). The code uses a direct finite argument in place of the averaging proof: a short difference with a zero coordinate forces each quotient projection to be injective. A coset with first numerator one then rules out index greater than two, and the signed convex combination rules out index two. The replay also checks the integer lifting in every private facet block.

### References

1. G. Ewald, *On the classification of toric Fano varieties*, Discrete & Computational Geometry 3 (1988), 49–54. [DOI](https://doi.org/10.1007/BF02187895), Conjecture 2.
2. L. Crespo, Á. Pelayo, and F. Santos, *Ewald's Conjecture and integer points in algebraic and symplectic toric geometry*, Proceedings of the London Mathematical Society 132 (2026), e70144. [DOI](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/plms.70144); [arXiv:2310.10366](https://arxiv.org/abs/2310.10366) (2023).

3. V. E. Voskresenskii and A. A. Klyachko, *Toroidal Fano varieties and root systems*, Math. USSR-Izvestiya 24 (1985), 221–244. [DOI](https://doi.org/10.1070/IM1985v024n02ABEH001229). [Proposition 9](https://www.mathnet.ru/links/9f08e605f2538e06615e6a5fe8011317/im1445_eng.pdf#page=23).


# Dimension four

**Theorem 1 (unconditional).** Let \(L\) be a full lattice in a four-dimensional real vector space, and \(K=-K\) be convex. If \(K\cap L\) generates \(L\) as an abelian group, it contains a lattice basis.

**Theorem 2 (conditional).** Assume the classical Ewald conjecture for smooth reflexive polytopes in arbitrary dimension. Then for every smooth four-dimensional lattice polytope \(P\) with \(0\in\operatorname{int}P\), the set \(E(P)=P\cap(-P)\cap\mathbb Z^4\) contains a unimodular basis. In fact, only lattice generation of \(E(Q)\) for the single smooth reflexive suspension \(Q\) constructed below is needed. This is the full dimension-four case of Nill's generalized conjecture under the stated hypothesis; it does not prove the classical Ewald conjecture, and its hypothesis is not classical Ewald restricted to dimension four.

### 1. Minimum-index basis and quotient classification

Choose an independent four-tuple in \(K\cap L\) of least positive lattice index \(D\), and change real coordinates so that this tuple is the standard basis. Now \(L\supseteq\mathbb Z^4\), \(H=L/\mathbb Z^4\subset(\mathbb R/\mathbb Z)^4\) has order \(D\), and \(K\) contains \(C=\{x:\|x\|_1\le1\}\) by symmetry and convexity. If any \(w\in K\cap L\) has \(0<|w_i|<1\), replacing \(e_i\) by \(w\) gives smaller positive index \(D|w_i|\), a contradiction. Hence every nonzero \(h\in H\) has centered Lee weight \(\ell(h)=\sum_i\operatorname{dist}(h_i,\mathbb Z)>1\); a centered representative of weight at most 1 would be in \(C\) with a fractional nonzero coordinate. As a coarse check, Minkowski's first theorem gives \(D\le24\) from \(\operatorname{vol}(C)=2/3\), \(\det L=1/D\), and the absence of nonzero lattice points in the open crosspolytope.

A cyclic coordinate subgroup of size \(q\) has mean centered distance \(1/4\) if \(q\) is even and \((1-q^{-2})/4\) otherwise. Thus each coordinate kernel of \(H\) has size at most two: in its other three coordinates the total mean is at most \(3/4\), excluding size at least four since all its nonzero elements weigh strictly more than 1, and order three would have all weights at most 1. For odd prime \(p\), \(p\)-rank at least two would give an order-\(\ge p\) coordinate kernel on \(H[p]\), impossible. For \(p=2\), two distinct binary words of support at least three have XOR of support at most two. Hence each primary part has rank at most one and \(H\) is cyclic.

If \(D>1\) is odd, all coordinate projections are injective. The sum of the Lee weights over \(H\) is \(D-1/D\). Every nonzero term is at least \(1+1/D\) by quantization, so all are exactly \(1+1/D\). The existence of a smaller nontrivial order \(k\mid D\) would contradict that weight being a multiple of \(1/k\). Thus \(D=p\) is prime. On \(G=\mathbb F_p^\ast/\{\pm1\}\), let \(n(g)\) count the coordinates of a generator in class \(g\). The function \(\sum_g n(g)\operatorname{dist}(jg/p,\mathbb Z)\) on \(G\) is constant. All its distance-kernel Fourier coefficients at nontrivial characters are nonzero: for an even nontrivial \(\chi\), the Fourier series of the triangular distance and the Gauss sum give
\[
 -\frac{2}{\pi^2}\tau(\chi)\left(1-\frac{\overline\chi(2)}4\right)L(2,\overline\chi)\ne0.
\]
Indeed the distance series is \(1/4-(2/\pi^2)\sum_{k>0,\ k\ \mathrm{odd}}\cos(2\pi k x)/k^2\); the even character gives the same Gauss sum from both exponentials, the odd-k sum removes the factor at 2, and the Euler product at 2 is nonzero. Using the quotient \(G\) divides the coefficient by 2, immaterial. Therefore \(n\) is constant and \(|G|=(p-1)/2\) divides 4. This gives \(D=3\) with \((1,1,1,1)\) or \(D=5\) with \((1,1,2,2)\) as generator numerators, up to reflections and permutations.

If \(D\) is even, the involution has weight at least \(3/2\). The nonzero weights are multiples of \(1/D\) and exceed 1. Comparing the resulting total of at least \(D+1/2-2/D\) to the upper bound \(D\) from the coordinate means gives \(D\le4\). The index-two supports are three or four. At index four the involution must have support three (support four would make the sum exceed four), and the even generator coordinate is 2, not 0, since otherwise the generator would weigh \(3/4\). The complete list is
\[
 (D;H_{\rm gen})=(2;0111),(2;1111),(3;1111),(4;1112),(5;1122),
\]
where numerators are divided by \(D\).

This is not the Euclidean successive-minima problem. [Keller–Martinet–Schürmann (2012)](https://arxiv.org/abs/0904.3110) classify Minkowskian sublattices generated by representatives of Euclidean successive minima; see also [Minkowski bases, Korkin–Zolotarev bases and successive minima](https://arxiv.org/abs/2106.03183). Their Euclidean hypotheses do not immediately yield the arbitrary origin-symmetric convex \(K\) assertion here. Nor would real span suffice: \(C\cap(\mathbb Z^4+\tfrac12(1,1,1,1)\mathbb Z)\) spans \(\mathbb R^4\) but generates only \(\mathbb Z^4\).

### 2. Generator reduction and analytic cases

If \(H\ne0\), lattice generation gives a point \(u\in K\cap L\) in a unit generator class (automatic for prime indices; for index four the even classes alone generate a proper subgroup). It suffices to prove that \(\operatorname{conv}(C,u)\) contains a lattice point with a nonzero coordinate of modulus less than one. Reflect coordinates so \(u_i\ge0\); a nonintegral coordinate below one settles the matter directly. When a chosen half or fractional target \(r\) is prescribed in coordinate \(i\) of a coset of \(L/\mathbb Z^4\), choose nearest coset representatives in the other coordinates. At \(0\le t<1\), membership in the hull follows exactly if
\[
 t+|r-tu_i|+\sum_{j\ne i}\operatorname{dist}(tu_j,h_j+\mathbb Z)\le1.
\tag{1}
\]
This is the inequality \(\|w-tu\|_1\le1-t\), with no openness or rounding convention restriction.

**Index four.** Match the half-coordinate \(b\) at \(t=1/(2b)\) in both odd cosets. Their other target coordinates are antipodal quarter-residues, so their averaged tail cost is \(3/4\). If \(b\ge2\) this suffices. If \(b=3/2\), at time \(1/3\) both tail sums are multiples of \(1/6\) (subtracting a target \(\pm1/4\) from a quarter-odd frequency divided by 3 gives an even twelfth), and add to \(3/2\). One is at most \(2/3\), so (1) still holds.

**Four half-residues.** Write the minimum half frequency \(a=A/2\), \(A\) odd. For \(A\ge21\), take \(t=s/a\) with \(s\) the sum of two independent uniforms on \([0,1/2]\). Time and anchor have means \(1/A\) and \(1/6\). At relative frequency \(\beta\ge1\), the positive cosine multiplier of the triangular kernel is \(2\cos x(1-\cos x)/x^2\le1/(2x^2)\), \(x=\pi k\beta\). The half-distance Fourier series gives tail means at most \(1/4+1/(96\beta^2)\), since \(\sum_{k>0,\mathrm{odd}}k^{-4}=\pi^4/96\). Thus the total mean is at most \(91/96+1/21<1\).

**Three half-residues.** Write \(u=(a,b,c,B)\) with \(a\le b\le c\) half-odd and \(B\ge0\) integral. The time \(1/(2c)\) succeeds if \(B\le a+b-1\), because (1) is at most \(1+(B+1-a-b)/(2c)\). Otherwise \(B\ge a+b\), hence \(\beta=B/a\ge2\). For \(A\ge21\) the same triangular argument bounds the anchor and two half tails by \(11/16\). The integer-distance series has the opposite sign; its first harmonic can add only when \(\cos(\pi\beta)<0\), hence \(\beta\ge5/2\), and its remaining harmonics add less than \((8/97)(1/192)\) using \(97<\pi^4<98\). Total with time is bounded by
\(15/16+(8/97)(4/25+1/192)+1/21=271259/271600<1\).

**Odd indices: the analytic cutoffs.** Put \(a=A/d=\min u_i\) and \(t=s/a\), where \(0\le s\le1\). We choose \(s\) by a finite mixture. A row \((I,J,K,w)\) means \(\alpha=I/d,\ c=J/100,\ R=K/100\) with weight \(w\), normalized by the sum of the weights. Conditional on a row, choose each of the triangular distributions \(c-R+U+V\) and \(1-c-R+U+V\) with equal probability, where \(U,V\) are independent uniforms on \([0,R]\). The rows are
\[
\begin{array}{c|l}
d& (I,J,K,w)\\ \hline
3&(1,34,22,2969),(1,40,14,2777),(1,50,20,1958),(1,24,14,1851),(1,26,14,1751),\\
 &(1,46,16,1024),(1,42,14,788),(1,38,14,253),(1,50,14,144),(1,40,16,131)\\
5&(2,42,12,9691),(2,40,12,5354),(2,32,16,4608),(1,40,12,4424),\\
 &(2,26,12,2817),(1,38,12,1837),(2,44,14,429),(1,42,12,322).
\end{array}
\]
Both supports lie in \([0,1]\); each reflected pair has mean \(1/2\), so mean time is \(d/(2A)\). In each row choose uniformly the two unit cosets whose anchor representatives are \(\alpha,1-\alpha\). They exist because \(d\) is prime and the anchor residue is nonzero. These paired target representatives give anchor cost \(B_\alpha(s)=\tfrac12(|s-\alpha|+|s-(1-\alpha)|)\). At tail frequency \(\beta=u_j/a\ge1\), the corresponding mean distance conditional on \(s\) is \(H_\eta(\beta s)=\tfrac12(\operatorname{dist}(\beta s,\eta+\mathbb Z)+\operatorname{dist}(\beta s,-\eta+\mathbb Z))\). At \(d=3\) all three tails have \(\eta=\alpha\). At \(d=5\) one tail has \(\eta=\alpha\) and two have \(\eta=3/5-\alpha\), because unit multiplication either preserves both centered types or interchanges both; signs do not affect the paired distance. Linearity of expectation suffices, despite the shared coset choice.

Here are explicit rational integration formulas, with \(x_+=\max(x,0)\). A twice-primitive of \(B_\alpha\) on \([0,1]\) is
\[
 J_\alpha(s)=s^2/4-s^3/6+\big((s-\alpha)_+^3+(s-(1-\alpha))_+^3\big)/6.
\]
On one period let
\[
 g_\eta(z)=\eta z^2/2+\big((z-\eta)_+^3+(z-(1-\eta))_+^3-(z-(1/2-\eta))_+^3-(z-(1/2+\eta))_+^3\big)/6.
\]
The twice-primitive of \(H_\eta\) at \(x=n+z\ge0\), \(n\) integral and \(0\le z<1\), is \(G_\eta(x)=n^2/8+n z/4+g_\eta(z)\): the four derivative jumps on a period are exactly the displayed four hinges, the mean over a period is \(1/4\), and reflected symmetry gives \(g_\eta(1)=1/8\). For a twice-primitive \(F\) of the relevant cost at frequency \(\beta\), the expectation on the triangle centered at \(c\) is
\[
 \frac{F(\beta(c+R))-2F(\beta c)+F(\beta(c-R))}{(\beta R)^2}.
\]
Use \(J_\alpha\) with \(\beta=1\) for the anchor and \(G_\eta\) for tails. This formula follows by integrating twice over the two uniform parameters. Average it over \(c,1-c\) and the row weights.

On the exact rational grid \(\beta=(200+j)/200,\ 0\le j\le3800\), these formulas give the following upper bounds (decimal entries here are exact rational ceilings):
\[
\begin{array}{c|ccc}
d & \mathbb E B_\alpha & \max_{\rm grid}\mathbb E H_\alpha & \max_{\rm grid}\mathbb E H_{3/5-\alpha}\\\hline
3&0.1974497&0.2534586&\text{not used}\\
5&0.1786200&0.2631012&0.2538513
\end{array}
\]
For reproduction, the two grid maxima of the same type occur respectively at \(331/200\) and \(1003/200\); the different type at \(7/4\). Each such expected tail function is \(1/2\)-Lipschitz in \(\beta\) because \(H_\eta\) is 1-Lipschitz and \(\mathbb E s=1/2\). Hence add \(1/800\) to each grid bound on \([1,20]\). For \(\beta\ge20\), each odd harmonic of the distance series has coefficient magnitude at most \(2/(\pi^2k^2)\), and the absolute triangular multiplier is at most \(1/(\pi^2k^2\beta^2R^2)\). Thus each tail is bounded by \(1/4+1/(48\cdot20^2 R_{\min}^2)\), with \(R_{\min}=14/100\) or \(12/100\); this is below the corresponding enlarged compact bounds. Summing gives deviation bounds \(0.961576\) and \(0.953174\). Adding \(3/80\) or \(5/108\) remains strictly below 1. This proves (1) for all \(A\ge40\) at index three and all \(A\ge54\) at index five, uniformly in all tail frequencies. The exact grid routine is part of the standalone certificate; the formulas, input rows, and the rational acceptance margins are all supplied above.

### 3. Exhaustive finite certificates, including all unbounded tails

At fixed finite anchor \(a=A/d\), use the coset with positive anchor \(1/d\) to force the bad-vector localization. Write \(U\) for the other three coordinates of the actual generator and \(f+\mathbb Z^3\) for its actual tail residue; the chosen witness target is \(h+\mathbb Z^3\), not necessarily \(f+\mathbb Z^3\). For the origin-symmetric \(\ell_1\) ball \(C_R^{(3)}\), the possible tail points at time \(t\) are \(tU+C_{R(t)}^{(3)}\), with \(R(t)=1-t-|1/d-at|\). Their union for \(0\le t\le T=(d+1)/(d+A)\) is a full-dimensional closed convex body, namely the projection of the lifted convex hull of the balls at \(t=0,1/A,T\), the last of radius zero. If a bad \(U\) exists this body is disjoint from \(h+\mathbb Z^3\).

By [Averkov–Codenotti–Macchia–Santos (2021), §5](https://arxiv.org/abs/1907.06199), its width in some primitive \(m\in\mathbb Z^3\) is \(<3.972<4\). At \(t_0=1/A\) it contains a ball of radius \(1-1/A\ge2/3\), so \(q=\|m\|_\infty\le2\). For \(s=m\cdot U\) the width is the sum, over both signs, of the maxima of \(\pm t_j s+R(t_j)q\) over the three knots; in particular \(T|s|+(1-1/d)q\) is a lower bound. Thus \(D'=ds\) ranges over a finite explicitly enumerated integer list of first right-hand sides in the generating residue. A sign normalization on primitive \(m\) loses nothing.

Let \(c\) be the nearest level in \(m\cdot h+\mathbb Z\) to \(t_0s\), let \(|m_\ell|=q\), and intersect with \(m\cdot x=c\). In lifted coordinates this is \(m\cdot e=c-ts\), so the lifted section is determined solely by \((m,s,c)\), independent of the as-yet unknown \(U\) beyond \(m\cdot U=s\). Drop coordinate \(\ell\). At \(t_0\) the projected section contains a translated \(\ell_1\) ball of radius \(\rho=(1-1/A-|c-t_0s|/q)/2>0\): the omitted coordinate changes by at most the \(\ell_1\) size of the retained displacement. Its projected affine lattice has difference lattice \(\{z\in\mathbb Z^2:\widehat m\cdot z=0\bmod q\}\) and dual \(\mathbb Z^2+\mathbb Z\,\widehat m/q\), by primitivity. The planar flatness theorem of [Hurkens (1990)](https://doi.org/10.1016/0024-3795(90)90010-A) yields normal \(w=k/q\) of width at most \(9/4>1+2/\sqrt3\) (the earlier four-half verifier uses \(5/2\)). In particular \(\|k\|_\infty\le q\,(\text{width cap})/(2\rho)\). Take the lifted section vertices from original vertices on the level and intersections of vertex pairs on opposite sides, which generate the whole section by decomposing convex coefficients across the equality. Testing width on every ordered pair of these rational vertices bounds all possible \(E=d\,k\cdot U_{\widehat\ell}\); keep its exact generating-residue congruence. Division and comparison are rational; the odd verifier can clear one common denominator. This gives a second independent integer normal (its coefficient at \(\ell\) is zero). Consequently every bad \(U\) is on a finite enumerated list of affine lines.


**Inclusive ranges and exact rounding.** Set \(C_3=993/250\). A primitive first normal may be replaced by its negative to make its first nonzero coordinate positive, without changing width. Every permissible \(D'=ds\) lies in the closed integer interval \([-U,U]\), \(U=\lfloor d(C_3-R(0)q)/T\rfloor\), since width is at least \(T|s|+R(0)q\). Include equality in that interval and in testing the width at its three knots; keep \(D'\equiv m\cdot (df)\pmod d\), and discard an all-nonnegative normal only if it violates the applicable lower coordinate bound. Similarly include \(\|k\|_\infty\le\lfloor C_2q/(2\rho)\rfloor\) for the rational planar cap \(C_2\), and take one sign of the primitive nonzero normal in that dual lattice. Primitivity of \(k/q\) refers to the projected dual, and may be enforced by testing the divisors of the coordinate gcd of \(k\) for continued congruence admissibility.

For the second right side \(E=d\,k\cdot U_{\widehat\ell}\), an ordered pair of projected lifted vertices \((t_i,e'_i),(t_j,e'_j)\) imposes the closed inequality
\[
 (t_i-t_j)E+d\,k\cdot(e'_i-e'_j)\le C_2dq .
\]
A positive coefficient gives the floor of the quotient as inclusive upper bound, a negative coefficient its ceiling as inclusive lower bound, and a zero coefficient rejects only a negative remaining right side. The exact integer engine multiplies all terms by \(4M\), where \(M\) clears the rational coordinates of the lifted projected vertices and \(C_2=9/4\); its negative-coefficient rule implements \(\lceil-b/a\rceil=-\lfloor b/a\rfloor\) for \(a>0\). At each repeated time only the maximum and minimum of the linear term are needed. Intersect the closed bounds first, then enumerate from the smallest \(E\) at least the lower bound congruent to \(k\cdot(df)_{\widehat\ell}\bmod d\), through the upper bound inclusively. Ancillary integer line-domain inequalities likewise use ceil for a lower endpoint and floor for an upper endpoint. These are exact containment steps, not heuristic pruning or strict tests at a rounded threshold.

On each compatible line write \(U=b+s v\) with primitive integer \(v\), integer \(s\) constrained by minimum and ordering conditions. Congruence is solved exactly using a rational moment or an explicit unimodular kernel basis. A bounded parameter interval is exhausted by direct evaluations of (1). An infinite ray is oriented \(s\ge0\); for a positive \(v_i\), the virtual phases \(tb+\lambda v\) matching a target coordinate are \(\lambda=(h_i+n-b_it)/v_i\), \(n\bmod v_i\). For any closed positive-length interval on which (1) holds on that branch, the actual time grid \((b_i+s v_i)t\equiv h_i+n\bmod v_i\) intersects it as soon as the spacing \(v_i/(b_i+s v_i)\) is no longer than the interval. Smaller \(s\) are checked by exact grid tests and actual point checks. Candidate intervals come from exact rational piecewise-linear costs; the faster fixed-nearest-lift method is a sufficient interval upper bound with the complete piecewise fallback retained. Equality is accepted only by exact comparison. A missing interval or failed residual point aborts the certificate; none occurred. It is not necessary to claim that a useful virtual branch exists on unknown lines: it is verified on every infinite line of the finite list.

The finite cases are the following. The two half-code suites use the odd anchors \(A=3,\ldots,19\), nine each (the integral tail code uses \(B\ge a+b\)). At \(d=3\) use \(A=4,\ldots,38\), \(3\nmid A\), and all four tail multisets 111,112,122,222. At \(d=5\) use \(A=6,\ldots,53\), \(5\nmid A\); if \(b=\min(A\bmod5,5-A\bmod5)\), the same-type tail is either \(b\) or \(5-b\), and the other two form one of the three two-element multisets from \(\{3-b,5-(3-b)\}\). These are all sign/unit-normalized generators; only equal-residue tail coordinates are ordered. There are 348 complete finite cases in total. The self-contained Node verifier is verify-rank-four.js; its audit checks an exact union of profile intervals for each expected legal case. The D2 ledger components and D3 and D5 manifest record all checked cases with no failed lines. Thus (1) supplies a reducing point in all five codes and contradicts the minimum-index choice unless \(D=1\), proving Theorem 1.

### 4. Exact projection from a smooth reflexive suspension

Write \(P=\{x:a_i\cdot x\le c_i\}\) in primitive facet normals with \(c_i\ge1\) integral. Set \(r_i=c_i-1\) and
\[
 Q=\{(x,y):y_{ij}\ge-1,\ a_i\cdot x+\sum_{j=1}^{r_i}y_{ij}\le1\}.
\]
This is the polytope form of the iterated suspension of [Voskresenskii and Klyachko, Proposition 9](https://doi.org/10.1070/IM1985V024I02ABEH001229); see [the dimension-three note](#dimension-three-and-the-integral-generation-step) for the classical construction and attribution. Translating each fiber to \(z_{ij}=y_{ij}+1\), its i-th factor is \(z_{ij}\ge0,\ \sum z_{ij}\le c_i-a_i\cdot x\). This proves boundedness and the exact projection onto \(P\). A vertex projects to a vertex of \(P\): any decomposition of its \(x\) into distinct base points lifts by fixing the simplex proportions in each fiber (zero slack at the midpoint forces zero slack at both ends). At a base vertex an active base facet has all lower fiber normals and its upper normal active; an inactive facet has \(r_i\) independent fiber normals at its simplex vertex. Eliminating those fiber rows by determinant-one pivots leaves exactly the active \(a_i\) of the base vertex, a unimodular matrix by smoothness. Consequently \(Q\) is a smooth lattice polytope. The origin is interior, and all facet inequalities have primitive integer normals and support 1 there, so \(Q\) is reflexive.

There is **equality** \(\pi(E(Q))=E(P)\) of lattice point sets. Indeed the symmetric inequalities give \(|y_{ij}|\le1\) and \(|a_i\cdot x+\sum_j y_{ij}|\le1\), hence \(|a_i\cdot x|\le c_i\). Conversely if \(x\in E(P)\), choose an integer \(S_i\in[-r_i,r_i]\) putting \(a_i\cdot x+S_i\) in \([-1,1]\), and realize \(S_i\) as a sum of \(r_i\) numbers in \(\{-1,0,1\}\). Thus lattice generation of \(E(Q)\) implies lattice generation of \(E(P)\). Apply Theorem 1 to \(K=P\cap(-P)\). Classical Ewald, [Ewald 1988, Conjecture 2](https://doi.org/10.1007/BF02187895), supplies the required generation in the suspension dimension if assumed in arbitrary dimension. The endpoint is precisely dimension four of Nill's 2009 assertion as stated in [Crespo–Pelayo–Santos, Proc. Lond. Math. Soc. 132 (2026), e70144, Conjecture 1.5](https://doi.org/10.1112/plms.70144).

### Reproduction and scope

Run [verify-rank-four.js](https://github.com/alexlegeartis/OpenSmallProblems/tree/main/results/geometry/ewald-implies-nill/verify-rank-four.js) with Node 18 or newer. The standalone checker embeds the separate full-half, support-three, odd cutoffs and shared exact width engines. The command node verify-rank-four.js --list gives 348 finite certificate keys and two rational cutoff rows. An uninterrupted node verify-rank-four.js > replay.jsonl runs all cases, and node verify-rank-four.js --audit replay.jsonl checks completeness; scoped --suite half4|half3|odd3|odd5|cutoffs and --case odd d A F lo:hi also work. The audit checks coverage/consistency of the outputs, not their provenance; rerunning the mathematical verifier is what checks witnesses. No approximation or outside dataset enters the finite proof.


The optional [short index-five certificate](https://github.com/alexlegeartis/OpenSmallProblems/tree/main/results/geometry/ewald-implies-nill/index-five-cutoff.md) replaces the larger index-five check with a signed-box bound and 24 finite cases. The original full replay remains self-contained.

### AI Usage

OpenAI’s Dot developed and checked the dimension-four argument and its computational certificates and drafted the note. Alexey Kravatskiy directs OpenSmallProblems and curates its results.

