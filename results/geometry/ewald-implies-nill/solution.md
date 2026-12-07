# The classical Ewald conjecture implies Nill’s conjecture in dimensions three and four

Alexey Kravatskiy  
7 December 2026

## Primary formulation and comparison

Ewald's original [1988 paper, Conjecture 2](https://doi.org/10.1007/BF02187895) is stated in dual coordinates: every dual of a smooth reflexive polytope can be carried by a unimodular map into the cube. Equivalently, the symmetric lattice points \(E(P)=M\cap P\cap(-P)\) contain an \(M\)-basis for every smooth reflexive \(P\), in arbitrary dimensions. See Crespo–Pelayo–Santos, [*Ewald's Conjecture and integer points in algebraic and symplectic toric geometry*, PLMS 132 (2026), e70144](https://doi.org/10.1112/plms.70144), Conjecture 1.2 and its dual-form footnote. Their Conjecture 1.5 records Nill's 2009 extension of the same **unimodular basis** claim to every smooth lattice polytope with the origin in its interior. They state that ordinary Ewald implies the real spanning property for general smooth P (not dimension by dimension); Section 7 proves dimension two and only partial results for higher dimension, Proposition 7.7 covering dimension three when the origin is at lattice height one from both facets of an edge.

**Theorem:** Assuming classical Ewald in arbitrary dimension, \(E(P)\) generates \(M\) as an abelian group for every smooth lattice \(P\) with \(0\in\operatorname{int}P\). Consequently all such \(P\) in dimension at most three have a unimodular basis in \(E(P)\), proving the entire dimension-three case of Nill's generalized conjecture conditionally.

**Lean scope.** The coordinate-model check proves the symmetric lattice projection and the basis-extraction argument in ranks one through three. The quotient and determinant model, convex closure and the existence of an outside representative are explicit inputs; the real-polytope bridge and classical Ewald remain in the mathematical statement.

## Four-dimensional extension

**Conditional result.** Classical Ewald in arbitrary dimension implies Nill's generalized conjecture in dimension four as well. The same suspension supplies *integral generation*; the new step is an unconditional theorem: if the lattice points of an origin-symmetric convex set generate a rank-four lattice, then they contain a basis. Its proof combines a five-case quotient classification with exact finite certificates. The rank-four argument is computer-assisted; the Lean replay below covers ranks through three.

[Full rank-four proof](rank-four.md) · [Exact verifier](verify-rank-four.js) · [Short index-five replay](index-five-cutoff.md)

## Part I: smooth reflexive lift, exact projection of symmetric lattice points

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

## Part II: elementary rank-three convex basis lemma

**Lemma.** Let \(K=-K\) be a convex subset of a real vector space with lattice \(L\) of rank at most three, and suppose \(K\cap L\) generates \(L\). Then \(K\cap L\) contains a basis of \(L\).

Ranks one and two: choose independent vectors in \(K\cap L\) of minimal positive index \(D\) and let \(U\) be their sublattice. If there is a nonidentity coset in \(L/U\), choose a representative with coordinates in \([-1/2,1/2]\) in the chosen basis. The \(\ell_1\) sum in ranks at most two is at most one, so this representative lies in the centered crosspolytope on the chosen vectors, a subset of \(K\). It has a nonzero coordinate of absolute value at most \(1/2\), hence replacing that basis column yields a positive determinant strictly smaller than \(D\), contradiction.

Rank three: choose \(v_1,v_2,v_3\in K\cap L\) minimizing the positive index \(D\) of \(U=\sum \mathbb Z v_i\). Let \(H=L/U\) in \((\mathbb R/\mathbb Z)^3\) in these coordinates. Every nonzero \(h\in H\) has Lee sum \(\|h\|_{\mathrm{Lee}}=\sum_i \min_{m\in\mathbb Z}|h_i-m|>1\): a representative with sum at most one would belong to the same crosspolytope and swapping one nonzero coordinate would reduce the index. For each coordinate, the uniform average of its distance to the nearest integer is at most \(1/4\), since the projection of \(H\) is uniform on a cyclic subgroup of order \(m\) and the exact average is \(1/4\) for even \(m\), \((m^2-1)/(4m^2)\) for odd \(m\) (including zero for \(m=1\)). Hence the average Lee sum is at most \(3/4\), incompatible with strict \(>1\) for the \(D-1\) nonzero cosets if \(D\ge4\). If \(D=3\), every coordinate distance is \(0\) or \(1/3\), so the Lee sum cannot exceed one. The only remaining nontrivial possibility is \(D=2\), with its unique nonzero coset precisely \((1/2,1/2,1/2)\) modulo \(\mathbb Z^3\): any zero coordinate otherwise gives Lee sum at most one.

Since \(K\cap L\) generates \(L\), pick \(u\in(K\cap L)\setminus U\). Flip signs of the \(v_i\) so its coordinates \(a_i\) are positive half-integers, each at least \(1/2\). Write \(A=\max_i a_i\), \(\theta=1/(2A)\). The lattice vector \(w=(1/2,1/2,1/2)\) in these signed coordinates is a convex combination of \(\theta u\) and the unit crosspolytope with remaining weight \(1-\theta\): indeed all \(1/2-\theta a_i\ge0\) and their sum is
\[
 3/2-\theta\sum_i a_i\ \le\ 1-\theta
\]
because the two coordinates other than a maximum sum to at least one. This also covers \(\theta=1\) when all are \(1/2\). Thus \(w\in K\cap L\). Replacing any \(v_i\) by \(w\) gives index \(D/2=1\). This proves the lemma.

Apply the lemma with \(K=P\cap(-P)\) and Part I. This is a complete implication to the full \(n=3\) case, not just the origin-next-to-edge subcase. The assumption is Ewald for the generally higher-dimensional smooth reflexive \(Q\); dimension-three Ewald alone does not suffice.

## Lean replay

[Lean source and replay instructions](lean/README.md). The code uses a direct finite argument in place of the averaging proof: a short difference with a zero coordinate forces each quotient projection to be injective. A coset with first numerator one then rules out index greater than two, and the signed convex combination rules out index two. The replay also checks the integer lifting in every private facet block.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identified and checked the implication, developed its geometric argument, and drafted this note. Alexey Kravatskiy directs the project and curates the results.

## References

1. G. Ewald, *On the classification of toric Fano varieties*, Discrete & Computational Geometry 3 (1988), 49–54. [DOI](https://doi.org/10.1007/BF02187895), Conjecture 2.
2. L. Crespo, Á. Pelayo, and F. Santos, *Ewald's Conjecture and integer points in algebraic and symplectic toric geometry*, Proceedings of the London Mathematical Society 132 (2026), e70144. [DOI](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/plms.70144); [arXiv:2310.10366](https://arxiv.org/abs/2310.10366) (2023).

3. V. E. Voskresenskii and A. A. Klyachko, *Toroidal Fano varieties and root systems*, Math. USSR-Izvestiya 24 (1985), 221–244. [DOI](https://doi.org/10.1070/IM1985v024n02ABEH001229). [Proposition 9](https://www.mathnet.ru/links/9f08e605f2538e06615e6a5fe8011317/im1445_eng.pdf#page=23).
