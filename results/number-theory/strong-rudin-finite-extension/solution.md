# The strong Rudin conjecture through length 78

**Author:** Alexey Kravatsky.

**Status:** exact computer-assisted extension using published small-pattern classifications. **Date:** 2026-11-20.

For a nonconstant integer arithmetic progression of length $N$, let $Q(N)$ be the maximum possible number of square terms. The strong conjecture of González-Jiménez and Xarles (2014) says that, for $N\ge6$, the progression $1+24j$, $0\le j<N$, attains this maximum. Their paper proves the conjecture up to length 52. We extend that range to $6\le N\le78$ using exact computations and their published rational-point classifications. We do not rerun the underlying rational-point proofs.

## Bounding square-index patterns

A set of square indices is unchanged as a realizability problem under translation, reflection, and division of all index differences by their common divisor. In each normalization the associated progression remains a nonconstant rational progression, and the values at the retained positions remain rational squares.

The original supplement gives a list of five-point patterns that are ruled out. The table $\mathrm{TB}_5$ consists of the five-point patterns not ruled out there. Recursively, each $\mathrm{TB}_k$ consists of patterns whose one-point deletions all survive the preceding table. These are necessary supersets, not lists of patterns known to occur. The package independently regenerates this recursion and checks that it agrees with the source tables.

To exclude $m$ squares in an $N$-term progression, choose exactly $m$ of their positions and split the positions into the first 52 and the remaining $N-52$. In the first block there are at most 12 chosen positions. The tail length is at most 25 in the endpoint computations below, so its maximum is also known from the published theorem. Enumerate every possible pair of patterns by reversing the normalization (trying both orientations, all feasible dilations, and translations). Reject a pattern whenever any 52-position window contains more than 12 chosen positions or its normalized pattern is missing from the appropriate table. This exhausts all possible index sets, irrespective of the initial term or common difference.

## Exact endpoint checks

The table below records the input count, the survivors of the 52-window sieve and the survivors after the final arithmetic checks.

| Length | Squares to exclude | Candidates | After window sieve | Final survivors |
|---:|---:|---:|---:|---:|
| 57 | 13 | 98,760 | 0 | 0 |
| 70 | 14 | 118,977,462 | 421 | 0 |
| 77 | 15 | 257,189,102 | 1,160 | 0 |

For each final pattern, a five-subset has a complete classification in the official supplementary Magma data. Either the five-subset is forbidden for nonconstant progressions, or every published nonconstant model fails to give a square at another selected index. To see why checking a normalized model suffices, pick one nonzero square coordinate. Its value in any realization and its value in the model differ by a rational square factor, so the same factor relates all coordinates of the two proportional progressions. Such a factor cannot turn a rational nonsquare into a square. All final nonsquare witnesses are checked by integer square roots of rational numerators and denominators.

The reference progression attains 13, 14 and 15 squares for the first time at lengths 58, 71 and 78 respectively. The endpoint upper bounds and monotonicity of $Q(N)$ fill the preceding plateaux. Also, $Q(N+1)\le Q(N)+1$ by deleting the last term; in particular the upper bound 14 at 77 gives the upper bound 15 at 78. Together with the published range this proves the extension.

## Why overlap with the reference progression is restrictive

A related independent bound uses the complete five-point entry with indices $0,1,2,5,7$ (mask 167) in the same supplement. Its only nonconstant model, up to rational square scaling, has values $1,25,49,121,169$. For each
$$
1\le u\le\frac{\sqrt{24N-23}}{13},\qquad \gcd(u,30030)=1,
$$
consider the five square positions of the reference progression corresponding to roots $u\{1,5,7,11,13\}$. Their indices equal $(u^2-1)/24+u^2\{0,1,2,5,7\}$. The copies are disjoint: an equality $u b=u' b'$ with $b,b'\in\{1,5,7,11,13\}$ forces $b=b'$ by coprimality, and then $u=u'$.

If a second progression $a+qj$ has squares in all five positions of any copy, the complete classification yields values $c(1+24j)$ on the normalized indices, with $c$ a rational square. Comparing slopes gives $q u^2=24c$, and comparing initial terms gives $a=c/u^2=q/24$. Thus the second progression is a square multiple of the reference progression. Every other progression must miss at least one reference square in each copy, or at least
$$
\frac{\sqrt{24}\,\varphi(30030)}{13\cdot30030}\sqrt N-O(1)
=0.07228\ldots\sqrt N-O(1)
$$
reference square positions. This restricts **overlap**, not the total number of squares in the second progression. It does not establish the strong conjecture for all large $N$.

## Reference

E. González-Jiménez and X. Xarles, [*On a conjecture of Rudin on squares in arithmetic progressions*](https://doi.org/10.1112/S1461157013000259), LMS Journal of Computation and Mathematics **17** (2014), 58–76. The proof uses its [official supplementary data](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/CCC59F8F8B8FB126A3ED6C8ADF6E8393/S1461157013000259sup001.zip).
