# The strong Rudin conjecture through length 157

**Author:** Alexey Kravatskiy.

**Status:** exact computer-assisted extension using published small-pattern classifications. **Updated:** 2026-12-08.

For a nonconstant integer arithmetic progression of length $N$, let $Q(N)$ be the maximum possible number of square terms. The strong conjecture of González-Jiménez and Xarles (2014) says that, for $N\ge6$, the progression $1+24j$, $0\le j<N$, attains this maximum. Their paper proves the conjecture up to length 52. We extend that range to $6\le N\le157$ using exact computations and their published rational-point classifications. We do not rerun the underlying rational-point proofs.

## Bounding square-index patterns

A set of square indices is unchanged as a realizability problem under translation, reflection, and division of all index differences by their common divisor. In each normalization the associated progression remains a nonconstant rational progression, and the values at the retained positions remain rational squares.

The [supplementary Magma files](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/CCC59F8F8B8FB126A3ED6C8ADF6E8393/S1461157013000259sup001.zip) published with the 2014 paper give a list of five-point patterns that are ruled out. The table $\mathrm{TB}_5$ consists of the five-point patterns not ruled out there. Recursively, each $\mathrm{TB}_k$ consists of patterns whose one-point deletions all survive the preceding table. These are necessary supersets, not lists of patterns known to occur. The package independently regenerates this recursion and checks that it agrees with the source tables.

To exclude $m$ squares in an $N$-term progression, choose exactly $m$ of their positions and split the positions into the first 52 and the remaining $N-52$. In the first block there are at most 12 chosen positions. The tail length is at most 25 in the endpoint computations below, so its maximum is also known from the published theorem. Enumerate every possible pair of patterns by reversing the normalization (trying both orientations, all feasible dilations, and translations). Reject a pattern whenever any 52-position window contains more than 12 chosen positions or its normalized pattern is missing from the appropriate table. This exhausts all possible index sets, irrespective of the initial term or common difference.

## Exact endpoint checks

The table below records the input count, the survivors of the 52-window sieve and the survivors after the final arithmetic checks.

| Length | Squares to exclude | Candidates | After window sieve | Final survivors |
|---:|---:|---:|---:|---:|
| 57 | 13 | 98,760 | 0 | 0 |
| 70 | 14 | 118,977,462 | 421 | 0 |
| 77 | 15 | 257,189,102 | 1,160 | 0 |

For each final pattern, a five-subset has a complete classification in the official supplementary Magma data. Either the five-subset is forbidden for nonconstant progressions, or every published nonconstant model fails to give a square at another selected index. To see why checking a normalized model suffices, pick one nonzero square coordinate. Its value in any realization and its value in the model differ by a rational square factor, so the same factor relates all coordinates of the two proportional progressions. Such a factor cannot turn a rational nonsquare into a square. All final nonsquare witnesses are checked by integer square roots of rational numerators and denominators.

The reference progression attains 13, 14 and 15 squares for the first time at lengths 58, 71 and 78 respectively. The endpoint upper bounds and monotonicity of $Q(N)$ fill the preceding plateaux. Also, $Q(N+1)\le Q(N)+1$ by deleting the last term; in particular the upper bound 14 at 77 gives the upper bound 15 at 78. Together with the published range this proves the original extension through 78. The next section extends the verified range further.


## Two further endpoints: 92 and 100

Take exactly 16 hits at length 92 or 17 at length 100 and translate the first one to index zero. A normalized five-point shape of span at most 51 is either ruled out by the published tables, completely classified, or not completely classified. Normalize by subtracting the minimum, dividing by the gcd of differences, and taking the canonical reflected orientation.

**A completed five-point classification occurs.** A nonconstant progression containing such a shape is a rational-square multiple of a listed affine model, after reflecting, dilating and translating the index set. Scan the 425 listed nonconstant models from 424 complete classes. If a normalized model has endpoints $z_0,z_H$ at span $H$, at dilation $d$ its rational value at relative index $j$ has numerator $dH z_0+(z_H-z_0)j$ and denominator $dH$. That value is a square exactly when the numerator times the denominator is a nonnegative integer square. A sliding window of length $N$ scans all translates of the embedding; reversal gives the same counts. The maxima are 15 at length 92 and 16 at length 100.

**No completed five-point classification occurs.** Every normalized short five-point subpattern survives the original forbidden list and avoids every complete record. Filtering the short-span tables by that condition gives minimum physical spans 10, 15, 23, 30, 41, 48 for 5 through 10 hits and no possible 11 hits with span at most 51. Spans are last index minus first, not slot counts. Split the 92 slots as 44 + 48 and the 100 slots as 50 + 50. The first block can have respectively 7–9 and 7–10 hits, anchored at 0. Enumerate those blocks from the filtered, normalized tables by both reflections and all dilations. Every suffix is generated in increasing order, using exact bitsets to exclude all forbidden or complete five-shapes. Pruning uses only candidate counts and an upper bound obtained by greedy earliest placement under the minimum-span constraints. Each earliest placement passes the checks against previous positions and only increases distances to fixed later choices, so this relaxation is safe.

| Length | Target to exclude | Anchored prefixes | Search states | Surviving shapes |
| ---: | ---: | ---: | ---: | ---: |
| 92 | 16 | 130407 | 1319840 | 0 |
| 100 | 17 | 510741 | 2466781 | 0 |

The reference progression jumps to 16 squares at length 93 and to 17 at length 101. Monotonicity fills each plateau, and $Q(N+1)\le Q(N)+1$ fills each jump. Thus equality holds at all lengths 6 through 101. This uses no bound on the common difference. The reported range through 223 still needs further unrestricted checks.


## Length 117: an additional rank-zero exclusion

The five-pattern relaxation still admits 18 positions at length 117. Add a certified symmetric four-pattern filter. For coprime integers $0<u<v$, [González–Jiménez and Xarles, §4, Lemma 11 and Corollary 12](https://arxiv.org/pdf/1301.5122) identify the genus-one curve for $0,u,v,u+v$ with $y^2=x(x+u^2)(x+v^2)$. If $u,v,u+v$ are not all squares, the torsion is exactly the eight trivial points, so rank zero rules out nonconstant square progressions on the quartet.

Translate any rational two-torsion root to zero and write the curve as $y^2=x(x^2+Ax+B)$. Its two-isogenous curve has coefficients $(-2A,A^2-4B)$. The two-isogeny formula is $2^{r+2}=|\alpha(E)|\,|\alpha(E')|$; see [Silverman, X.4](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=350). For either curve, each possible image class has a representative $D$ among the signed squarefree divisors of its coefficient $B$. A necessary condition is
$$
W^2 = D U^4+A U^2 V^2+(B/D)V^4,\qquad \gcd(U,V)=1.
$$
At every tested prime power one of $U,V$ is a unit, so one of the residue charts $(1,t)$ or $(t,1)$ must give a square. Check both charts (including zero squares). If neither works, or the quartic is strictly negative over the reals, discard the class. Upper bounds on the sizes suffice: if their product is at most four the rank is zero. The replay verifies 762 primitive forbidden quartets by this procedure, without a parity or rank conjecture. The optional certificate output lists the local reason for every discarded class.

The 52-slot windows at both ends can contain at most 10 generic hits, and the 13 middle slots at most five. Reflect so the left count is at least the right count, and translate the first index to zero. A target of 18 hits needs 7–10 hits in the first window. Repeat the exact prefix/suffix search with the new forbidden symmetric quartets. In addition to the short-span bounds, 12 generic hits need span at least 53 because 11 generic hits need span 52. The verified caps at 57, 70, 77, 92, and 100 give respective minimum spans for 13–17 hits; 18 hits need at least one more integer slot. No bound from the target length enters its own proof.

The complete-model scan gives at most 17 hits, and the generic search exhausts 13,928,399 states without an 18-hit witness. Thus $Q(117)=17$. The benchmark attains 18 first at $N=118$; monotonicity and one-term deletion fill the range through 118.

## Length 126: using the actual span

The independent complete-model scan gives at most 18 squares at length 126. For the other branch, write the 19 selected generic hits as $0=x_0<\cdots<x_{18}=s\le125$. Reflect the actual interval $[0,s]$ to ensure its first 52 slots contain at least as many hits as its last 52 slots. The ends are disjoint because the cap at 117 forces a span of at least 118 for 19 hits. At most 22 middle slots remain, so they contain at most six generic hits: seven require span at least 23.

The first block has $k=7,8,9$ or $10$ hits. The orientation is exactly the terminal constraint $x_{18}\ge x_{18-k}+52$, which is monotone in preceding choices and hence preserves the earliest-fit upper-bound argument. The replay uses the previous caps and the same unconditional arithmetic rule, regenerated for span up to 125: it checks 876 primitive forbidden symmetric quartets. The four generic branches exhaust 39,299,043 states without a surviving 19-hit index set. Thus $Q(126)=18$ and the next reference jump gives $Q(127)=19$. With the earlier endpoints this completes the range through 127.

## Length 145: a sharded replay

The complete-model scan gives at most 19 squares. In the generic case take the orientation for which the left 52-slot endpoint window of the actual span has at least as many hits as the right one. The at most 41 middle slots can contain at most eight hits because nine generic hits require span at least 41. A 20-hit counterexample must therefore put $k=6,\ldots,10$ hits in the left window. Use the terminal constraint $x_{19}\ge x_{19-k}+52$ and the previously verified spacing bounds. In particular $Q(126)=18$ requires a span of at least 126 for 19 hits and at least 127 for 20.

The replay regenerates 1,111 rank-zero primitive symmetric quartets. The 1,323,348 anchored prefixes are sorted into twelve disjoint half-open ranges. Each prefix array has a pinned fingerprint, and the run fails rather than silently accepting an interrupted range. The final coverage log has no gaps and no surviving 20-hit pattern over 229,394,300 search states. Therefore $Q(145)=19$. The reference progression gains its twentieth square at index 145, giving the entire range through 146.

## Length 155: extending the exact range through 156

The completed-model branch has at most 20 squares. If 21 generic square positions occur, normalize their first index to zero and reflect about their actual span so the first 52 positions have at least as many hits as the last 52. The first, middle and last fixed windows each admit at most ten generic hits, and the last fixed window cannot exceed the heavier first window. Thus the first window has between six and ten hits. For six, the middle and fixed-right counts are (9,6) or (10,5), so the replay enumerates middle profiles instead. For seven through ten, it enumerates anchored first-window profiles. The same published five-pattern data and 1,253 certified primitive rank-zero quartet exclusions are used. Both searches exhaust the five branches without a witness. See the [PDF addendum](through156.pdf) for the proof and the [new replay instructions and logs](verify/README-155.md).

Thus $Q(155)=20$. The reference hits its twentieth square at index 145 and its twenty-first at index 155. Monotonicity and one-term deletion give $Q(N)=20$ at lengths 147–155 and $Q(156)=21$. This determines the maxima, not their uniqueness.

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


## Large steps in a counterexample

**Theorem (8 December 2026).** Let $\eta>0$. For all sufficiently large $N$, any integer progression of length $N$ and positive step $q$ with $K>Q_{24}(N)$ squares satisfies
$
\log q\ge (1-\eta) K\log K,\qquad \omega(q)\ge K-O(1).
$
Here $\omega(q)$ counts the distinct prime divisors of $q$, and the second bound has an absolute constant. In particular, a counterexample would require $\log q\ge(\sqrt{2/3}-o(1))\sqrt N\log N$.

For a primitive progression, discard at most a factor four from $q$ to get a modulus $Q$ with exactly two possible signs for a square root at each retained prime power. Encode the hit roots by these signs, weighting a coordinate by the square root of the logarithm of its prime power. If $d_{ij}$ is the product of the factors on which roots $x_i,x_j$ have opposite signs, the two quotients $(x_i+x_j)/d_{ij}$ and $(x_j-x_i)/(Q/d_{ij})$ multiply to $(q/Q)(n_j-n_i)$. This bounds the variation of $\log d_{ij}$ by $O(\log N)$. The all-ones quadratic form of the Gram matrix, together with $x_i+x_j\ge\sqrt q$, bounds its normalized off-diagonal entries by $1/(K-1)+O(\log N/\log Q)$.

[Alon's perturbed-identity rank bound](https://doi.org/10.1017/S0963548307008917) excludes the range between fixed multiples of $\log N$ and $\sqrt K\log N$ for $\log Q$; the trace and Frobenius bounds then exclude the rest of the interval through $(1-\eta)K\log K$. Both use that the rank is at most $\omega(Q)\le(1+o(1))\log Q/\log\log Q$. For polynomially bounded $q$, the Chinese remainder theorem instead bounds the leading square-root coefficient by $\sqrt{32/15}<\sqrt{8/3}$ except at $q=24$, which is handled exactly. Stripping the square part of the common gcd, then passing to a single residue class for any remaining squarefree gcd, transfers the result to all progressions. The complete estimates and the rank argument are in the [proof PDF](large-step.pdf) and [LaTeX source](large-step.tex).

## Conditional bound from four equal differences

Assume the classical \(abc\) inequality at one fixed exponent \(1+\varepsilon<4/3\). Then
\[
\limsup_{N\to\infty}\frac{Q(N)}{\sqrt N}\le\sqrt3,
\]
about \(6.1\%\) above the benchmark \(\sqrt{8/3}\) from \(24n+1\). Four representations of one positive difference as a difference of two hit squares force the reduced step to be polynomially bounded. A Plücker relation on their two-factor representations isolates fourth powers of prime-power products; independent swaps of the two factors let the argument cover every prime in the step. In the remaining regime every positive index gap is used at most three times. Counting short gaps gives the upper bound. An odd prime \(p\le N^{1/2-\delta}\) missing from the reduced step would further restrict hits to at most \((p+1)/2\) residue classes, pushing the bound below the benchmark. Thus for fixed \(\delta>0\) every such prime must divide the reduced step of a sufficiently large counterexample.

This is a conditional asymptotic bound, not the strong conjecture. [Proof PDF](equal-differences.pdf) · [LaTeX source](equal-differences.tex) · [Exact arithmetic checks](verify-equal-differences.py).

## Length 157: the endpoints force one symmetric quartet

Suppose a nonconstant progression of length 157 has 22 square terms. Each length-155 subwindow has at most 20 square terms. Thus the subwindow on indices \(0,\ldots,154\) forces both 155 and 156 to be square positions; the one on indices \(2,\ldots,156\) forces 0 and 1. The resulting primitive symmetric quartet is \(\{0,1,155,156\}\).

By González-Jiménez–Xarles (2014, §4), the associated curve is \(E:y^2=x(x+1)(x+155^2)\). The 2-isogeny descent described above, with \((A,B)=(24026,24025)\) and \((A',B')=(-48052,577152576)\), bounds the two image sizes by 4 and 1. On \(E\), modulus 13 leaves only \(\{-155,-1,1,155\}\). On the isogenous curve negative classes are excluded over the reals, and moduli \(5,9,49,64,1024\) exclude every positive class except 1. The [standalone integer check](verify/verify-157.py) verifies both lists. Therefore \(E\) has rank zero. Since 155 is not a square, Corollary 12 gives only the eight trivial rational points, none from a nonconstant progression. This rules out 22 hits, with no assumption on the step. The benchmark \(24j+1\) has 21 hits in this window, so \(Q(157)=Q(157;24,1)=21\).

## Eventual exact equality under strengthened \(abc\) and GRH

The [conditional proof](eventual-kummer.md) gives exact equality for all sufficiently large \(N\) from Baker's strengthening of \(abc\) and GRH for Dedekind zeta functions of certain elliptic division fields. The new step converts compulsory small prime divisors of the common difference into rational divisibility of an elliptic-curve point associated to four square hits. This forces an exponential lower bound on \(\log q\), which Baker's condition rules out. It does not supply an overlap with the finite interval verified above. [PDF](eventual-kummer.pdf) · [LaTeX](eventual-kummer.tex).

## References

1. E. González-Jiménez and X. Xarles, [*On a conjecture of Rudin on squares in arithmetic progressions*](https://doi.org/10.1112/S1461157013000259), LMS Journal of Computation and Mathematics **17** (2014), 58–76.

2. N. Alon, [*Perturbed identity matrices have high rank: proof and applications*](https://doi.org/10.1017/S0963548307008917), Combin. Probab. Comput. **18** (2009), 3–15.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.
