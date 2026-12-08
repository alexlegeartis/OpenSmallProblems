# An exact two-order reduction for the Erdős matching conjecture

Alexey Kravatskiy  
8 December 2026

## Abstract

For each uniformity and matching parameter, the Erdős matching conjecture need only be checked at the two consecutive orders where its candidate bounds exchange dominance, and only for shifted maximal families with a maximum matching avoiding the first vertex. We give a simultaneous induction in the two parameters using exact separation of their transition orders. This combines Frankl's deletion and link reductions with the critical-order approach of Hou, Hu and Liu, without an auxiliary lower-rank hypothesis or a large-parameter restriction.

## Statement

For a family $\mathcal F\subseteq\binom{[n]}r$, let $\nu(\mathcal F)$ be the maximum size of a pairwise disjoint subfamily. The Erdős matching conjecture [1] asserts that if $n\ge r(s+1)$ and $\nu(\mathcal F)\le s$, then
$$
|\mathcal F|\le \max\{A_r(s),B_r(n,s)\},\qquad
A_r(s)=\binom{r(s+1)-1}{r},\qquad
B_r(n,s)=\binom nr-\binom{n-s}r.
$$
The two constructions are the family supported on $r(s+1)-1$ vertices and the family meeting a fixed $s$-set. Let
$$
N_r(s)=\min\{n\ge r(s+1):B_r(n,s)\ge A_r(s)\}.
$$
Call a family *shifted* if replacing an element of an edge by a smaller element not already in that edge always gives an edge. A family of matching number $s$ has *property ONE* if an $s$-matching avoids vertex 1, and it is *maximal* if adding any missing $r$-set increases its matching number.

**Theorem.** The full conjecture is equivalent to checking its bound for $r,s\ge2$ only for shifted maximal families of matching number $s$ with property ONE, at $n=N_r(s)-1$ and $n=N_r(s)$. Omit the first order if it is below $r(s+1)$.

Frankl [2, Section 5] already excludes non-ONE minimal counterexamples, gives the largest-vertex link induction, and states the two-order test for $r=3$. For a shifted family, ONE is equivalent to resilience as defined by Frankl [3]: when a matching avoiding 1 uses $v$, replacing $v$ by 1 gives a matching avoiding $v$. Hou, Hu and Liu [4, Section 2] give a general critical-order reduction under a lower-rank cover bound and asymptotic parameter conditions, and then derive further finite-board tests in their range. Our argument combines these ideas at exact transition orders in all parameters. It does not prove the boundary inequalities or depend on the fixed-rank, sufficiently-large-$s$ result of Chi, Sun and Wang [5, Theorem 1.4].

## Exact separation of the transition orders

For $r,s\ge1$,
$$
r(s+1)\le N_r(s)\le r(s+1)+s-1.
$$
Indeed, at $n=r(s+1)+s-1$, the ratio $\binom nr/\binom{n-s}r$ is
$$
\prod_{j=0}^{r-1}\left(1+\frac{s}{rs+j}\right).
$$
Each factor is nondecreasing in $s\ge1$, and the product at $s=1$ equals 2. Since $\binom{n-s}r=A_r(s)$, this proves the upper bound, and gives $N_r(s)\ge N_{r-1}(s)+2$ for $r\ge2$.

We also have $N_r(s)\ge N_r(s-1)+2$ for $r,s\ge2$. For $r=2$ this follows from $N_2(s)=\lceil(5s+3)/2\rceil$. For $r\ge3$, let $N=N_r(s-1)+1\le rs+s-1$. If $N<r(s+1)$ the claim is immediate. Otherwise write $D_s(n)=B_r(n,s)-A_r(s)$. Pascal's identity gives
$$
D_{s-1}(N-2)-D_s(N)=
\sum_{i=-1}^{r-2}\binom{rs+i}{r-1}
-\binom{N-1}{r-1}-\binom{N-2}{r-1}+\binom{N-s-1}{r-1}.
$$
For $r\ge4$, the sum has $r$ terms each at least $\binom{rs-1}{r-1}$. Each of the two negative binomials is at most $(1+1/r)^{r-1}\binom{rs-1}{r-1}$, because the shift in each factor is at most $s-1$ and the smallest denominator is $r(s-1)+1$. Now $2(1+1/r)^{r-1}<r$, directly at $r=4,5$ and from $2e<6$ for $r\ge6$. For $r=3$ the difference decreases with $N$, since incrementing $N$ changes it by $2-N-s<0$. At $N=4s-1$ it is $2s^2+12s-5>0$. Thus the difference is positive in either case. Also $D_{s-1}(N-2)<0$ by definition if $N-2\ge rs$; if $N-2=rs-1$, the clique is all $r$-sets and the cover omits some. Therefore $D_s(N)<0$, which proves the gap.

## Proof of the reduction

The forward implication is immediate. For the reverse implication, assume the restricted bounds and induct on $r+s$, with $r=1$ immediate.

We may shift without changing the family size or increasing its matching number. In a standard $(i,j)$-shift with $i<j$, each set containing $j$ but not $i$ moves only if its replacement is absent. At most one edge of a matching after shifting is newly created. Revert it to its original if $j$ is unused. Otherwise the edge of the matching using $j$ must have its shifted image in the original family, so one can exchange $i,j$ between the two edges to lift the matching. Repeated shifts terminate because nontrivial shifts decrease the sum of all edge labels.

For each critical order with $s\ge2$, enlarge to a largest shifted superfamily of matching number at most $s$. It is maximal: if an edge could be added safely, shifts of the enlarged family could not remove any of its old shifted subfamily, contradicting largest size. If an $s$-matching avoids 1, the test applies. Otherwise the family avoiding 1 has matching number at most $s-1$. Since $n-1\ge N_r(s-1)$, its size is at most $B_r(n-1,s-1)$ by induction, and including edges through 1 gives
$$
|\mathcal F|\le B_r(n-1,s-1)+\binom{n-1}{r-1}=B_r(n,s).
$$
For $s=1$, the only admissible critical order is $2r$, where complementary pairs give the bound.

For smaller admissible orders, pad with isolated vertices up to $N_r(s)-1$. For $n>N_r(s)$, induct on $n$; the family avoiding the largest vertex $n$ has at most $B_r(n-1,s)$ edges. An $(s+1)$-matching in the $(r-1)$-uniform link at $n$ could be extended using $s+1$ distinct unused vertices of $[n-1]$, since $n-1\ge r(s+1)$. By shiftedness all these extensions would belong to the original family, a contradiction. Thus the link has matching number at most $s$, and since $n-1\ge N_{r-1}(s)$, the smaller-rank bound gives at most $B_{r-1}(n-1,s)$ link edges. Adding the two bounds gives $B_r(n,s)$.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. P. Erdős, [A problem on independent $r$-tuples](https://users.renyi.hu/~p_erdos/1965-01.pdf), *Ann. Univ. Sci. Budapest. Eötvös Sect. Math.* **8** (1965), 93–95.
2. P. Frankl, [On the maximum number of edges in a hypergraph with given matching number](https://doi.org/10.1016/j.dam.2016.08.003), *Discrete Appl. Math.* **216** (2017), 562–581.
3. P. Frankl, [Resilient hypergraphs with fixed matching number](https://doi.org/10.1007/s00493-016-3579-3), *Combinatorica* **38** (2018), 1079–1094.
4. J. Hou, C. Hu, and X. Liu, [The Erdős Matching Conjecture for 4-uniform hypergraphs](https://arxiv.org/html/2605.26060v2), arXiv:2605.26060v2 (2026).
5. C. Chi, S. Sun, and Y. Wang, [A proof of the Erdős Matching Conjecture for large matchings via sharp tail probability for sums of i.i.d. nonnegative random variables](https://arxiv.org/html/2610.16203v1), arXiv:2610.16203 (2026).
