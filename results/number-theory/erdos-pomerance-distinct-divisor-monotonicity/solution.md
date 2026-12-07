# Strict monotonicity for distinct-divisor matchings

Alexey Kravatskiy · 7 December 2026

## Abstract

Erdős and Pomerance asked in 1983 whether the limiting maximum proportion of integers in a dilated interval that admit distinct nontrivial proper divisors is strictly decreasing with the dilation. We answer affirmatively. More strongly, the limiting matching count per unit of the lower endpoint is concave. The argument combines submodularity of transversal-matroid rank with homogeneity of the asymptotic count. This also identifies the limiting length of the largest interval with any prescribed achievable proportion between one half and one.

## Theorem

A finite set of positive integers is *matchable* if its members \(m\) can be assigned distinct divisors \(d_m\) with \(1<d_m<m\). Write \(r(S)\) for the largest matchable subset size of \(S\). For real \(c>1\), put
\[
 \delta(c)=\lim_{n\to\infty}\frac{r([n,cn]\cap\mathbb N)}{n},
 \qquad \delta(1)=0.
\]
This limit exists by Erdős–Pomerance [1], Theorem 5.1, p. 55. The function \(\delta\) is concave on \([1,\infty)\). In particular \(\delta(c)/(c-1)\) is strictly decreasing on \((1,\infty)\).

For \(1/2<\alpha<1\), let \(L(n;\alpha)\) be the largest nonnegative integer \(L\) such that \([n,n+L]\cap\mathbb N\) has a matchable subset of size at least \(\alpha L\). Then
\[
 \lim_{n\to\infty}\frac{L(n;\alpha)}{n}=\gamma_\alpha,\qquad
 \frac{\delta(1+\gamma_\alpha)}{\gamma_\alpha}=\alpha ,
\]
where \(\gamma_\alpha>0\) is unique.

## Proof

On any finite ambient ground set of integers, matchable subsets form a transversal matroid [2]: use the bipartite graph with \(m\) on the left and eligible divisors of \(m\) on the right. To see the exchange axiom directly, take matchings covering exactly two matchable sets \(I,J\) on the left with \(|I|<|J|\). In their symmetric difference there is an alternating path with one more edge from the matching for \(J\). It starts at a left vertex in \(J\setminus I\) and ends at a right vertex unused by the matching for \(I\). Switching the path adds that left vertex while preserving coverage of \(I\). The rank \(r\) is submodular:
\[
 r(S)+r(T)\ge r(S\cap T)+r(S\cup T).
\]
Indeed, extend a basis of \(S\cap T\) first to a basis \(J\) of \(S\), then to a basis \(K\) of \(S\cup T\). The elements of \(K\setminus J\) are all in \(T\setminus S\), so their union with the initial basis is independent in \(T\).

For \(0<a\le b\), define \(M(a,b)=\lim_{n\to\infty}r([an,bn]\cap\mathbb N)/n\). For \(a<b\), Theorem 5.1 and rounding endpoints give
\[
 M(a,b)=a\,\delta(b/a);
\]
replacing the lower endpoint by \(\lceil an\rceil\) and the upper by \((b/a)\lceil an\rceil\) changes the integer interval by only \(O_{a,b}(1)\) points, and adding or removing one point changes \(r\) by at most one. For \(a=b\) the same identity holds with \(M(a,a)=0\). Applying rank submodularity to overlapping intervals and taking limits gives, for \(0<a\le b\le c\le d\),
\[
 M(a,c)+M(b,d)\ge M(b,c)+M(a,d).
\]
Given \(1<x<y\) and \(h>0\), use \((a,b,c,d)=(1,y/x,y,y+h)\). The identity for \(M\) yields
\[
 \frac{\delta(y+h)-\delta(y)}{h}
 \le
 \frac{\delta(x+hx/y)-\delta(x)}{hx/y}.
\]
Increasing the right endpoint adds at most its displacement in candidate vertices up to rounding, so \(\delta\) is \(1\)-Lipschitz. At any two differentiability points \(x<y\), taking \(h\downarrow0\) gives \(\delta'(y)\le\delta'(x)\). Absolute continuity now gives concavity: for \(1<u<v<w\) the average of \(\delta'\) on \((u,v)\) is at least its average on \((v,w)\). Continuity extends concavity to \(1\).

Since \(\delta(1)=0\), the chord slope \(\delta(c)/(c-1)\) is nonincreasing. Equality at two distinct points \(1<x<y\) would make \(\delta\) linear on \([1,y]\): the graph lies above the chord and meets it at the interior point \(x\), and concavity forces equality on either side. By Erdős–Pomerance [1], Theorem 5.2(ii)–(iii), every chord slope is less than \(1\), but the limit at \(1^+\) is \(1\). Thus that linearity is impossible, proving strict decrease. The same theorem gives the limit \(1/2\) as \(c\to\infty\), proving that the equation defining \(\gamma_\alpha\) has precisely one solution.

Finally, a proper divisor of a number at most \(n+L\) is at most \((n+L)/2\). Feasible lengths therefore satisfy \(\alpha L\le (n+L)/2\), and \(L(n;\alpha)/n\le1/(2\alpha-1)\). Each fixed \(0<t<\gamma_\alpha\) has \(\delta(1+t)>\alpha t\), so \(L=\lfloor tn\rfloor\) is feasible for all sufficiently large \(n\). For the upper bound, pass along a subsequence where \(L(n;\alpha)/n\to t>\gamma_\alpha\), if one exists. Replacing its variable right endpoint by \(n+\lfloor tn\rfloor\) changes the rank by \(o(n)\). Feasibility and Theorem 5.1 then imply \(\delta(1+t)\ge\alpha t\), contrary to strict decrease. This avoids assuming that the finite matchable proportion is monotone in \(L\).

## Scope

The precise question is [1], §6, printed p. 62 (PDF p. 19): whether \(\delta(c)/(c-1)\) is monotone and strictly monotone, followed by existence of the inverse length constant. This answers it for all real \(c>1\) and all \(1/2<\alpha<1\), unconditionally. The limit at fixed \(c\) and its endpoint slopes are [1]. A separate question on the absolute difference \(c/2-\delta(c)\) was already answered more sharply by Balasubramanian–Soundararajan [3], with exact order \(c^{-\log 2/\log(3/2)}\); their paper has no normalized-ratio monotonicity claim. This concerns proper divisors, not Grimm’s distinct *prime* divisor conjecture or the distinct-multiples problem (Erdős Problem #710).

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

[1] P. Erdős and C. Pomerance. [An analogue of Grimm's problem of finding distinct prime factors of consecutive integers](https://math.dartmouth.edu/~carlp/PDF/38.pdf). *Utilitas Mathematica* 24 (1983), 45–65; Theorems 5.1–5.2 and [§6, p. 62](https://math.dartmouth.edu/~carlp/PDF/38.pdf#page=19).

[2] J. Edmonds and D. R. Fulkerson. [Transversals and matroid partition](https://doi.org/10.6028/jres.069B.016). *J. Res. Natl. Bur. Standards Sect. B* 69B (1965), 147–153.

[3] R. Balasubramanian and K. Soundararajan. [Maximal sets of integers with distinct divisors](https://doi.org/10.37236/1216). *Electronic Journal of Combinatorics* 2(1) (1995), #R22.
