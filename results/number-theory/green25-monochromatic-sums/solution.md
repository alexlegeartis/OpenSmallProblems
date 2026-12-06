# Multiscale Colorings with Few Monochromatic Sums

Alexey Kravatskiy · 6 December 2026

## Abstract

We give an upper bound on the number of colors needed to falsify the conclusion of Green's Problem 25. For every sufficiently large $N$, the interval $[N]$ can be partitioned into $\exp(O((\log N)^{4/5}\log\log N))$ classes for which fewer than $N/10$ integers are sums of two distinct elements of one class. The construction encodes integers in binary blocks and uses the highest bit level where two elements differ to force their midpoint into a rare set. We also obtain a tradeoff between the number of colors and the size of the union of restricted sumsets.

## Statement

For a finite set $A\subset\mathbb Z$, put $A\mathbin{\widehat+} A=\{a+b:a,b\in A,\ a\ne b\}$. In Problem 25 of his list [1], Green asks for which $k=k(N)$ every partition $[N]=A_1\sqcup\cdots\sqcup A_k$ satisfies $|\bigcup_i(A_i\mathbin{\widehat+} A_i)|\ge N/10$. The fixed-$k$ theorem of Erdős, Sárközy and Sós [2] is a predecessor. In the growing-$k$ regime, Kitamura [3] constructs counterexamples with $\lceil N^{23/40}\rceil$ colors. We obtain the following bound.

**Theorem.** Fix $0\le\beta<1$. For every sufficiently large integer $N$, there is a partition of $[N]$ into $k$ nonempty classes with
$$
 \log k=O_\beta\!\left((\log N)^{4/5}
 \bigl((\log N)^\beta+\log\log N\bigr)^{1/5}
 (\log\log N)^{4/5}\right),
$$
$$
 \left|\bigcup_i(A_i\mathbin{\widehat+} A_i)\right|
 \le \frac{N}{100}\exp\!\left(-(\log N)^\beta\right).
$$
At $\beta=0$ this gives $\exp(O((\log N)^{4/5}\log\log N))$ colors. Splitting a class into smaller nonempty classes can only remove sums. Unsubscripted logarithms are natural.

## Digits, typical representatives, and rare midpoints

Write $L=\log N$, $b=\lceil\log_2N\rceil$, $M=2^b$, $J=b+1$, and $U=L^\beta+\log L$. Set
$$
 m=\left\lfloor \frac{(L/U)^{1/5}}{(\log L)^{4/5}}\right\rfloor,\quad
 d=\lfloor b/m\rfloor,\quad r=b-dm,\quad
 u=L^\beta+\log(400Jm),\quad \delta=(u/d)^{1/4}.
$$
For fixed $\beta<1$ and large $N$ we have $m\ge2$, $u\asymp U$, $\delta\to0$, and $\delta d/\log m\to\infty$. Use the representatives $0,\ldots,M-1$ of $\mathbb Z/M\mathbb Z$, with $d$ ordinary base-$2^m$ digits $x_i$ and an extra most-significant $r$-bit digit $x_*$. If $r=0$, the extra digit is zero. In particular $N\le M<2N$.

At level $2\le j\le m$, let $B_j=2^j$, $v_{ij}(x)=x_i\bmod B_j$, and let $w_j(x)$ be the binary vector indicating which $v_{ij}(x)$ are at least $B_j/2$. Define
$$
 Q_j(x)=\sum_{i=1}^{d}\bigl|v_{ij}(x)-(B_j-1)/2\bigr|,\qquad
 \mu_j=dB_j/4.
$$
For uniform $x$ mod $M$, the $d$ remainders at fixed $j$ are independent uniforms, so $\mu_j=\mathbb E Q_j$. Call $x$ good if for each $j$ it satisfies $Q_j(x)\le\mu_j+B_j\sqrt{du}$ and at most $8\delta d$ remainders lie at distance strictly less than $\delta B_j$ from $(B_j-1)/2$. Let $T_j=\{x:Q_j(x)\le\mu_j-B_j\sqrt{du}\}$.

Hoeffding's inequality [4, Theorem 2] bounds each norm-tail probability by $e^{-8u}$, because each summand has range at most $B_j/2$. The probability that a single remainder lies near the midpoint is at most $4\delta$: there are none if $\delta B_j\le1/2$, and otherwise fewer than or equal to $2\delta B_j+1\le4\delta B_j$. If $K_j$ counts near remainders, $\mathbb E2^{K_j}\le e^{4\delta d}$ by independence, and $\Pr(K_j>8\delta d)\le e^{-\delta d}$ by Markov's inequality. Thus the good set has density above $1/2$ for all large $N$, by a union bound over the levels. Its $J$ suitable translates cover the group: choose each translate to cover at least half the uncovered points, by averaging, and use $M2^{-J}<1$. Give each point the label of the first translate containing it, with its *shifted representative* the canonical residue after subtracting that translate.

## Coloring the interval

Set $t=\lceil19\delta d\rceil$. Properly color the graph on binary $d$-vectors in which two distinct words are adjacent when their Hamming distance is at most $t$. A greedy coloring uses at most $S=\sum_{h=0}^{t}\binom dh$ colors. Color each $x\in\{0,\ldots,N-1\}$ using its translate label and, for its shifted representative, the extra digit, the parity vector of the ordinary digits, and the graph color of $w_j$ at each level $2\le j\le m$.

Let distinct $x,y$ have the same final color, with shifted representatives $g,h$. They agree in the extra digit and in the least significant bits of every ordinary digit. Choose the **largest** $j$ for which $w_j(g)\ne w_j(h)$. At this level their remainders lie in opposite halves in more than $t$ coordinates, because the two binary vectors have the same graph color. At most $16\delta d$ of these coordinates are near the midpoint for at least one endpoint. The digits of the coordinatewise midpoint are integral by parity. The higher bits agree, so the two endpoints in each ordinary digit have the same quotient upon division by $B_j$; the remainder of their midpoint is therefore exactly the average of their remainders.

For distances from the midpoint of the digit bin, averaging two points in opposite halves decreases the average distance by the smaller of the two distances. There are more than $3\delta d$ crossing coordinates where both endpoints have distance at least $\delta B_j$ from the midpoint of the bin. All other coordinates contribute nonnegatively to the decrease by convexity of absolute value. Thus
$$
 Q_j\!\left(\tfrac{g+h}{2}\right)
   <\tfrac12\bigl(Q_j(g)+Q_j(h)\bigr)-3\delta^2 d B_j
   \le \mu_j-2B_j\sqrt{du}.
$$
Here the midpoint is also the ordinary integer midpoint, because mixed-radix encoding is linear on the digits. Thus it belongs to $T_j$.

Each monochromatic sum reduces mod $M$ into $2T_j+2a$ for some level $j$ and one of the chosen translates $a$. The number of such residues is at most $JmM e^{-8u}$. There are at most two integer lifts in $[0,2N-2]$ for each residue. This bounds the number of sums by $2JmM e^{-8u}\le(N/100)e^{-L^\beta}$. Passing from $\{0,\ldots,N-1\}$ to $[N]$ shifts each sum by two.

## Counting the colors

There are at most $J\,2^r\,2^d\,S^{m-1}$ colors before deleting empty classes. Since $t<d$ eventually and $\log S=O(t\log d)$, the logarithm of the color count is $O(\log J+r+d+m\delta d\log d)$. The choices give
$$
 d\asymp L^{4/5}U^{1/5}(\log L)^{4/5},
 \qquad m\delta\log d=O(1).
$$
The terms $\log J+r$ are $O(d)$, which proves the color bound.

## The other direction

The construction improves the upper side of the color threshold but does not determine it. Indeed let $Z$ be the set of $z\in[N]$ for which $2z$ is not a monochromatic restricted sum. For each color $i$, the set $Z\cap A_i$ is free of nontrivial three-term arithmetic progressions: the midpoint of any such progression would have the two endpoints of its own color summing to its double. Consequently the union has at least $N-k r_3(N)$ sums, where $r_3(N)$ is the largest size of a progression-free subset of $[N]$. The same implication with a Roth-type bound appears in [5]. Using Raghavan [6, Theorem 1.4] gives the $N/10$ conclusion for $k$ up to $\exp(c(\log N)^{1/6}/\log\log N)$ for some $c>0$, leaving a gap to the construction above.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. B. Green, *100 Open Problems*, Problem 25, p. 15 (2024; revised 2025). [Author's PDF](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=15).
2. P. Erdős, A. Sárközy and V. T. Sós, *On a conjecture of Roth and some related problems I*, in *Irregularities of Partitions*, Springer, 1989, 47–59, Theorem 1(i). [DOI](https://doi.org/10.1007/978-3-642-61324-1_4).
3. K. Kitamura, *Upper bound for Green's Problem 25* (2026). [Lean proof](https://github.com/KitaKen1/green-25-upper-bound/blob/3a54a688dfc4d7b9c8990bbaeb1a124c075454e4/lean/Green25UpperFC.lean#L3043-L3051).
4. W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist. Assoc. **58** (1963), 13–30. [DOI](https://doi.org/10.1080/01621459.1963.10500830).
5. Palomar, *A lower bound for monochromatic sums in Green's Problem 25 (conditional on the Kelley–Meka bound)* (3 December 2026). [Proof note](https://delphi.science/r/palomar/PALOMAR-2026-12-03-000005).
6. R. Raghavan, *Improved Bounds for 3-Progressions*, arXiv:2603.27045v3 (2026). [Preprint](https://arxiv.org/abs/2603.27045v3).
