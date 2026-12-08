# An abc–Cramér bound on consecutive smooth integers

Alexey Kravatskiy · 8 December 2026

Let $f(k)$ be the least $m$ such that every run of $m$ consecutive integers greater than $k$ has an integer with a prime divisor greater than $k$. Erdős (1955) [1] asked about its growth and suggested the scale $(\log k)^2$. The classical unconditional upper bound is of order $k\log\log\log k/(\log k\log\log k)$ [3, 5]. We give a power bound conditional on two classical conjectures. It is not the proposed logarithmic order.

**Theorem.** Assume the classical $abc$ conjecture. For a fixed $\gamma>0$, write
$$
C_\gamma=\limsup_{j\to\infty}
\frac{p_{j+1}-p_j}{(\log p_j)^\gamma}.
$$
If $C_\gamma<\infty$, then
$$
\limsup_{k\to\infty}\frac{f(k)}{k^{\gamma/(1+\gamma)}}
\le (2^\gamma C_\gamma)^{1/(1+\gamma)}.
$$
In particular, Cramér's $O((\log p_j)^2)$ prime-gap conjecture [2] together with $abc$ gives $f(k)=O(k^{2/3})$.

## Proof

Let $n,n+1,\ldots,n+L-1$ be a $k$-smooth run with $n>k$, and take $L\ge2$. The Sylvester–Schur theorem gives $L<k$ [1, 5]. For any fixed $\varepsilon>0$, classical $abc$ [4] applied to $1+(n+2i)=n+2i+1$ for each of the $\lfloor L/2\rfloor$ disjoint pairs gives
$$
\left\lfloor L/2\right\rfloor\log n
\le (1+\varepsilon)
\sum_{j=0}^{L-1}\log\operatorname{rad}(n+j)+O_\varepsilon(L).
$$
A prime $p\le k$ occurs in at most $1+L/p$ of the entries if $p\le L$, and at most one if $p>L$. Since no larger prime occurs,
$$
\sum_{j=0}^{L-1}\log\operatorname{rad}(n+j)
\le \vartheta(k)+L\sum_{p\le L}\frac{\log p}{p}
=\vartheta(k)+O(L\log(2L)),
$$
where $\vartheta(k)=\sum_{p\le k}\log p\sim k$ by the prime number theorem. The bound for the weighted sum follows by partial summation. Consequently $\log n=O_\varepsilon(k/L+\log k)$.

The entire run is prime-free. The consecutive primes on either side enclose at least $L$ integers and the lower prime is below $n$. Therefore $L\le (C_\gamma+\varepsilon)(\log n)^\gamma$ for all large $k$; the lower bracketing prime tends to infinity since $n>k$. The last two estimates give
$$
L=O_{\varepsilon,\gamma}\bigl(k^{\gamma/(1+\gamma)}+(\log k)^\gamma\bigr):
$$
if $k/L\ge\log k$, solve the resulting inequality for $L$; otherwise use the logarithmic term. Along a sequence on which $L/k^{\gamma/(1+\gamma)}$ stays bounded away from zero, $L\to\infty$, $L\log(2L)=o(k)$, and the original $abc$ estimate improves to
$$
\log n\le (2+2\varepsilon+o(1))\,\frac{k}{L}.
$$
Substitution in the prime-gap bound gives the stated upper limit on letting $\varepsilon\downarrow0$. A sequence with vanishing normalized length already satisfies it. Finally $f(k)$ is one more than the maximum run length. $\square$

The factor two comes from averaging $abc$ across disjoint adjacent pairs. A bound on prime gaps alone controls the run in terms of its starting height $n$, not the smoothness cutoff $k$. The averaging step supplies the missing connection.

## References

1. P. Erdős, [On consecutive integers](https://combinatorica.hu/~p_erdos/1955-04.pdf), *Nieuw Arch. Wisk.* (3) **3** (1955), 124–128. [Problem 961](https://www.erdosproblems.com/961).
2. H. Cramér, [On the order of magnitude of the difference between consecutive prime numbers](https://doi.org/10.4064/aa-2-1-23-46), *Acta Arith.* **2** (1936), 23–46.
3. K. Ramachandra and T. N. Shorey, [On gaps between numbers with a large prime factor](https://doi.org/10.4064/aa-24-1-99-111), *Acta Arith.* **24** (1973), 99–111.
4. A. Granville and T. J. Tucker, [It's as easy as abc](https://www.ams.org/notices/200210/fea-granville.pdf), *Notices Amer. Math. Soc.* **49** (2002), 1224–1231.
5. M. Bauer and M. A. Bennett, [Prime factors of consecutive integers](https://doi.org/10.1090/S0025-5718-08-02134-0), *Math. Comp.* **77** (2008), 2455–2459.

## AI Usage

OpenAI Dot developed the argument and drafted the note as part of OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.
