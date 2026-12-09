# Long Runs with Distinct Divisor Counts

## Abstract

Let $F(x)$ be the largest length of a consecutive block below $x$ whose divisor counts are pairwise distinct. We prove that
$F(x)\ge(\pi^2/3-o(1))\log x/((\log\log x)^3\log\log\log x)$.
We encode each position by a product obtained from an odd-prime partition and enforce the product in the odd part of its divisor count. This proves a lower bound for Erdős Problem 945. The question of a polylogarithmic upper bound remains open.

## Theorem

With $\tau(m)$ denoting the number of positive divisors of $m$, put
$$
F(x)=\max\{k:\exists n\ge0,\ n+k\le x,\ 
\tau(n+1),\ldots,\tau(n+k)\text{ pairwise distinct}\}.
$$
Then
$$
\liminf_{x\to\infty}
\frac{F(x)(\log\log x)^3\log\log\log x}{\log x}
\ \ge\ \frac{\pi^2}{3}.
$$
Erdős and Mirsky [1, Theorem V] proved
$F(x)\gg\sqrt{\log x}/\log\log x$. Their proof forces a separate prime factor in each divisor count. Erdős [2, p. 66] noted that their method could reach $(\log x)^{1-\varepsilon}$. Here we use products as labels instead. The encoding uses the same prime-power identity that appears in the $B$-numbers of [1, §1].

## Proof

Fix $\varepsilon>0$ and a large integer $k$. Set $W=16k$,
$L=\log k$ and
$$
S=\left\lceil (1+\varepsilon)\frac{3}{2\pi^2} L^2\log L\right\rceil .
$$
Write $Q(S)$ for the number of partitions of $S$ into odd primes, with repetitions allowed. The Hardy–Ramanujan asymptotic in the form recorded in [3, p. 1] is
$$
\log Q(S)\sim 2\pi\sqrt{\frac{S}{3\log S}}.
$$
Since $\log S\sim2\log L$, it follows that $\log Q(S)\sim\sqrt{1+\varepsilon}\,L$, hence there are more than $k$ distinct products of parts. Distinct partitions yield distinct products by unique factorization.

For each prime $p\le W$, impose $n\equiv0\pmod{p^{e_p}}$ for the least $e_p$ with $p^{e_p}>k$. This fixes the part of $n+i$ supported on these primes to be exactly $i$, for every $1\le i\le k$. Write $b_i$ for the odd part of $\tau(i)$. At the $i$th position choose a product $v_i$ from the partition dictionary so that $b_iv_i$ differs from every earlier label. Each earlier label rules out at most one product, so the greedy choice is possible.

For each occurrence of a prime part $q$ in the chosen partition at position $i$, use a new prime $p>W$ and impose
$$
n+i\equiv p^{q-1}\pmod{p^q}.
$$
The contribution to $\tau(n+i)$ is then $q$, and $p$ divides no other member of the block. All moduli are coprime. There are at most $kS/3$ new primes, so by the prime number theorem they can all be chosen below $k(\log k)^{O(1)}$. Their maximum logarithm is at most $(1+o(1))L$. If $M$ is the complete CRT modulus, its small-prime part costs
$\sum_{p\le W}e_p\log p\le \pi(k)\log k+\sum_{p\le W}\log p=O(k)$.
For the other part, the exponents sum to $S$ at each position. Consequently
$$
\log M\le (1+o(1))k S L .
$$

Take the CRT representative $0\le a<M$, and put $n=a+tM$ with
$0\le t<T=100k^2M$. We discard every $t$ for which some $n+i$ is divisible by $p^2$ with $p\nmid M$. Such a prime satisfies $W<p\le\sqrt{MT+k}$. For each $(i,p)$ the excluded $t$ occupy a single class modulo $p^2$, so the number of excluded translates is at most
$$
kT\sum_{m>W}m^{-2}+k\sqrt{MT+k}
\le T/16+(1/10+o(1))T<T.
$$
In a surviving block, all unforced primes have valuation one. They contribute only powers of two to the divisor count. Thus its odd parts are exactly the pairwise distinct $b_iv_i$.

Finally $n+k\le MT+k$ and
$$
\log(MT+k)
\le (1+\varepsilon+o(1))\frac{3}{\pi^2}
       k(\log k)^3\log\log k .
$$
For each sufficiently large $x$, take $k$ to be the integer part of
$\frac{\pi^2}{3(1+2\varepsilon)}\frac{\log x}{(\log\log x)^3\log\log\log x}$.
Then $\log k\sim\log\log x$ and the constructed block ends below $x$. Letting $\varepsilon$ tend to zero proves the theorem.

## AI Usage

OpenAI Dot developed the odd-prime partition construction, checked the bounds, and drafted this note as part of OpenSmallProblems.

## References

1. P. Erdős and L. Mirsky, The distribution of values of the divisor function $d(n)$, *Proc. London Math. Soc.* (3) **2** (1952), 257–271. [DOI](https://doi.org/10.1112/plms/s3-2.1.257).
2. P. Erdős, Some problems and results in number theory, in *Number Theory and Combinatorics, Japan 1984*, World Scientific, 1985, 65–87. [Paper](https://www.renyi.hu/~p_erdos/1985-32.pdf#page=2).
3. L. Mutafchiev, A note on Goldbach partitions of large even integers, *Electron. J. Combin.* **22** (2015), P1.40. [DOI](https://doi.org/10.37236/4542).
4. T. F. Bloom, [Erdős Problem 945](https://www.erdosproblems.com/945).
