# How rare are Erdős's prime-factor barriers?

Alexey Kravatskiy · 8 December 2026

Let $f$ be $\omega$ or $\Omega$, the number of prime factors counted without or with multiplicity. For fixed $\varepsilon>0$ call $n$ a barrier if $\varepsilon f(n-j)\le j$ for every $1\le j<n$. Erdős asked whether such barriers are infinite for $\omega$ at $\varepsilon=1$ and raised the analogous question for $\Omega$ [1]. These are two forms of [Erdős #413](https://www.erdosproblems.com/413).

**Theorem.** The number of barriers up to $x$ is at most
$$
x\exp\bigl[-(\varepsilon/4+o(1))(\log\log x)^2\bigr].
$$
The coefficient $\varepsilon/4$ is exact in the following small-prime relaxation. Write $L=\log\log x$, $m=\lfloor\varepsilon L\rfloor$, and let $\mathcal P$ be the primes in $(m^4,x^{1/(1000(1+\varepsilon)L^2)}]$. Among integers $m<n\le x$, the proportion satisfying
$$
\#\{p\in\mathcal P:p\mid n-j\}\le \lfloor j/\varepsilon\rfloor
\qquad(1\le j\le m)
$$
is $\exp[-(\varepsilon/4+o(1))L^2]$.

This upper bound does not answer the infinitude question at $\varepsilon=1$. Lau [2, Theorem 1.3] proves that infinitely many $N$ satisfy $\Omega(N-j)\le C\log j$ for $2\le j<N$. Taking $n=N-1$ gives infinitely many barriers for every $0<\varepsilon\le 1/(C\log 2)$, even for $\Omega$.

## 1. Upper bound

We take $x$ integral. Set $X_j(n)=\#\{p\in\mathcal P:p\mid n-j\}$, $z_j=j/(\varepsilon L)$, and $S=\sum_{j=1}^m(1-z_j)$. Each prime $p\in\mathcal P$ can divide at most one of the $m$ shifts, since $p>m$. Let $w_p(n)=1-z_j$ if $n\equiv j\pmod p$, $1\le j\le m$, and let it be zero otherwise. Then
$$
W(n):=\prod_{p\in\mathcal P}(1-w_p(n))
      =\prod_{j=1}^m z_j^{X_j(n)}.
$$
On the relaxed event, $W(n)\ge\prod_{j=1}^m z_j^{j/\varepsilon}$, since $0<z_j\le1$.

Truncate the product expansion after the smallest even integer $r\ge100(1+\varepsilon)L^2$. This gives a pointwise upper bound by Bonferroni, applied to independent Bernoulli variables with probabilities $w_p(n)$ at fixed $n$. For any term involving $h\le r$ distinct primes, the Chinese remainder theorem replaces its average over $1\le n\le x$ by the product of the averages $S/p$, with error at most $m^h/x$. With $y=x^{1/(1000(1+\varepsilon)L^2)}$, the sum of these errors is at most $(r+1)(my)^r/x=x^{-9/10+o(1)}$.

In the independent product, the truncation is at most the full product plus the elementary symmetric sum of degree $r+1$ in the numbers $S/p$. Thus
$$
\frac1x\sum_{n\le x}W(n)
\le e^{-\lambda}+
\frac{\lambda^{r+1}}{(r+1)!}+x^{-9/10+o(1)},
\qquad
\lambda=S\sum_{p\in\mathcal P}\frac1p .
$$
Mertens' theorem [3] gives $\sum_{p\in\mathcal P}1/p=L+O_\varepsilon(\log L)$, so $\lambda=(\varepsilon/2+o(1))L^2$. The factorial term is $o(e^{-\lambda})$ by $k!\ge(k/e)^k$. Finally,
$$
-\sum_{j=1}^m (j/\varepsilon)\log z_j
=(\varepsilon/4+o(1))L^2,
$$
by the Riemann sum for $\int_0^1 -u\log u\,du=1/4$. Dividing the mean bound by the pointwise lower bound for $W$ proves the upper bound. True barriers with $n>m$ are a subset of the relaxed event, and the first $m$ integers are negligible at this scale.

## 2. A matching lower bound after truncation

Set $k_j=\lfloor j/\varepsilon\rfloor$ and $K=\sum_j k_j=\varepsilon L^2/2+O_\varepsilon(L)$. It suffices to count the exact vector $X_j=k_j$. First use the model in which independently for each $p\in\mathcal P$ we choose any of the $m$ labels with probability $1/p$ each, or choose the empty label with probability $1-m/p$. Write
$$
D=\prod_{p\in\mathcal P}(1-m/p),\qquad
R=\sum_{p\in\mathcal P}\frac1{p-m}.
$$
The probability of the exact vector is
$$
D\frac{R^K}{\prod_j k_j!}\,
\Pr\{\text{all }K\text{ draws are distinct}\},
$$
where the draws are independent and choose prime $p$ with probability $1/(R(p-m))$. This follows by assigning distinct primes to the $K$ labeled slots and removing the $\prod_j k_j!$ orderings within each label.

The probability of a collision is $O(K^2/(R^2m^4))=o(1)$, by summing $(p-m)^{-2}$ over integers above $m^4$. Also $R=L+O_\varepsilon(\log L)$ and $\log D=-(\varepsilon+o(1))L^2$. Stirling's formula, with total error $O_\varepsilon(L\log L)$ after summing over labels, gives
$$
\log\frac{R^K}{\prod_j k_j!}
=(3\varepsilon/4+o(1))L^2.
$$
The coefficient is $\varepsilon\int_0^1 u(1-\log u)\,du=3\varepsilon/4$. Thus the exact vector has probability $\exp[-(\varepsilon/4+o(1))L^2]$ in the independent model.

To transfer it to the integers, fix disjoint sets of $k_j$ primes required to display each label $j$, and forbid any nonempty labels at all other primes. Sum the two adjacent Bonferroni truncations for this exclusion, of orders $r-1$ and $r$, over all choices of the prescribed sets. The untruncated sum is exactly the indicator of the target vector: it counts each successful integer once. Every term in the truncated sum constrains $K+h$ primes with $h\le r$. A prescribed label specifies one residue and each of the $h$ extra primes permits $m$ residues. The total normalized CRT error is therefore at most $(r+1)(my)^{K+r}/x$, which is $O(x^{-4/5})$.

For the independent model, the total probability of all choices of the prescribed sets, without the exclusion at other primes, is at most
$$
\prod_j\frac{(\sum_{p\in\mathcal P}p^{-1})^{k_j}}{k_j!}
\le e^{\Lambda},\qquad \Lambda=m\sum_{p\in\mathcal P}p^{-1}.
$$
For each choice, the gap between the two truncations for the remaining primes is at most $\Lambda^r/r!$. Thus the aggregate error is bounded by $e^\Lambda\Lambda^r/r!$, which is less than $\exp[-2(1+\varepsilon)L^2]$ since $\Lambda=(\varepsilon+o(1))L^2$ and $r\ge100(1+\varepsilon)L^2$. Omitting $n\le m$ costs at most $m/x$. This proves the matching lower bound for the relaxation.

## AI Usage

OpenAI Dot developed the proof and checked the arithmetic transfer against exact residue counts.

## References

1. P. Erdős, [Some unconventional problems in number theory](https://www.renyi.hu/~p_erdos/1979-23.pdf), *Acta Math. Acad. Sci. Hungar.* **33** (1979), 71–80, §1.
2. C. F. Lau, [On the number of prime factors of consecutive integers](https://arxiv.org/abs/2604.15042v3), arXiv:2604.15042v3 (2026).
3. F. Mertens, [Ein Beitrag zur analytischen Zahlentheorie](https://doi.org/10.1515/crll.1874.78.46), *J. Reine Angew. Math.* **78** (1874), 46–62.
