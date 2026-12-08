# Asymptotic Equality with Balanced Prime Mass in an Erdős–Szemerédi Problem

Alexey Kravatskiy, 8 December 2026

For a set of primes $Q$, let $A_Q(x)$ count the positive integers at most $x$ whose prime factors all belong to $Q$, including $1$. Also write $H_Q(x)=\sum_{p\le x,\ p\in Q}1/p$.

Erdős and Szemerédi asked whether $A_Q(x)A_R(x)\le (1+o(1))x^2/\log x$ for disjoint prime sets $Q,R$, then asked whether asymptotic equality can occur only if $\min\{H_Q(x),H_R(x)\}\to0$. The two statements appear in and after (21) of their March 1975 Stanford report, printed p. 9, and their 1976 journal paper, p. 423. The examples below refute the necessity of vanishing harmonic mass; they do not resolve the upper bound in (21).

**Theorem.** Fix $0<\alpha<1$. For every sufficiently large $x$ there is a partition $Q_x\sqcup R_x$ of the primes for which
$$
\frac{A_{Q_x}(x)A_{R_x}(x)\log x}{x^2}\to1,\qquad
\frac{H_{Q_x}(x)}{\log\log x}\to\alpha,\qquad
\frac{H_{R_x}(x)}{\log\log x}\to1-\alpha
\quad(x\to\infty).
$$
There is also a single fixed partition $Q\sqcup R$ for which these three limits hold along a common sequence $x_j\to\infty$.

**Proof.** Fix $\beta$ with $\alpha<\beta<1$ and put $y=\exp((\log x)^\alpha)$ and $t=\exp((\log x)^\beta)$. For any subset $S$ of the primes at most $y$, assign $S$ and all primes greater than $x/t$ to $Q_x$, with the remaining primes in $R_x$. Set $U=\prod_{p\in S}(1-1/p)^{-1}$. Uniformly in $S$ we show
$$
A_{Q_x}(x)\sim \frac{xU}{\log x},
\qquad
A_{R_x}(x)\sim \frac{x}{U}.
\tag{1}
$$

An integer is $S$-smooth if all its prime factors belong to $S$. Euler products give $\sum_{m\ S\text{-smooth}}1/m=U$ and
$$
\sum_{m\ S\text{-smooth}}\frac{\log m}{m}
=U\sum_{p\in S}\frac{\log p}{p-1}=O(U\log y).
$$
The prime number theorem and partial summation give the last bound. In particular the harmonic mass above $\sqrt t$ is $o(U)$. The number of $S$-smooth integers at most $x$ is $O(Ux\exp(-\log x/\log y))=o(xU/\log x)$: use Rankin's bound with $\sigma=1-1/\log y$ and note that $\prod_{p\in S}(1-p^{-\sigma})^{-1}=O(U)$, since the logarithm of its ratio to $U$ is $O(\sum_{p\le y}(\log p)/(p\log y))=O(1)$.

Any other integer counted by $A_{Q_x}(x)$ is uniquely $mp$ with $m\le t$ $S$-smooth and $p>x/t$, since $x/t>\sqrt x$. The prime number theorem gives $\pi(x/m)=(1+o(1))x/(m\log x)$ uniformly for $m\le t$. For an upper bound sum this over $m\le t$. For a lower bound sum only over $m\le\sqrt t$, and subtract at most $\sqrt t\,\pi(x/t)=O(x/(\sqrt t\log x))$ for primes below the cutoff. This proves the first estimate in (1).

To count $R_x$, first count integers with no prime factor in $S$. Choose $k=\lceil(\log\log x)^2\rceil$. Bonferroni inequalities with adjacent truncations at $k,k+1$ give $x/U+o(x/U)$ uniformly in $S$. Indeed, the total floor error is $O((k+2)y^{k+1})=x^{o(1)}$. Replacing the truncated main term by the full Euler product gives error at most $x\sum_{r>k} H^r/r!$, where $H=\sum_{p\in S}1/p\le\log\log x+O(1)$ by Mertens' theorem. This error is $o(x/\log x)$, since the ratio of successive terms in the displayed tail is $o(1)$ and $r!\ge(r/e)^r$. Also $U=O(\log y)$ by Mertens' product theorem. Finally, the number of these integers divisible by a prime greater than $x/t$ is at most
$$
O\!\left(\frac{x}{\log x}\right)
\sum_{\substack{m\le t\\m\ \text{has no factor in } S}}\frac1m
\le O\!\left(\frac{x}{\log x}\right)
\prod_{\substack{p\le t\\p\notin S}}(1-1/p)^{-1}
=O\!\left(\frac{x\log t}{U\log x}\right)
=o(x/U).
$$
This proves (1).

For the partitions depending on $x$, take $S$ to be all primes at most $y$. Since $\sum_{x/t<p\le x}1/p=o(1)$ by Mertens' theorem, $H_{Q_x}(x)=\log\log y+O(1)$. The first assertion follows. For a single partition, choose $x_j$ increasing so rapidly that $y_j=\exp((\log x_j)^\alpha)>x_{j-1}$ and $\log\log x_{j-1}=o(\log\log x_j)$. At stage $j$, keep the colors of primes at most $x_{j-1}$, put all uncolored primes up to $y_j$ on the $Q$ side, put $(y_j,x_j/t_j]$ on the $R$ side, and put $(x_j/t_j,x_j]$ on the $Q$ side. At $x_j$ the actual set $S$ on the $Q$ side up to $y_j$ can differ from all primes up to $y_j$ only at primes at most $x_{j-1}$; this costs $o(\log\log x_j)$ in harmonic mass. The product estimate (1) applies to this $S$, since no later assignment changes the counts at $x_j$. ∎

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. P. Erdős and E. Szemerédi, [*On Multiplicative Representations of Integers*](https://ftpmirror.your.org/pub/misc/bitsavers/pdf/stanford/Stanford_CS_TR_Collection_2025-12-12/OCR/CS-TR-75-485-ocr.pdf#page=12), Stanford University Computer Science Department, report STAN-CS-75-485, March 1975, p. 9, equation (21) and the following paragraph.
2. P. Erdős and E. Szemerédi, [*On multiplicative representations of integers*](https://www.renyi.hu/~p_erdos/1976-24.pdf#page=6), *Journal of the Australian Mathematical Society* **21** (1976), 418–427, specifically p. 423. [DOI: 10.1017/S144678870001925X](https://doi.org/10.1017/S144678870001925X).
