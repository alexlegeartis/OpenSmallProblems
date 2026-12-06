# Periodic tails in star-binary expansions

**Author:** Alexey Kravatskiy.

**Status:** unconditional result. **Date:** 2026-12-04.

A star-binary expansion assigns weight $n/2^n$, instead of $2^{-n}$, to the digit in position $n$. Borwein and Loring asked whether every rational in the represented interval has a periodic star-binary expansion, and singled out $1/3$ after computing a million digits of its canonical expansion [1, p. 391]. We show that no expansion of $1/3$ is eventually periodic. The obstruction applies to all reduced denominators whose odd part is squarefree and greater than one.

## Statement

**Theorem.** Let $x=\sum_{n\geq1}n b_n2^{-n}$, where $b_n\in\{0,1\}$. Suppose the digit sequence is eventually periodic and $x$ is not dyadic (its reduced denominator is not a power of two). Then the reduced denominator of $x$ is divisible by the square of an odd prime.

The restriction to rational inputs in the question is meaningful: every $x\in[0,2]$ has a star-binary expansion. Indeed, after position $n$ the remaining weights sum to $(n+2)2^{-n}$. This is at least the weight $n2^{-n}$ at position $n$, so the ranges for choosing 0 and 1 overlap. Starting at position 1, choose each digit so the residual lies between zero and the sum of the remaining weights. That sum tends to zero.

## Proof

A constant tail gives a dyadic number. For a nonconstant periodic tail, write $N$ for the number of digits before it and $c_1,\ldots,c_L$ for its shortest period. Set
$$
D=2^L-1,\qquad A=\sum_{j=1}^L c_j2^{L-j},
\qquad B=\sum_{j=1}^L j c_j2^{L-j}.
$$
Write $y=A/D=a/d$ in lowest terms. This is the ordinary binary value of the repeating block. We have $1<d\mid D$: a nonconstant repeated block has $0<A<D$. In particular $d$ is odd. The usual binary long division gives $L=\operatorname{ord}_d(2)$, since the remainder first returns to its initial value precisely when $2^L\equiv1\pmod d$.

Summing the repeated blocks, using the geometric series and its first moment, gives
$$
x=P_N+2^{-N}\left(Ny+\frac{B}{D}+\frac{LA}{D^2}\right),
\qquad P_N=\sum_{n=1}^N n b_n2^{-n}.
$$
Let $p$ be the largest prime divisor of $d$ and put $e=v_p(d)$. The order $L$ is the least common multiple of the orders modulo the prime powers dividing $d$. The order modulo $r^f$ divides $r^{f-1}(r-1)$. If $r<p$ this has no factor $p$; for $r=p$ its $p$-valuation is $e-1$. Hence $v_p(L)\le e-1$.

Since $v_p(A)=v_p(D)-e$, the last term in parentheses has valuation
$$
v_p\!\left(\frac{LA}{D^2}\right)=v_p(L)-v_p(D)-e<-v_p(D).
$$
The other terms in parentheses have valuation at least $-v_p(D)$. The strictly lowest valuation cannot cancel. Multiplication by $2^{-N}$ and addition of the dyadic rational $P_N$ leave it unchanged. Since $v_p(D)\ge e\ge1$, we have $v_p(x)\le -2$, as required.

In fact, writing $\ell=\operatorname{ord}_p(2)$, the usual odd-prime lifting-the-exponent formula gives
$$
-v_p(x)=e+v_p(2^\ell-1).
$$
This identifies a specific square divisor of the reduced denominator, not merely the nonexistence of a period for the greedy expansion.

## Scope

The result answers the periodicity question on p. 391 of [1]. It does not determine the number of aperiodic expansions of a rational, or settle the other questions collected as Erdős Problem 261.

## Reference

[1] P. B. Borwein and T. A. Loring, [*Some questions of Erdős and Graham on numbers of the form $\sum g_n/2^{g_n}$*](https://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf), Mathematics of Computation **54** (1990), 377–394, especially p. 391.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.
