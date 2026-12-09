## Abstract

Assume the classical \(abc\) conjecture and that consecutive primes satisfy \(p_{j+1}-p_j\le(C+o(1))(\log p_j)^\gamma\), with \(C,\gamma>0\). We show that a prime-free block of \(m\) consecutive integers starting at \(a\ge m\) has a prime factor at least \((C^{-1/\gamma}-o(1))m^{1+1/\gamma}\). This bounds the maximal run of \(y\)-smooth integers above \(y\) by \((C^{1/(1+\gamma)}+o(1))y^{\gamma/(1+\gamma)}\), sharpening the constant in our first version. For \(\gamma=2\) it also implies the binomial prime-factor conjecture in Erdős problem 683.

## Results

Write \(P(u)\) for the largest prime factor of an integer \(u>1\), and put \(P(1)=1\). Let \(f(y)\), for integer \(y\ge2\), be the least \(m\) for which every block of \(m\) consecutive integers above \(y\) contains a number with a prime factor greater than \(y\). Erdős [1] asked about \(f\) and suggested a logarithmic scale. In the notation of the abstract, we obtain
\[
 \limsup_{y\to\infty}\frac{f(y)}{y^{\gamma/(1+\gamma)}}
 \le C^{1/(1+\gamma)}.
\]
For \(n\ge2k\), uniformly in \(n\) as \(k\to\infty\), we obtain
\[
 P\!\left(\binom nk\right)\ge
 \min\left(n-k+1,\,(C^{-1/\gamma}-o(1))\,k^{1+1/\gamma}\right).
\]
In particular the upper-bound part of Cramér's conjecture [2], with an unspecified finite constant, gives an affirmative conditional answer to Erdős problem 683 [5]. The improved constant concerns the output of this argument, not an asserted asymptotic for \(f\).

## Proof

We use classical \(abc\) in its usual form: for every \(\varepsilon>0\), coprime positive integers \(u+v=w\) satisfy \(w\ll_\varepsilon \operatorname{rad}(uvw)^{1+\varepsilon}\) [6].

Let \(I=\{a,\ldots,a+m-1\}\) be prime-free, with \(a\ge m\), and let \(y=P(\prod_{i\in I}i)\). The last prime \(q<a\) tends to infinity as \(m\to\infty\). Its successor is at least \(a+m\). Thus
\[
 m\le (C+o(1))(\log q)^\gamma\le (C+o(1))(\log a)^\gamma.
\]
In particular \(\log a\gg m^{1/\gamma}\).

For fixed \(\ell\ge2\) and \(\delta>0\), Shorey and Tijdeman [3, Theorem 8.1(b)] show under classical \(abc\) that the logarithm of the radical of each \(\ell\)-term subblock is at least \((\ell-1-\delta)\log a-O_{\ell,\delta}(1)\). Use \(\lfloor m/\ell\rfloor\) disjoint subblocks. Any prime \(p\) counted in more than one subblock divides an entry in each, so its extra occurrences number at most \(\lfloor(m-1)/p\rfloor\). Only \(p\le m\) can repeat. By partial summation from the prime number theorem, their total contribution is \(O(m\log m)\). Hence
\[
 \vartheta(y)\ge
 \log\operatorname{rad}\!\left(\prod_{i\in I}i\right)
 \ge \left\lfloor\frac m\ell\right\rfloor
      \big((\ell-1-\delta)\log a-O_{\ell,\delta}(1)\big)-O(m\log m).
\]
First let \(m\to\infty\) with \(\ell\) fixed, then let \(\ell\to\infty\). Since \(\log a\gg m^{1/\gamma}\), the error is \(o(m\log a)\). The prime number theorem gives \(\vartheta(y)\sim y\), and therefore \(y\ge(1-o(1))m\log a\). Combined with the gap inequality this proves the block estimate in the abstract. The use of fixed longer blocks is what replaces the factor \(2\) from disjoint adjacent pairs. For comparison, [3, Theorem 8.2] already obtains the coefficient \(1/2-o(1)\) in the lower bound \(P(\prod_{i\in I}i)\ge(1/2-o(1))m\log a\) in the regime \(a>m^{3/2}\).

A \(y\)-smooth block above \(y\) is prime-free and has length less than \(y\) by Sylvester–Schur [4]. Inverting the block estimate proves the bound for \(f(y)\), which is one more than the longest run. For the binomial coefficient take \(a=n-k+1,\ m=k\). If the numerator block contains a prime, it is at least \(a>k\), so it survives division by \(k!\). If there is no prime, the block estimate supplies a prime divisor greater than \(k\) for all sufficiently large \(k\), which again survives the denominator. With \(\gamma=2\) the resulting inequality implies \(P(\binom nk)\ge \min(n-k+1,k^{1+c})\) for any \(0<c<1/2\) and sufficiently large \(k\). Shrink \(c\) so \(k^{1+c}\le k+1\) for the finitely many smaller \(k\ge2\) and use Sylvester–Schur there. For \(k<n<2k\) apply it to \(\binom n{n-k}\) to get \(P(\binom nk)\ge n-k+1\). The cases \(k=1\) and \(k=n\) are immediate under the stated convention.

## AI Usage

OpenAI Dot developed the argument and drafted the note as part of OpenSmallProblems. Alexey Kravatskiy directs the project and curates the results.

## References

[1] P. Erdős, [On consecutive integers](https://combinatorica.hu/~p_erdos/1955-04.pdf), *Nieuw Arch. Wisk.* (3) **3** (1955), 124–128. [Problem 961](https://www.erdosproblems.com/961).

[2] H. Cramér, [On the order of magnitude of the difference between consecutive prime numbers](https://doi.org/10.4064/aa-2-1-23-46), *Acta Arith.* **2** (1936), 23–46.

[3] T. N. Shorey and R. Tijdeman, [Arithmetic properties of blocks of consecutive integers](https://arxiv.org/abs/1612.05438), in *From Arithmetic to Zeta-Functions*, Springer, 2016, 455–471.

[4] M. Bauer and M. A. Bennett, [Prime factors of consecutive integers](https://doi.org/10.1090/S0025-5718-08-02134-0), *Math. Comp.* **77** (2008), 2455–2459.

[5] T. F. Bloom, [Erdős Problem 683](https://www.erdosproblems.com/683), *Erdős Problems*, accessed 9 December 2026.

[6] A. Granville and T. J. Tucker, [It’s as easy as abc](https://www.ams.org/notices/200210/fea-granville.pdf), *Notices Amer. Math. Soc.* **49** (2002), 1224–1231.
