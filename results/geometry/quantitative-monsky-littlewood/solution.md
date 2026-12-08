# A Littlewood-Polynomial Bound for the Quantitative Monsky Problem

**Author:** Alexey Kravatskiy.  
**Date:** 8 December 2026.

## Abstract

Let \(\Delta(N)\) be the infimum of \(\max_i A_i-\min_i A_i\) over nondegenerate triangle dissections of a square of area 1 into an odd number \(N\) of pieces. Then
\[
\Delta(N)\le \exp\!\left[-\frac{15}{\log 240}(\log N)^2+O(\log N\log\log N)\right]\quad(N\to\infty,\ N\ {\rm odd}).
\]
The logarithms are natural. The coefficient \(15/\log 240\simeq 2.73691\) improves the previously guaranteed coefficient \(1/\log 2\). We combine a sign block with ten vanishing moments, an exact closure correction for the resulting strip dissection, and a Laplace transform bound. The dissections allow T-junctions.

## 1. Geometric closure and exact correction

Use the construction of Labbé, Rote and Ziegler [1, §7.3, Figs. 17–18 and (9)]. For fixed odd \(n\ge 7\), the cap triangle along \(y=1\) with lower right vertex \((1,1-2/n)\) has area \(1/n\). The rails of its remaining trapezoid are \(y=0\) and \(y=1-2x/n\), meeting at \(O=(n/2,0)\). Start from the square's left edge and make \(M=n-1\) consecutive rail cuts. At step \(i\), retain the old endpoint on one rail and move the endpoint on the rail selected by \(s_i\in\{\pm1\}\), making triangle area \(a_i>0\). If \(A_i=\sum_{\ell=1}^i a_\ell\), the endpoint's distance from \(O\), measured along its own rail, is multiplied by \((n/4-A_i)/(n/4-A_{i-1})\), since the big left triangle to \(O\) has area \(n/4\). Dimensions of the two rail vectors cancel, so the last transversal is vertical iff
\[
T=\sum_{i=1}^M s_i\log((n/4-A_i)/(n/4-A_{i-1}))=0.
\]
Under \(\sum a_i=(n-1)/n\), this transversal is then the square's right edge, since both remaining relative distances are positive and their product is \((1-2/n)^2\); equivalently integrate trapezoid area as a strictly increasing function of vertical right-boundary abscissa up to \(O\). All intermediate cuts lie to its left (each rail coordinate advances monotonically) and no triangle degenerates.

For paired signs \(s_{2j}=-s_{2j-1}\), set \(a_i=1/n+s_i\epsilon\). Then the even partial sums do not move, while \(A_i=i/n+s_i\epsilon\) for odd \(i\). Differentiating the exact logarithm,
\[
T'(\epsilon)=-2\sum_{\substack{1\le i\le M-1\\i\ {\rm odd}}}(n/4-i/n-s_i\epsilon)^{-1}\le -4(n-1)/n
\quad(|\epsilon|\le1/(2n)).
\]
All denominators are positive and less than \(n/4\). For \(a=n^2/4\), each paired contribution to \(T(0)\) is (up to sign) the second finite difference of \(\log(a-x)\), magnitude at most \((a-M)^{-2}\) by integrating its second derivative over the unit square. Hence \(|T(0)|\le M/[2(a-M)^2]<2(n-1)/n^2\) for all \(n\ge7\), where \(a-M>n/2\). The unique root in \([-1/(2n),1/(2n)]\) exists by the intermediate value theorem. Its area range \(R_n=2|\epsilon|\) satisfies \(R_n\le n|T(0)|/[2(n-1)]\). This exact derivative avoids relying on the final approximate prefactor in LRZ (11).

## 2. Closure integral and product bound

For \(\tilde P(X)=\sum_{i=1}^M s_iX^{i-1}\) and \(a=n^2/4>M\), the real-log identity (integrate \(1/u\) over each unit parameter interval and express \(1/u=\int_0^\infty e^{-ut}\,dt\)) gives
\[
T(0)=-\int_0^\infty e^{-at}(e^t-1)\tilde P(e^t)\,\frac{dt}{t}.
\]
Let \(P(X)\) be any Littlewood block of length \(L\) with \(P(X)=(1-X)^k Q(X)\), \(Q\) integral, \(C=\sum_i|[X^i]Q|\). Order at least \(k\) suffices. For \(r\ge1\),
\[
\tilde P_r(X)=(1-X)\prod_{j=0}^{r-1}P(X^{2L^j}),
\qquad M=2L^r,\ \ n_r=M+1 .
\]
Uniqueness of base-\(L\) digits gives exactly \(M\) coefficients in \(\{-1,1\}\), arranged in adjacent opposite-sign pairs. For \(v\ge0\), \(|P(e^v)|\le C v^k e^{(L-1)v}\), since \(e^v-1\le ve^v\) and \(\deg Q\le L-1-k\). Multiplying factors and using \(1+\sum_j 2(L-1)L^j=M-1\) gives
\[
|\tilde P_r(e^t)|\le C^r2^{kr}L^{kr(r-1)/2} t^{kr+1}e^{(M-1)t}.
\]
So using \(e^t-1\le te^t\) and the Gamma integral,
\[
|T(0)|\le C^r2^{kr}L^{kr(r-1)/2}\frac{(kr+1)!}{(n_r^2/4-(n_r-1))^{kr+2}}.
\]
This is an exact real/rational upper bound, not an asymptotic truncation.

## 3. The length-240 block and all odd \(N\), and comparison

Use the published theorem of Buhler, Golan, Pratt and Wagon [2], which states \(\min L_{10}=240\). Its arXiv v1 has **only** an order-9 witness at 240 and is not the source for order 10. Here only the published existence is used, not its minimality. A block-independent explicit constant is \(C\le \binom{L}{k+1}\) for \(k\ge1\): the coefficient of \(X^i\) in \((1-X)^{-k}P(X)\) has absolute value at most \(\sum_{j=0}^i \binom{k-1+j}{k-1}=\binom{k+i}{k}\); sum for \(i=0,\dots,L-1-k\). Use \(L=240,k=10,C=\binom{240}{11}\) for the theorem. A shorter block gives a separate, independently replayable example below.

For each odd \(N\ge481\), choose largest \(n_r=2\cdot240^r+1\le N\). Padding by \(N-n_r\) triangles uses [1, Lemma 7.1]: attach \((N-n_r)/2\) adjacent rectangular strips, each split into two triangles of area \(1/n_r\), then affinely rescale the rectangle back to the unit square. New areas are within the original min/max before rescaling, thus range has factor \(n_r/N\). Exact finite bound, for \(r=\lfloor\log_{240}((N-1)/2)\rfloor\), is
\[
\Delta(N)\le \frac{n_r^2}{2N(n_r-1)}
 \binom{240}{11}^{r}2^{10r}240^{5r(r-1)}
 \frac{(10r+1)!}{(n_r^2/4-(n_r-1))^{10r+2}} .
\]
Here \(r=(\log N)/\log240+O(1)\); cap and padding are finite dissection shapes, not claims for congruence classes only. Dominant log terms are \(+\tfrac{k}{2}(\log L)r^2-2k(\log L)r^2\); factorial and remaining contribute \(O(r\log r)\). Thus the general block coefficient is \(3k/(2\log L)\).

**A literal order-nine example.** The authors' arXiv version [3, Table 5] gives the order-9 \(L=192\) witness with left-half hexadecimal C1BE1E21CD63D295A7887A59. Read left to right (high bit first in every nibble), 1 corresponds to \(+1\), 0 to \(-1\); complete the 96-bit list by its reversed negation. Independent BigInt replay verifies moments 0 through 8 vanish, ninth equals \(4575367231303680\), and \(\|P/(1-X)^9\|_1=13797455208\). The accompanying exact checker also computes the rational closure ratio for \(r=1\), \(n=385\), independently bounding \(|\log(\mathrm{num}/\mathrm{den})|\) by \( |\mathrm{num}-\mathrm{den}|/\min(\mathrm{num},\mathrm{den})\) and comparing exactly to the bound and bisection bracket above. This block alone gives \(27/(2\log192)=2.56776260\ldots\); it is not responsible for the stronger 240-based theorem.

As a calibration, applying the same integral to the usual tensor Thue–Morse \(P(X)=\prod_{j=0}^{k-1}(1-X^{2^j})\) at \(M=2^k\) (already paired) yields
\[
\frac{2^{k(k-1)/2}k!}{a^{k+1}}\le |T(0)|\le
\frac{2^{k(k-1)/2}k!}{(a-M)^{k+1}}.
\]
Indeed its integrand has constant sign; rewrite \(e^t-1=e^t(1-e^{-t})\) and \(1-e^{bt}=-e^{bt}(1-e^{-bt})\), and use \(x e^{-x}\le1-e^{-x}\le x\). The exact root derivative is also \(4+O(1/n)\) in absolute value, so the Thue–Morse family with this correction gives the leading coefficient \(3/(2\log2)=2.16404256\ldots\), less than the new \(15/\log240\). This value is for the specified paired-area construction. Theorem 7.6 of [1] guarantees the coefficient \(1/\log 2\) explicitly; even the sharper coefficient for that particular construction is smaller than the one obtained here. The question of an upper bound exponential in \(N\) remains open.


## References

1. J.-P. Labbé, G. Rote, and G. M. Ziegler, [*Area difference bounds for dissections of a square into an odd number of triangles*](https://doi.org/10.1080/10586458.2018.1459961), Experimental Mathematics **29** (2020), 277–298. [Author manuscript](https://arxiv.org/abs/1708.02891).
2. J. Buhler, S. Golan, R. Pratt, and S. Wagon, [*Littlewood polynomials, spectral-null codes, and equipowerful partitions*](https://doi.org/10.1090/mcom/3612), Mathematics of Computation **90** (2021), 1435–1453. [Published abstract](https://cris.bgu.ac.il/en/publications/littlewood-polynomials-spectral-null-codes-and-equipowerful-parti/).
3. J. Buhler, S. Golan, R. Pratt, and S. Wagon, [*Littlewood polynomials, spectral-null codes, and equipowerful partitions*](https://arxiv.org/pdf/1912.03491#page=13), arXiv:1912.03491 (2019), Table 5.

## AI Usage

OpenAI's Dot located the quantitative problem, developed the estimate, checked the argument, and drafted the note. Alexey Kravatskiy directs OpenSmallProblems and curates its results.

