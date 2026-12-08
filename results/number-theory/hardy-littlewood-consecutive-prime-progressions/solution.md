# Equal gaps among consecutive primes, conditional on Hardy–Littlewood

Alexey Kravatskiy · 8 December 2026

**Question.** How often do $k$ consecutive primes form an arithmetic
progression with common difference at most $T\log x$?

**Answer.** Assume the uniform Hardy–Littlewood prime-tuple conjecture
below. Fix $k\ge2$ and $0\le A<B<\infty$. The number of progressions
starting at a prime $p\le x$ with difference in $(A\log x,B\log x]$ is
$$
 \left(\mathfrak C_k\int_A^B e^{-(k-1)t}\,dt+o(1)\right)
           \frac{x}{(\log x)^{k-1}},
 \qquad
 \mathfrak C_k=\prod_{\ell\ \mathrm{prime}}
 \frac{\ell^{-1}(1-\ell^{-1})+
       (1-\ell^{-1})(1-\min(k,\ell)/\ell)}
      {(1-\ell^{-1})^k}.
$$
For $k=3$, $\mathfrak C_3=2C_2$, where
$C_2=\prod_{\ell>2}(1-1/(\ell-1)^2)$. The number of ties of successive
gaps with common gap at most $T\log x$ is therefore asymptotic to
$C_2(1-e^{-2T})x/\log^2 x$ for fixed $T>0$. For
[Erdős #141](https://www.erdosproblems.com/141), Schinzel and
Sierpiński [5, $C_1$ and $C_{1.4}$] already derived existence
from Hypothesis H. The result here is the frequency in a prescribed
logarithmic window. We also obtain both half-density statements in
[Erdős #218](https://www.erdosproblems.com/218).

## Uniform hypothesis

For every fixed $s$ and $C$, uniformly over sets $D$ of $s$ distinct
nonnegative integers at most $C\log x$, assume
$$
 \#\{1\le n\le x : n+d\text{ is prime for every }d\in D\}
  =\bigl(\mathfrak S(D)+o(1)\bigr)\frac{x}{(\log x)^s},
 \qquad
 \mathfrak S(D)=\prod_\ell
           \frac{1-\nu_\ell(D)/\ell}{(1-1/\ell)^s}.
$$
Here $\nu_\ell(D)$ is the number of residues occupied by $D$.
This is the logarithmic-range, fixed-order uniformity used in the
style of Gallagher [1]. We do not let $s$ grow with $x$.

## Averaging the singular series

Put $H=\log x$ and fix $j\ge0$. Sum the singular series of the shifts
$\{0,d,\ldots,(k-1)d\}\cup\{h_1,\ldots,h_j\}$ over ordered
$(d,h_1,\ldots,h_j)$, with $AH<d\le BH$, $0<h_i<(k-1)d$, and all shifts
distinct. Divide by $H^{j+1}$. The limit is
$\mathfrak C_k\int_A^B((k-1)t)^j\,dt$.

Indeed, truncate the product at $y=c\log H$, for a sufficiently small
fixed $c>0$. Chebyshev's bound gives the primorial
$P=\prod_{\ell\le y}\ell=O(H^{1/2})$. The omitted factors have product
$1+o(1)$ uniformly: they are $1+O_{k,j}(\ell^{-2})$ unless $\ell$ divides
a nonzero shift difference, and $1+O_{k,j}(\ell^{-1})$ otherwise.
The product of the nonzero differences has absolute value
$O(H^{\binom{k+j}{2}})$, so the sum of $1/\ell$ over those exceptional
primes above $y$ is $O(\log H/(y\log y))=o(1)$. A zero factor below
$y$ already makes the full series zero, and no factor above $y$
can vanish once $H$ is large.

The truncated product is nonnegative and periodic modulo $P$ in each
coordinate. For each residue class, count grid cubes inside the
polytope defined by the inequalities above. Its volume is
$H^{j+1}\int_A^B((k-1)t)^j\,dt$. The cubes that meet a boundary facet
or a collision hyperplane give a uniform error $O((1+H/P)^j)$ in the
lattice count. Consequently the normalized error after summing with
the periodic weights is $O(P/H)$ times their mean over one complete
residue box. The Chinese remainder theorem writes that mean as a
product of local averages.

At a prime $\ell$, introduce an independent base residue. For each
fixed $d$, the base avoids the progression's forbidden residues with
probability $1-\nu_\ell/\ell$. It then avoids each independent extra
shift with probability $1-1/\ell$. The latter factors cancel the
extra $j$ denominator factors. The progression occupies one residue
if $d=0\bmod\ell$ and $\min(k,\ell)$ otherwise. Averaging over $d$
gives the Euler factor in $\mathfrak C_k$. It is positive for every
$\ell$ and equals $1+O_k(\ell^{-2})$ for $\ell>k$. For $k=3$ it is
$2$ at $\ell=2$ and $1-1/(\ell-1)^2$ at odd primes.

## Requiring consecutiveness

For a candidate progression, let $Y$ count other primes strictly
between its endpoints. The $j$-th inclusion–exclusion term for
$Y=0$ counts progressions with an unordered set of $j$ additional
primes. Summing the uniform Hardy–Littlewood estimate over
$O(H^{j+1})$ choices and dividing by $j!$ as above shows that its
contribution at scale $x/H^{k-1}$ tends to
$$
 \frac{\mathfrak C_k}{j!}\int_A^B((k-1)t)^j\,dt.
$$
Finite even and odd Bonferroni truncations bound the count on
opposite sides. First send $x$ to infinity for each fixed truncation.
Then increase the truncation order. The exponential series converges
uniformly on $[A,B]$, giving the stated formula.

## Comparing the two neighboring gaps

Repeat the argument for the shifts $\{0,a,a+b\}$, with the scaled
gaps $u=a/H,v=b/H$ in any fixed bounded polygon in the first
quadrant. The mean local factor is 1: modulo each prime, $a$ and
$a+b$ are independently uniform because the change of variables
from $a,b$ is invertible. Averaging over the base and auxiliary
shifts contributes one factor $1-1/\ell$ per shift. The extra shift
interval now has length $a+b$, so Bonferroni gives joint limiting
density $e^{-u-v}\,du\,dv$ at scale $\pi(x)$.

The square $[0,T]^2$ captures mass $(1-e^{-T})^2$, which controls
the complement as $T\to\infty$. Integrating over $v\ge c u$ gives
a limiting fraction $1/(1+c)$ for $d_{n+1}\ge c\,d_n$, for fixed
$c\ge0$. At $c=1$ either ordering has density $1/2$, and the
separate tie formula proves infinitely many ties. This establishes
the limits under the stated hypothesis, not Banks's finer proposed
error term [2] or an untruncated asymptotic for ties.

## References

1. P. X. Gallagher, [On the distribution of primes in short intervals](https://doi.org/10.1112/S0025579300016442), *Mathematika* **23** (1976), 4–9.
2. W. D. Banks, [On ratios of consecutive prime gaps](https://doi.org/10.5281/zenodo.8174512), *Integers* **23** (2023), A50.
3. P. Erdős, [On some of my problems in number theory I would most like to see solved](https://static.renyi.hu/~p_erdos/1985-17.pdf) (1985).
4. J. Pintz, [Polignac numbers, conjectures of Erdős on gaps between primes, arithmetic progressions in primes, and the bounded gap conjecture](https://arxiv.org/abs/1305.6289) (2013).
5. A. Schinzel and W. Sierpiński, [Sur certaines hypothèses concernant les nombres premiers](https://doi.org/10.4064/aa-4-3-185-208), *Acta Arith.* **4** (1958), 185–208.
