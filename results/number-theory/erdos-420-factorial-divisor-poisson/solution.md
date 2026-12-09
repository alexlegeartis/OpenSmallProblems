# A Logarithmic-Window Law for Factorial Divisor Counts

## Abstract

Assume the uniform Hardy–Littlewood prime-tuples conjecture for finitely many affine forms with fixed leading coefficients and shifts of size $O(\log X)$. For a uniformly chosen integer $n\in[X,2X]$ and fixed $\lambda>0$, the logarithm of $\tau((n+\lfloor\lambda\log n\rfloor)!)/\tau(n!)$ converges to a sum of independent Poisson jumps. The jump of size $\log(1+1/k)$ has rate $\lambda/k$. The limit has full support on $[0,\infty)$, giving a conditional affirmative answer to the logarithmic-window density question in Erdős Problem 420. The same hypothesis also gives density for every nondecreasing, unbounded window length at most $\log n$.

## Statement

Write $F(h,n)=\tau((n+h)!)/\tau(n!)$ for integer $h\ge0$. Erdős and Graham [1, p. 83] asked whether $F(\lfloor\log n\rfloor,n)$ is dense in $(1,\infty)$. We use the following form of Hardy–Littlewood: for each fixed $r$ and fixed positive integer slopes $A_1,\ldots,A_r$, the prime count for pairwise nonproportional forms $A_jt+B_j$ in an interval $[c_1X,c_2X]$ is
$$
\frac{(c_2-c_1) X}{(\log X)^r}\,\mathfrak S+o\left(\frac{X}{(\log X)^r}\right)
$$
uniformly for $|B_j|=O(\log X)$, with the standard local factors. Nonprimitive forms may be omitted, or assigned singular series zero, since they have no prime values in the given range for large $X$.

**Theorem.** Under this hypothesis, as $X\to\infty$,
$$
\log F(\lfloor\lambda\log n\rfloor,n)
\quad\Longrightarrow\quad
S_\lambda=\sum_{k\ge1} Z_k\log(1+1/k),
\qquad Z_k\ \text{independent }\operatorname{Pois}(\lambda/k).
$$
The series converges almost surely and its Laplace transform for $s\ge0$ is
$$
\mathbb E e^{-sS_\lambda}
=\exp\left(\lambda\sum_{k\ge1}\frac{(1+1/k)^{-s}-1}{k}\right).
$$
Every open interval in $(1,\infty)$ contains the factorial ratio for a positive lower proportion of starts in each large dyadic interval. Theorem 2 below extends density to arbitrary nondecreasing slower windows. Uniform divergence follows separately from the upper Cramér conjecture.

## Proof

**Prime cofactors.** Write $P(m)$ for the largest prime factor of $m$. Erdős, Graham, Ivić and Pomerance [2, Theorem 2] proved the uniform one-step estimate
$$
\tau(m!)/\tau((m-1)!)=1+P(m)/m+O(m^{-1/2}).
$$
For $H=\lfloor\lambda\log X\rfloor$, the total error in the logarithm of the window product is $O(H/\sqrt X)$. Give $m$ the mark $k=m/P(m)$. For fixed $k$ and large $X$, mark $k$ at $m$ is equivalent to $m=kp$ with $p$ prime. Marks $L<k\le\sqrt X$ contribute average at most
$$
\frac{H}{X}\sum_{L<k\le\sqrt X}\frac{1}{k}\pi(3X/k)
\ll \frac{H}{\log X}\sum_{k>L}\frac{1}{k^2}.
$$
Larger marks contribute at most $H/\sqrt X$ pointwise. This also bounds the mean over any fixed number of additional sites at the end of the window by $O(1/\log X)$. Indeed, each such site is a fixed translate of the starting integer. Sandwiching $\lfloor\lambda\log n\rfloor$ between $H$ and $H+O_\lambda(1)$ therefore has no effect on the limit.

**Finite mark counts.** Expand a mixed factorial moment of the counts of marks $1,\ldots,L$. Write $k_j$ for the mark of the $j$th factor, $h_j$ for its offset, and $r$ for the total moment order. Equal offsets of the same mark are excluded by factorial moments. Equal offsets of distinct marks contribute zero: when both cofactors are bounded, the complementary primes must both equal the largest prime factor. Set $Q=\operatorname{lcm}(k_1,\ldots,k_r)$ and split starts as $n=Qt+a$. In residue $a$, admissible offsets satisfy $h_j\equiv-a\pmod{k_j}$. After this condition each intercept $B_j=(a+h_j)/k_j$ ranges independently over an interval of size $H/k_j+O(1)$, apart from deleted equal offsets. The primality conditions are on $(Q/k_j)t+B_j$.

We give the singular-series average, since ordinary Poisson prime counts [3] do not supply the mixed marks. Put $y=(\log H)/2$ and $M=\prod_{p\le y}p=H^{1/2+o(1)}$. At each $p\le y$, averaging over independent uniform intercepts modulo $p$ gives mean one for the local factor. To see this, for any residue of $t$ each affine form avoids zero with probability $1-1/p$, independently over its intercept, even when its slope is zero modulo $p$. CRT gives mean one for the truncated product over a full period in each intercept. Each box average differs by relative $O_{r,L}(M/H)$, by residue counting and nonnegativity. The diagonals removed from the box have relative size $O_{r,L}(1/H)$, and the truncated product is $O_r((\log y)^r)$ by Mertens' bound.

For $p>y$ all slopes are invertible for large $X$. Distinct forms have distinct roots unless $p$ divides $h_i-h_j$ for a pair $i\ne j$. The generic factors are $1+O_r(p^{-2})$, and the exceptional ones $1+O_r(p^{-1})$. There are $O_r(\log H/\log y)$ exceptional primes exceeding $y$ since the product of nonzero pair differences is at most $H^{\binom r2}$. Thus the omitted product is $1+o(1)$ uniformly. The full singular-series mean is $1+o(1)$.

Hardy–Littlewood now gives the mixed factorial moment $\prod_j(\lambda/k_j)+o(1)$, after summing the $Q$ residues and dividing by the size of the starting interval. In detail, each residue contributes a factor $1/Q$ from the length of its $t$ interval, and each offset box contributes $H/k_j$ choices. The mixed factorial moments identify the independent Poisson limit, since that finite vector has an exponential moment near zero.

**Infinite sum and density.** The expected tail of the limiting weighted sum is at most $\lambda\sum_{k>L}k^{-2}$. Together with the uniform first-moment tail estimate, finite-mark convergence proves the claimed limit and its Laplace transform. For any open interval $(u,v)\subset(0,\infty)$ choose a single, sufficiently small jump with an integer multiple strictly inside the interval. Up to a large finite cutoff require exactly that count of its mark and zero counts of the others. This event has positive probability. The independent tail fits inside the remaining margin with positive probability by Markov's inequality. Thus $S_\lambda$ gives positive probability to every such interval. Weak convergence then gives the positive lower proportion claimed in the theorem.

## Slower windows

**Theorem 2.** Under the same uniform Hardy–Littlewood hypothesis, if $h(n)$ is integer-valued, nondecreasing, and tends to infinity with $h(n)\le\log n$, then the values $F(h(n),n)$ are dense in $(1,\infty)$.

First work on a dyadic interval of starts on which $H_1\le h(n)\le H_2$, with $H_1\to\infty$ and $H_2=o(\log X)$. Fix an open target interval for $\log F$ and choose fixed positive integers $k,r$ so $r\log(1+1/k)$ lies strictly inside it. Count ordered tuples of distinct offsets $h_1,\ldots,h_r\le H_1$ at which all $(n+h_i)/k$ are prime. The factorial moment argument above, with $H_1$ in place of $H$, gives
$$
\mathcal N\sim X\left(\frac{H_1}{k\log X}\right)^r .
$$
The singular-series argument only requires $H_1\to\infty$.

We show that the total log weight of other positions, summed with multiplicity over these tuples, is $o(\mathcal N)$. For a further offset $h\le H_2$ distinct from the prescribed offsets, first require $n+h=lp'$ with $p'$ prime and $l\le L=(\log X)^{r+2}$. The divisibilities are incompatible or fix one class modulo $Q=\operatorname{lcm}(k,l)$. In that class the $r+1$ primality conditions are affine forms of slopes $Q/k$ and $Q/l$. The uniform upper sieve of Green and Tao [5, Proposition 3.1 and Lemma 4.1] gives a count $\ll_r \mathfrak S(X/Q)/(\log X)^{r+1}$. Indeed the absolute parameter is $\ll X/Q$, all coefficients are polylogarithmic in $X$, and the prime values exceed the sieve cutoff $(X/Q)^{1/3}$.

Writing $h_{r+1}=h$, the corresponding singular series satisfies
$$
\mathfrak S\ll_{r,k}G(l)\prod_{i<j}G(|h_i-h_j|),\qquad
G(m)=\prod_{p\mid m}(1+C_r/p).
$$
Outside primes dividing $kl$ or an offset difference, the forms forbid $r+1$ distinct roots; their factors are $1+O_r(p^{-2})$. The other factors are at most $1+O_r(p^{-1})$ apart from finitely many small primes. The product over offset differences has bounded average in the mixed box, excluding zero differences. Hölder reduces this to bounding the mean of a fixed power of $G(d)$. The individual difference has point probabilities $O(1/J)$ for $|d|\le J$, where $J$ is the larger of its two offset ranges. Expanding $G(d)$ to that fixed power over squarefree divisors bounds its mean by a constant times $\prod_p(1+C'_r/p^2)$.

Multiply the count by the mark weight at most $1/l$ and sum: since $\sum_l G(l)/l^2<\infty$, the total is
$$
\ll_{r,k}\frac{X H_1^r H_2}{(\log X)^{r+1}}=o(\mathcal N).
$$
For $l>L$, use the unconditional expected log tail from the first proof, multiplied by the maximum $H_1^r$ tuples per start. The resulting bound is $O(XH_1^r[H_2/(L\log X)+H_2/\sqrt X])=o(\mathcal N)$. The one-step approximation error is uniform and also tends to zero. It follows that there are starts for which the prescribed $r$ marks contribute $r\log(1+1/k)$ and all other positions contribute a vanishing amount.

Finally, if $\liminf h(n)/\log n=0$, take a sequence of intervals $[X/2,X]$ with $h(X)=o(\log X)$ and use the preceding argument. Otherwise there is a dyadic subsequence $X$ with $h(2X)-h(X)=o(\log X)$, by telescoping and $h(2X)\le\log(2X)$. Pass to a further subsequence with $h(X)/\log X\to\lambda>0$. The fixed-window theorem still applies: the difference from $\lfloor\lambda\log X\rfloor$ is confined to a deterministic interval of $o(\log X)$ offsets, whose expected total log weight tends to zero by the prime-cofactor first-moment bound. Full support gives starts in the target interval on this subsequence as well.

## The uniform-divergence clause

For comparison, the upper Cramér prime-gap conjecture answers the remaining clause of [4]. If $p_{j+1}-p_j\ll(\log p_j)^2$, every interval of length $(\log n)^C$ starting at $n$, with fixed $C>2$, contains a number of primes tending to infinity. Each prime step multiplies the divisor count by exactly two, and all other steps are nondecreasing. Thus the two density clauses follow from the stated Hardy–Littlewood hypothesis, while uniform divergence follows separately from Cramér.

## AI Usage

OpenAI Dot developed and checked the marked-prime argument and drafted this note as part of OpenSmallProblems.

## References

1. P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory*, L'Enseignement Mathématique, 1980, p. 83. [Book](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf).
2. P. Erdős, S. W. Graham, A. Ivić and C. Pomerance, On the number of divisors of $n!$, in *Analytic Number Theory*, Progress in Mathematics **138** (1996), 337–355. [DOI](https://doi.org/10.1007/978-1-4612-4086-0_19).
3. P. X. Gallagher, On the distribution of primes in short intervals, *Mathematika* **23** (1976), 4–9. [DOI](https://doi.org/10.1112/S0025579300016442).
4. T. F. Bloom, [Erdős Problem 420](https://www.erdosproblems.com/420).

5. B. Green and T. Tao, Restriction theory of the Selberg sieve, with applications, *J. Théor. Nombres Bordeaux* **18** (2006), 147–182. [Paper](https://www.numdam.org/item/JTNB_2006__18_1_147_0/).
