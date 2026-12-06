# The factorial-exponent asymptotic from uniform Hardy–Littlewood

**Alexey Kravatskiy · December 2026**

Let $h(n!)$ count the number of different prime exponents in $n!$. This note proves the full asymptotic asked for by Erdős, conditional on a standard quantitative form of the Hardy–Littlewood prime-tuple conjecture. There is no unconditional claim.

## Statement, source and exact hypothesis

Let h(M) denote the number of distinct positive exponents in the prime factorization of M. P. Erdős, “Miscellaneous problems in number theory,” Congr. Numer. 34 (1982), pp. 25–45, display (4) p. 27, conjectured h(n!) ∼ c sqrt(n/log n) as n → ∞ with c > 0. The accompanying order theorem is joint with Selfridge. See [Erdős’s original paper](https://users.renyi.hu/~p_erdos/1982-08.pdf) (1981 conference; 1982 volume) and the [catalog entry, Erdős #912](https://www.erdosproblems.com/912).

**Theorem.** The strong uniform quantitative Hardy–Littlewood prime-tuple hypothesis used in Montgomery–Soundararajan (2004), equation (20), implies
$$
h(n!)=(\sqrt{2\pi}+o(1))\sqrt{n/\log n}
$$
as n tends to infinity through **every integer**, not just in mean or density. It is sufficient to assume, for every fixed tuple length k, A>0 and 0<ε<1/2, uniformly for 0≤x≤N and distinct integers 1≤d_i≤(log N)^A,
$$
\sum_{1\le m\le x}\prod_{d\in D}\Lambda(m+d)
=\mathfrak S(D)x+O_{k,A,\epsilon}(N^{1/2+\epsilon}).
\tag{HL}
$$
Here S is the usual nonnegative prime-tuple singular series. Small nonnegative shifts including zero may be obtained by translating m→m−1 and shifting D by one, costing at most logarithmic powers at the lower endpoint. The original Hardy–Littlewood prime-tuple conjecture is from Acta Math. 44 (1923), pp. 1–70, p. 61, [DOI 10.1007/BF02403921](https://doi.org/10.1007/BF02403921). We use the explicit stronger quantitative uniform form, not merely fixed-shift asymptotics, and not either of Montgomery–Soundararajan's distinct Gaussian conjectures. [Montgomery–Soundararajan, Eq. (20)](https://arxiv.org/pdf/math/0409258#page=5) permits 1≤d_i≤H with H up to N^(1/K) in their Theorem 3; our shifts are only polylogarithmic. For each fixed k any uniform error O(N^(1−δ_k)) in this polylog range also suffices.

## Boundary decorrelation
Write L=log n, X=sqrt(n L), B=X/L, and e(t)=exp(2πit). For each fixed tuple size r, any D of distinct nonnegative integers in [0, C L], and any interval I contained in [cX, CX], set w_D(m)=∏_{d∈D}Λ(m+d). For each fixed integer j≠0 and any fixed M>0,
$$
\sum_{m\in I}w_D(m)e(j n/m)\ll_{r,c,C,j,M} X L^{-M}
\tag{1}
$$
uniformly in D, I.

Proof: choose J=floor(L^A) with A large in terms of r,M, extend the summand a_m by zero outside I, and use the usual finite-shift van der Corput inequality
$$
|\sum a_m|^2\ll \frac XJ
 \left(\sum |a_m|^2+\sum_{1\le h<J}|\sum a_{m+h}\bar a_m|\right).
$$
For completeness, sum the J translates of ∑a_m, apply Cauchy to the common support O(X), then expand the square and use at most J occurrences of each difference. There are at most r² positive h with D∩(D+h) nonempty; these and the diagonal each contribute O(XL^(2r)) inside parentheses. For any other h the correlation is a 2r-tuple weighted by e(g_h(m)), where g_h(x)=j n[(x+h)^(-1)−x^(-1)], restricted to an interval contained in [cX,CX]. Its derivative has monotone sign and magnitude ∼_{c,C} |j|h/(XL), since n=X²/L and h=o(X). Integration by parts with monotone derivative bounds each integral of e(g_h(x)) by O(XL/(|j|h)). Partial summation of (HL), with ambient N comparable to X, therefore bounds the correlation by
$$
 O\big(\mathfrak S(D\cup(D+h))XL/(|j|h)
       +X^{1/2+\epsilon}(1+|j|h/L)\big).
$$
The factor 1+|j|h/L covers restricted endpoint error plus phase total variation. For each noncolliding D∪(D+h), the factors at primes larger than its diameter are at most one by Bernoulli's inequality, and Mertens' product bound gives S(D∪(D+h)) ≪_r L^(2r) (a much weaker bound than needed). Then the right of van der Corput is
$$
 O\left(X^2L^{2r+1}\frac{\log(2J)}J
       +X^{3/2+\epsilon}(1+J/L)\right).
$$
Any A>2r+2M+3 works for fixed ε<1/2. Apply (HL) for polylog exponent slightly greater than A and all orders up to 2r. This proves (1) without hypothesizing a twisted moment.

At j=0 the sum is S(D)|I|+O(X^(1/2+ε)). For any η>0, fixed-degree trigonometric majorants/minorants for arbitrary circle intervals have constant terms differing from interval lengths by ≤η and uniformly bounded other coefficients in terms of η. These follow, e.g., from continuous one-sided linear ramps of width η and uniform Fejér approximation, adding/subtracting the approximation error. Endpoint inclusion is harmless using ramps. Consequently, uniformly in D, I and any interval U of phases,
$$
 \sum_{\substack{m\in I\\\{n/m\}\in U}}w_D(m)
 =\mathfrak S(D)|I||U|
 +O\big(\eta X\mathfrak S(D)\big)+O_\eta(XL^{-M}).
\tag{2}
$$
For a fixed finite number of I's one can replace η by an arbitrarily smaller fixed value before taking n→∞; no uniform Fourier frequency growing with n is needed.

## Reciprocal-bin moments
Let I_k=(n/(k+1),n/k] and P_k=#(I_k ∩ primes). For 0<a<b<∞ fixed and fixed r≥1,
$$
 B^{-1}\sum_{aB<k\le bB}\binom{P_k}{r}
 \ \longrightarrow\ \frac1{r!}\int_a^b (2/t^2)^r\,dt.
\tag{3}
$$
To see this, count r-element tuples by smallest prime m and offsets D={0=d_1<...<d_r}; let d=d_r. Replacing the exact union of the k-bins by m/X∈[1/b,1/a] shifts endpoints by O(L); at most O(L^r) unweighted r-tuples are affected (or O(L^(2r)) weighted ones). The bin widths here are O_{a,b}(L), so restrict d≤C L for C>(1/a)^2, enlarged if needed. For each m, the entire tuple lies in its m-bin iff the largest prime does, i.e.
$$
 \lfloor n/m\rfloor=\lfloor n/(m+d)\rfloor
 \quad\Longleftrightarrow\quad
 \{n/m\}\ge n/m-n/(m+d).
$$
This includes equality at the upper endpoint of the bin. For m=sX with s∈[1/b,1/a], the right-hand threshold equals d/(Ls²)+O_{a,b}(L/X) uniformly. Put F_d(s)=(1−d/(Ls²))_+; this clipped function is uniformly Lipschitz in s. Apply (2) on a finite partition of the s-range squeezing the threshold between its infimum and supremum on each part, and use phase-accuracy small enough compared with the number of parts. For every fixed δ>0, uniformly in D, obtain the estimate
$$
 \sum_{\substack{m/X\in[1/b,1/a]\\
                 \lfloor n/m\rfloor=\lfloor n/(m+d)\rfloor}}
             w_D(m)
 = X\mathfrak S(D)\int_{1/b}^{1/a}F_d(s)\,ds
   +O\!\left(\delta X\mathfrak S(D)\right)+O_\delta(XL^{-M})
\tag{4}
$$
for arbitrary M>0. No averaging over n has occurred.

For completeness, Gallagher (1976), “On the distribution of primes in short intervals,” Mathematika 23, 4–9, DOI 10.1112/S0025579300016442, gives G_r(R)=∑_{D′⊂{1,...,R}, |D′|=r} S(D′)∼R^r/r!. See https://www.cambridge.org/core/services/aop-cambridge-core/content/view/DCE557AC8750333E68426FCEEC11858C/S0025579300016442a.pdf/on_the_distribution_of_primes_in_short_intervals.pdf and Montgomery–Soundararajan https://arxiv.org/pdf/math/0409258#page=3 Eq. (7), ordered version. Exact translation invariance gives
$$
 G_r(R)=\sum_{\min D=0,\ |D|=r}(R-\max D)_+\mathfrak S(D)
$$
for integer R, since the number of translates is (R−max D)_+. For real R use floor/ceiling and monotonicity. Also ∑_{d≤C L}S(D)=O(L^{r−1}) by using integer R≥2C L+1, where every such D bears weight at least R/2. Thus the sum of errors in (4) is o(X L^(r−1)), taking M≥1 and δ→0 after n→∞. The main sum inside the integral is G_r(s²L)/(s²L)∼(s²L)^(r−1)/r!, uniformly on the fixed s-interval (using real R extension). The prime-power terms discarded in the total are O(X^(1/2)(log X)⋅L^(2r−1)) by summing trivial estimates over D, hence negligible. On real primes ∏ log(m+d)=(L/2)^r(1+O_r(log L/L)) uniformly; nonnegative weights permit removing this factor. Altogether the unweighted sum is
$$
(2/L)^r X\,\frac{L^{r-1}}{r!}
   \left(\int_{1/b}^{1/a}s^{2r-2}\,ds+o(1)\right)
 = \frac B{r!}\left(\int_a^b(2/t^2)^r\,dt+o(1)\right).
$$
This proves (3).

## Occupancy and complete quantifier
At each integer count P, the odd and even successive partial sums of ∑_{r≥1} (−1)^(r−1) binom(P,r) bracket the indicator P>0 (Bonferroni). For each pair of fixed truncation orders, use (3), then tend the orders to infinity. The exponential series converges uniformly for 2/t² bounded on [a,b], giving
$$
 B^{-1}\sum_{aB<k\le bB}1_{P_k>0}\ \longrightarrow\
       \int_a^b (1-e^{-2/t^2})\,dt .
$$
The bins k≤aB contribute ≤aB; each occupied bin k>bB contains a different prime ≤(1/b+o(1))X, so their total is ≤(2/b+o(1))B by PNT. Legendre's formula is v_p(n!)=floor(n/p) for p>sqrt(n); discarding both corresponding sets of values for smaller primes changes each count by ≤π(sqrt n)=o(B), hence no error in the main term. Finally let a↓0 and b↑∞, and integrate by parts after u=√2/t:
$$
 \int_0^\infty(1-e^{-2/t^2})\,dt
 =\sqrt2\int_0^\infty (1-e^{-u^2})u^{-2}\,du
 =2\sqrt2\int_0^\infty e^{-u^2}\,du=\sqrt{2\pi}.
$$

## Relation to previous work

[Will Sawin (2022)](https://mathoverflow.net/questions/413332/distinct-exponents-in-the-factorization-of-the-factorial-a-problem-of-erd%C5%91s/413344) and [Terence Tao (2025)](https://www.erdosproblems.com/forum/thread/912) obtained the same constant as a Cramér-model prediction. The MathOverflow discussion identifies the problem with tuple crossings at reciprocal-bin boundaries. [Gabdullin and Iudelevich (2026), Theorem 1.2](https://arxiv.org/abs/2609.25341) prove the Cramér-model asymptotic with lower-order terms. Here the primes are genuine; the additional step is to obtain the required phase equidistribution from untwisted prime-tuple counts via van der Corput. No claim about unconditional prime-tuple estimates or a second term is made.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.
