# Ordowski's least-prime conjecture implies Pomerance's prime-predecessor conjecture

Alexey Kravatskiy · 7 December 2026

## Abstract

Suppose the least prime congruent to $1$ modulo $n$ is less than $n^2$ for every $n>1$, as conjectured by Ordowski. Then, for every prime $P$, the product of $r(r-1)$ over all smaller primes $r$ is divisible by $P-1$. Barthel and Müller derived this divisibility from a stronger conjecture requiring primes in every reduced residue class and every geometric interval. We recover the needed multiplicities from the least-prime bound alone, using the growth of a least common multiple.

For $n>1$ write $a(n)$ for the least prime congruent to $1$ modulo $n$. Ordowski [1] conjectured $a(n)<n^2$ for every such $n$. All integer moduli, not just prime moduli, occur in the hypothesis.

**Theorem.** Under Ordowski's conjecture, for every prime $P$,

$$
P-1\;\mid\;\prod_{\substack{r<P\\ r\text{ prime}}}r(r-1).
$$

This is Pomerance's 1974 conjecture [2, p. 298]. The implication does not prove Carmichael's conjecture.

## Proof

Fix a prime $P$ and a prime power $q^e\parallel P-1$ with $e\ge1$. In the product in the conclusion, $r=q<P$ contributes a factor $q$. It suffices to exhibit $e-1$ distinct primes $r<P$ with $r\equiv1\pmod q$.

For $q=2$, Bertrand's postulate gives one distinct odd prime in each interval $(2^j,2^{j+1})$ for $j=1,\ldots,e-1$, all below $2^e\le P-1<P$. For odd $q$ the $e=1$ case is vacuous, and $e=2$ follows from $a(q)<q^2\le P-1$.

Take odd $q$ and $e\ge3$, put $k=e-2$ and $T=\lfloor\sqrt{q^k}\rfloor$. Suppose at most $k$ primes below $q^e$ are $1\bmod q$, and list them as $r_1,\ldots,r_s$; at least one is $r_1=a(q)<q^2$. For each $1\le d\le T$ the all-moduli assumption gives

$$
 a(qd)<(qd)^2\le q^e,\qquad qd\mid a(qd)-1.
$$

Thus $a(qd)$ belongs to the list, and $d$ divides its normalized predecessor $(r_i-1)/q$. Consequently

$$
 L_T:=\operatorname{lcm}(1,\ldots,T)
 \;\mid\;\prod_{i=1}^s\frac{r_i-1}{q}
 \;<\; q\,(q^{e-1})^{k-1}=q^{k^2}.
$$

For the product inequality, each $r_i<q^e$ and the first satisfies the stronger $r_1<q^2$; $s\le k$ and the factors are positive. The rest is an elementary cutoff and tiny exact table.

**LCM lower bound.** $L_T\ge2^{T-1}$ for $T\ge1$. In fact $T\binom{T-1}{j}\mid L_T$ for $0\le j<T$. Legendre's formula at a prime $\ell$ expresses $v_\ell\binom{T-1}{j}$ as a sum of at most $\lfloor\log_\ell T\rfloor$ terms of value 0 or 1, and the first $v_\ell(T)$ terms vanish. Indeed when $\ell^h\mid T$ the residue of $T-1$ is $\ell^h-1$, and the sum of the residues of $j$ and $T-1-j$ cannot equal $2\ell^h-1$. Thus multiplication by $T$ gives valuation at most $\lfloor\log_\ell T\rfloor$, the valuation of $L_T$. Now choose the largest binomial coefficient in row $T-1$, which is at least $2^{T-1}/T$. This is the needed direction of Farhi's binomial-row LCM identity [4]; the proof here is self-contained.

**The $k=1$ cutoff.** If $q\ge29$, then $T=\lfloor\sqrt q\rfloor\ge5$. For $T=5,6$, $L_T=60>q$ since $q<(T+1)^2\le49$. For $T\ge7$, $2^{T-1}\ge(T+1)^2>q$; the initial case is equality at $T=7$ for the first inequality, and increasing $T$ multiplies the left side by 2 and the right by $((T+2)/(T+1))^2<2$. Both contradict the product bound. The other odd primes for $k=1$ are exactly $3,5,7,11,13,17,19,23$.

**The $k\ge2$ cutoff.** On either rectangle $(q\ge19,k\ge2)$ or $(q\ge3,k\ge9)$ one has

$$
 q^{k/2}-2>k^2\log_2 q.
$$

For clarity, consider

$$
 \frac{q^{k/2}-2}{k^2\log_2 q}
 =\frac{q^{k/2}}{k^2\log_2 q}\left(1-2q^{-k/2}\right).
$$

The positive last factor increases in both variables. The logarithmic derivatives of the first factor in $k,q$ are $(\ln q)/2-2/k$ and $(k/2-1/\ln q)/q$, respectively; both are positive on both rectangles ($\ln19>2$, $\ln3>1$). At the anchors, the displayed inequality follows from $2^{17}=131072>19^4=130321$ and $3^{9/2}-2>138>135>81\log_2 3$, using $3^9>140^2$ and $3^3<2^5$. Since $T-1\ge q^{k/2}-2$, this gives $L_T\ge2^{T-1}>q^{k^2}$, contrary to the product bound.

**Remaining finite cases.** For $e=3$ and odd prime $q\le23$, the first two entries in each row are distinct primes $1\bmod q$ below $q^3$. For $4\le e\le10$ and odd prime $q\le17$, the first $e-1$ entries of each indicated nine-entry row are distinct primes $1\bmod q$ below $q^4\le q^e$. These are the 50 residual $(q,e)$ cases.

$$
\begin{array}{c|l}
q & \text{primes}\\\hline
3&7,13,19,31,37,43,61,67,73\\
5&11,31,41,61,71,101,131,151,181\\
7&29,43,71,113,127,197,211,239,281\\
11&23,67,89,199,331,353,397,419,463\\
13&53,79,131,157,313,443,521,547,599\\
17&103,137,239,307,409,443,613,647,919\\
19&191,229\\
23&47,139
\end{array}
$$

The 50 finite cases and the integer cutoff comparisons are reproduced by [`verify.py`](verify.py) with no external dependencies. Thus there are at least $e-1$ primes of the required kind in every case. Together with $r=q$, this proves the divisibility. For $P=2$ the empty product is sufficient.

## Relation to earlier work

Barthel and Müller [3, Proposition 11] proved Pomerance's conjecture assuming a prime in each reduced class modulo $q$ in every interval $[q^t,q^{t+1})$, for every $q\ge2$ and integer $t\ge1$. Ordowski supplies only the class $1$ and the interval with $t=1$, but at each auxiliary modulus $qd$. Their Corollary 12 also proves the conclusion unconditionally when the largest square factor of $P-1$ is $45000$-smooth. The argument here does not use that finite computation.

The implication excludes Pomerance's sufficient condition for a unique totient preimage, namely that $p^2\mid x$ whenever the prime $p$ satisfies $(p-1)\mid\varphi(x)$. Otherwise the prime squares would all divide $x$ by induction: if the preceding prime squares divide $x$, their totient product divides $\varphi(x)$ and the theorem forces $(P-1)\mid\varphi(x)$. This excludes that one mechanism, not all possible unique preimages.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. T. Ordowski. Conjecture in [OEIS A034694](https://oeis.org/A034694/internal), 19 December 2016.
2. C. Pomerance. [On Carmichael’s conjecture](https://math.dartmouth.edu/~carlp/PDF/carmichaelconjecture.pdf#page=2). *Proc. Amer. Math. Soc.* 43 (1974), 297–298.
3. J. Barthel and V. Müller. [A conjecture on primes in arithmetic progressions and geometric intervals](https://doi.org/10.1080/00029890.2022.2116250). *Amer. Math. Monthly* 129 (2022), 979–983.
4. B. Farhi. [An identity involving the least common multiple of binomial coefficients and its application](https://arxiv.org/abs/0906.2295). *Amer. Math. Monthly* 116 (2009), 836–839.
