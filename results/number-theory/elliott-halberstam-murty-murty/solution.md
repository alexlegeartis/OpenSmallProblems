# Elliott–Halberstam Implies the Murty–Murty Second-Moment Asymptotic

**Alexey Kravatskiy**  
8 December 2026

## Abstract

Assuming the ordinary Elliott–Halberstam conjecture, we prove the asymptotic for the second moment of the shifted-prime divisor function conjectured by Murty and Murty, with the constant later proposed by Fan. We also prove Fan's stronger least-common-multiple counting asymptotic under the same assumption. The proof counts both primes independently in progressions modulo their shared divisor, and preserves the least-common-multiple cutoff throughout.

## Statement

Write $\omega^*(n)=\#\{p:\ p\text{ prime},\ p-1\mid n\}$ and
$$
N(x)=\#\{(p,q):p,q\text{ prime},\ [p-1,q-1]\le x\}.
$$
Pairs are ordered. Under the Elliott–Halberstam conjecture,
$$
N(x)\sim Cx,\qquad
\sum_{[p-1,q-1]\le x}\frac1{[p-1,q-1]}\sim C\log x,\qquad
\sum_{n\le x}\omega^*(n)^2\sim Cx\log x,
\quad C=\frac{\zeta(2)^2\zeta(3)}{\zeta(6)}
=\frac{105\zeta(3)}{4\pi^2}.
$$
These are the leading asymptotics in the abstract of Murty and Murty [1] and in Fan's Conjecture 4.1 [2]. We do not claim the $O(x)$ remainder asked for in [1, (1.3)].

## 1. A uniform boundary bound

Put $E(n)=n/\varphi(n)$. For every fixed positive integer $j$, $\sum_{n\le y}E(n)^j\ll_j y$: expand $E(n)^j=\sum_{t\mid n}g_j(t)$ with $g_j$ multiplicative, supported on squarefree $t$, and $g_j(\ell)=(1-1/\ell)^{-j}-1=O_j(1/\ell)$ for primes $\ell$. Then $\sum_t g_j(t)/t<\infty$.

Write $p-1=da,\ q-1=db,\ (a,b)=1$; the condition is $dab\le x$. When $a=b$, coprimality gives $a=b=1$, contributing $\pi(x+1)=o(x)$. In the remaining count let $a\asymp A,\ b\asymp B,\ d\asymp D$ mean the dyadic half-open intervals $[A,2A),[B,2B),[D,2D)$. The number of qualifying triples in each box, even before the product cutoff, is
$$
\ll \frac{DAB}{\log(2\max(A,D))\log(2\max(B,D))}. \tag{1}
$$
The constant is absolute. Here is a proof in the three orientations of the longest and shortest intervals.

* If $D\le A,B$, fix $d$ and apply Brun–Titchmarsh separately to $da+1$ and $db+1$. The resulting bound before summation over $d$ is $\ll AB E(d)^2/(\log(2A)\log(2B))$. We use the trivial bound for interval scales $<2$ whenever needed.
* If $D\ge A,B$, fix distinct coprime $a,b$ and apply the uniform two-linear-form Brun bound [1, Lemma 2.5], with $2D$ in place of its variable. The number of $d$'s is
$$
\ll \frac{D}{\log^2(2D)}\prod_{\ell\mid ab(a-b)}(1+1/\ell)
\leqslant O\!\left(\frac{D}{\log^2(2D)}E(a)E(b)E(|a-b|)\right).
$$
The product $E(a)E(b)E(|a-b|)$ has bounded mean over this rectangle by Hölder. For the factor depending on the difference, specific positive absolute differences occur at most $2\min(A,B)$ times and are $\le2\max(A,B)$; consequently its third moment sums to $O(AB)$. Distinctness is essential here and the repeated-prime diagonal was removed above.
* If $A\le D\le B$, first use Brun–Titchmarsh in $b$ for fixed $d$. For fixed $a$ it remains to establish
$$
\sum_{\substack{D\le d<2D\\ad+1\text{ prime}}} E(d)
\ll \frac{E(a)D}{\log(2D)}.
$$
Expand $E(d)=\sum_{r\mid d}\mu^2(r)/\varphi(r)$. For $r\le\sqrt D$, Brun–Titchmarsh with modulus $ar$ counts $\ll E(a)D/(\varphi(r)\log(2D))$ candidates, using $\varphi(ar)\ge\varphi(a)\varphi(r)$. Their sum is controlled by $\sum_r\varphi(r)^{-2}<\infty$. For $r>\sqrt D$, the number of multiples in $[D,2D)$ is $\le 2D/r$ and zero for $r\ge2D$. The elementary estimate $\varphi(r)\gg r^{1/2}$ gives a tail $O(D^{3/4})$. Sum over $a$ using the bounded first moment of $E$. The ordering $B\le D\le A$ is symmetric.

For $A=2^i,B=2^j,D=2^k$ and $s=i+j+k$, the upper bound in (1) is at most a constant times
$$
 \frac{2^s}{(1+s-i)(1+s-j)}. \tag{2}
$$
To bound the omitted region $\min(a,b,d)<x^\delta$, take $L=\lfloor\log_2 x\rfloor$ and $w=\lfloor\delta\log_2 x\rfloor+1$. On a shell $s\le L$, a contributing box has $\min(i,j,k)\le w$. For $s\ge L/2$ and $0<\delta<1/12$, the sum of the normalized weights in (2) on that set is
$$
 \ll \frac{w+1}{s+1}\left(1+\log\frac{s+1}{w+1}\right).
$$
Indeed, if $i\le w$, the $j$-sum is $O((1+\log((s+1)/(i+1)))/(s+1))$, and symmetrically for $j$. For $k\le w$, write $j=s-k-i$ and split $1/((s-i+1)(k+i+1))$ into the sum of the two reciprocals divided by $s+k+2$; harmonic summation gives the same bound. Summing that last bound over all $k$ also gives $O(1)$ for the entire normalized shell. The shells $s<L/2$ therefore contribute $O(\sqrt x)$. Summing the geometric weights $2^s$ proves
$$
 \limsup_{x\to\infty}\frac1x\#\{\text{off-diagonal triples with }\min(a,b,d)<x^\delta\}
 \ll\delta(1+|\log\delta|). \tag{3}
$$
In particular the total count is $O(x)$, independently of EH.

## 2. Distribution on the interior

Use the following consequence of ordinary EH: for each fixed $0<\theta<1$ and each $J>0$,
$$
 \sum_{q\le X^\theta}\sup_{y\le X}
 \left|\pi(y;q,1)-\frac{\operatorname{Li}(y)}{\varphi(q)}\right|
 \ll_{\theta,J} X(\log X)^{-J}. \tag{4}
$$
This is exactly the fixed-residue form of [3, Conjecture 1.1]. For clarity, standard EH for $\Lambda$ implies it. Fix $\theta<\theta'<1$. From an ordinary endpoint estimate one inserts an endpoint grid of step $X/(\log X)^{J+3}$, uses $\theta'$ and a larger saving at each of the $O(\log^{J+3}X)$ positive grid points, and bounds the gaps by monotonicity and $\sum_{q\le X^\theta}1/\varphi(q)\ll\log X$. If starting with the dyadic statement in [4], first sum dyadic intervals down to $X^{1-\eta}$, for some $\eta>0$ small enough that $\theta'(1-\eta)>\theta$; below this endpoint the trivial bound $\sum_{q\le X^\theta}(y/q+1)\log X$ suffices. The coprimality subtraction from the full von Mangoldt sum is $O((\log X)^2)$ per modulus, then the prime number theorem supplies its main term. For the passage from $\Lambda$ to weighted primes in residue $1$, the summed prime-power discrepancy is $O(X^{1/2+o(1)})$, since each proper prime power $p^e\le X$ contributes only to moduli dividing $p^e-1$. Partial summation gives (4). No generalized EH or prime-pair conjecture is used.

Fix $0<\delta<1/12$. Restrict $a,b,d\ge x^\delta$, and impose $(a,b)=1$ by $\sum_{r\mid (a,b)}\mu(r)$, truncating to $r\le R=(\log x)^5$. The total absolute truncation error is $o_\delta(x)$: in any dyadic box, ignore primality and use $\#\{a,b:r\mid a,b\}\le 4AB/r^2$ for $r\le2\min(A,B)$ (zero otherwise). The bound per box is $O(DAB/R)$ and there are $O((\log x)^3)$ boxes with $DAB\le x$.

For a fixed $r\le R$, in the box $(A,B,D)$, fix $d$. The measure on $a$ counting $r\mid a$ and $da+1$ prime has interval discrepancy $O(e_{d,r}(X_A))$ against the density
$$
 s_{d,r}(u)\,du,\qquad s_{d,r}(u)=\frac{d}{\varphi(dr)\log(du+1)},\qquad
 e_{d,r}(X)=\sup_{y\le X}\left|\pi(y;dr,1)-\frac{\operatorname{Li}(y)}{\varphi(dr)}\right|,
$$
where $X_A=4DA+2$, and analogously for $b$ and $X_B=4DB+2$. Both $dr\le X_A^{1-\delta/3}$ and $dr\le X_B^{1-\delta/3}$ hold for all large $x$: in a contributing interior box $D\le x$, $A,B\ge x^\delta/2$, and $r$ is only polylogarithmic.

Keep $ab\le x/d$ exactly. For each $a$, replace the $b$-count on the interval truncated at $x/(ad)$; the error is $O(Ae_{d,r}(X_B))$, since the $a$-measure has total mass $O(A)$. The new $b$-integral is a nonnegative decreasing function of $a$, bounded by $O(B\log x)$ (using $d/\varphi(dr)\le E(d)\ll\log x$); its total variation is bounded by the same number. Stieltjes partial summation then gives error $O(B\log x\ e_{d,r}(X_A))$ on replacing the $a$-measure. Thus (4), applicable to the injective sequence of moduli $dr$ for fixed $r$, bounds the total per box and $r$ by $O(DAB(\log x)^{1-J})$. Summing over $r\le R$ and the boxes is $o_\delta(x)$ upon choosing $J>10$. Upper or lower endpoints that are integers are handled by the corresponding one-sided cumulative counts.

Let
$$
 W_x(t)=\int_{\substack{a,b\ge x^\delta\\ab\le x/t}}\frac{da\,db}{\log(ta)\log(tb)}.
$$
We may use $\log(ta)$ and $\log(tb)$ in place of $\log(ta+1)$ and $\log(tb+1)$: the relative error is $O_\delta(x^{-2\delta})$ uniformly. The absolute main terms are $O_\delta(x)$ by the estimate below. After summing over the partition, the interior count is
$$
 \sum_{r\le R}\mu(r)\sum_{d\ge x^\delta}\frac{d^2}{\varphi(dr)^2}W_x(d)+o_\delta(x). \tag{5}
$$
If the Möbius procedure includes the original diagonal, its exact contribution after Möbius inversion is $\pi(x+1)$, already $o(x)$; (5) can be obtained by starting with all interior triples, where the actual diagonal is empty once $x^\delta>1$.

## 3. Arithmetic and geometric constants

Set $G_r(d)=d^2/\varphi(dr)^2$. The mean $c_r=\lim_{Y\to\infty}Y^{-1}\sum_{d\le Y}G_r(d)$ exists for each squarefree $r$. Indeed, apart from the bounded periodic factors at primes dividing $r$, expand $E(d)^2$ by the squarefree divisor sum in Section 1 and use its absolute convergence after division by the divisor. By the Chinese remainder theorem the mean is the product of local means: at a prime $\ell$ it is $u_\ell=(1-1/\ell)+(1/\ell)(1-1/\ell)^{-2}$ if $\ell\nmid r$. If $\ell\mid r$, the two local values (whether $\ell\mid d$ or not) both equal $(\ell-1)^{-2}$, which is also the mean $v_\ell$. Absolute convergence and $G_r(d)\le E(d)^2/\varphi(r)^2$ give
$$
 \sum_{r\ge1}\mu(r)c_r=\prod_\ell (u_\ell-v_\ell)
 =\prod_\ell\left(1+\frac1{\ell(\ell-1)}\right)
 =\frac{\zeta(2)\zeta(3)}{\zeta(6)}. \tag{6}
$$
The final identity follows prime by prime from $(1-z^6)/((1-z^2)(1-z^3))=1+z^2/(1-z)$ for $z=1/\ell$.

The function $W_x(t)$ is decreasing, nonnegative, and vanishes for $t>x^{1-2\delta}$. By partial summation and the mean for fixed $r$,
$$
 \sum_{d\ge x^\delta}G_r(d)W_x(d)
 = c_r\int_{x^\delta}^\infty W_x(t)\,dt+o_{\delta,r}(x).
$$
For details, the discrepancy weight is $o_{\delta,r}(1)\big(x^\delta W_x(x^\delta)+\int_{x^\delta}^\infty W_x(t)\,dt\big)$, since the relative mean error is $o_r(1)$ uniformly for all endpoints beyond $x^\delta-1$. The endpoint term is $O_\delta(x/\log x)$: using $\log(ta),\log(tb)\ge2\delta\log x$, bound the area by $(x/t)(1+\log x)$. The integral is $O_\delta(x)$ by the following calculation. The same partial summation with the bound $\sum_{d\le Y}G_r(d)\ll Y/\varphi(r)^2$ bounds every weighted sum by $O_\delta(x/\varphi(r)^2)$. Therefore we may send $x\to\infty$ while $R=(\log x)^5$ grows in (5), by summable domination over $r$.

Write $L=\log x,\ u=\log a,\ v=\log b,\ w=\log t$ and $s=u+v+w$. On the plane at $s$, change to $\alpha=u/s,\ \beta=v/s$. Then
$$
 x^{-1}\int_{x^\delta}^\infty W_x(t)\,dt
 =\int_{3\delta L}^L e^{s-L}
 \int_{\substack{\alpha,\beta\ge\delta L/s\\\alpha+\beta\le1-\delta L/s}}
 \frac{d\alpha\,d\beta}{(1-\alpha)(1-\beta)}\,ds.
$$
The inner nonnegative integral is bounded for all $s$ by the full-simplex integral; for $s=L-z$ with $z\ge0$ fixed it tends to the same integral with threshold $\delta$. Dominated convergence with weight $e^{-z}$ gives this limit for the normalized expression. Finally let $\delta\downarrow0$; the full-simplex integral is $\int_0^1(-\log\alpha)/(1-\alpha)\,d\alpha=\zeta(2)$. Combining (3), (5), and (6) proves $N(x)\sim Cx$.

Partial summation gives $\sum_{[p-1,q-1]\le x}[p-1,q-1]^{-1}\sim C\log x$. Changing $p,q\le x+1$ to $p,q\le x$ in this weighted sum changes it by $O(1)$, since any prime omitted has $p-1>x-1$. Finally, expand $\omega^*(n)^2$ and sum over the common multiples. The floor error is at most $N(x)=O(x)$, which proves the assertion about the second moment.

## Corollary: the contribution beyond the lcm cutoff

Fan and Pomerance [5, after Theorem 5] ask for an asymptotic for the tail removed by the least-common-multiple cutoff. Under the same assumption as above,
$$
 \sum_{\substack{p,q\le x\\{}[p-1,q-1]>x}}\frac1{[p-1,q-1]}
 \sim (2-\zeta(2))\frac{\zeta(2)\zeta(3)}{\zeta(6)}\log x.
$$
Indeed, for the full square box $p,q\le x$, retain the weight $1/(dab)$. The diagonal contributes $O(\log\log x)$. In each dyadic box the weight divides (2) by $2^s$. Summing over shells $s\le2\log_2 x$, the omitted region where a variable is below $x^\delta$ contributes $O(\sqrt{\delta}(1+|\log\delta|)L)+o(L)$: use the full shell bound for $s\le\sqrt{\delta}L$ and the restricted shell bound otherwise. On the interior, the same Möbius truncation costs $O((\log x)^3/R)=o(1)$. Insert $1/a$ and $1/b$ into the two Stieltjes comparisons, and $1/d$ into the $d$-sum; on their dyadic intervals the respective suprema and variations are $O(1/A),O(1/B),O(1/D)$. Thus the error per box and $r$ is $O((\log x)^{1-J})$, and the mean calculation (6) is unchanged. The weighted integrand after the $a,b$ integrations is again decreasing in $d$, so the same partial summation applies, now with total integral $O(\log x)$ and endpoint term $O_\delta(1)$.

On scaling $(\log a,\log b,\log d)$ by $\log x$, the continuous integral divided by $\log x$ tends, as $x\to\infty$ then $\delta\downarrow0$, to
$$
 \int_0^1\int_0^{1-w}\int_0^{1-w}
 \frac{du\,dv\,dw}{(u+w)(v+w)}=\int_0^1(\log w)^2\,dw=2.
$$
Subtract the least-common-multiple-restricted harmonic sum, whose leading factor is $\zeta(2)$ times (6). This proves the corollary.

## Prior work and references

1. M. R. Murty and V. K. Murty, *A variant of the Hardy–Ramanujan theorem*, Hardy–Ramanujan J. **44** (2021), 32–40 (online January 2022), [doi:10.46298/hrj.2022.8343](https://doi.org/10.46298/hrj.2022.8343). Abstract, (1.3), and Lemma 2.5 in the [article](https://hrj.episciences.org/8343/pdf).
2. K. S. Fan, *The shifted prime-divisor function over shifted primes*, Ramanujan J. **66** (2025), article 44, [doi:10.1007/s11139-024-01016-z](https://doi.org/10.1007/s11139-024-01016-z). [§4, Conjecture 4.1 and (36)](https://arxiv.org/pdf/2406.05217#page=29) give the same constant using a heuristic based on an averaged two-polynomial Bateman–Horn approximation.
3. Y. Ding, V. Z. Guo and Y. Zhang, *On a conjecture of M. R. Murty and V. K. Murty II*, [arXiv:2209.01087v2](https://arxiv.org/pdf/2209.01087v2) (2022; revised 2023). Theorem 1.1 claims an EH deduction with the different constant $2\zeta(2)\zeta(3)/\zeta(6)$. Its Lemma 2.4 relies on replacing the lcm-restricted sum by a square-box sum with bounded error, which is false [5].
4. D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many primes*, Res. Math. Sci. **1** (2014), article 12, [doi:10.1186/s40687-014-0012-7](https://doi.org/10.1186/s40687-014-0012-7), Claim 8. The ordinary Elliott–Halberstam conjecture goes back to P. D. T. A. Elliott and H. Halberstam, [*A conjecture in prime number theory*](https://vivo.colorado.edu/display/pubid_44188), Symposia Mathematica **4** (1970), 59–72 (Rome symposium 1968–1969).
5. K. S. Fan and C. Pomerance, *Shifted-prime divisors*, [arXiv:2401.10427](https://arxiv.org/pdf/2401.10427#page=20), §8, Theorem 5; [author version](https://stvfan.github.io/files/papers/mmd052925.pdf), §§1.2 and 1.8. They prove the discarded region has size $\gg\log x$ in the weighted sum and discuss the corrected leading constant and a possible secondary term $-C\log\log x$ for the normalized second moment.
6. K. S. Fan and P. Pollack, *The maximal order of the shifted-prime divisor function*, [arXiv:2510.14167](https://arxiv.org/abs/2510.14167), §1. This records the second moment leading asymptotic as open and cites Gabdullin's correct-order bounds for all fixed moments.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identified the link to the Elliott–Halberstam conjecture, developed and checked the argument, and drafted the note. Alexey Kravatskiy directs the project and curates its results.
