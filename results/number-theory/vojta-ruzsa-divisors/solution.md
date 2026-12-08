# Vojta's Conjecture Implies Ruzsa's Near-Square Divisor Conjecture

**Alexey Kravatskiy · 8 December 2026**

**Abstract.** The rational-point case of Vojta's truncated-counting conjecture implies that, for each $\varepsilon>0$, the number of positive divisors of $n$ in $[x,x(1+n^{-\varepsilon})]$ is bounded independently of $n$ and $x$. At $x=\sqrt n$ this gives the near-square divisor conjecture attributed to Ruzsa by Erdős and Rosenfeld in 1997.

**Theorem.** Assume Vojta's Conjecture 2.3 [1] for rational points on products of projective lines, with the coordinate divisors over $0,1,\infty$. For each $\varepsilon>0$ there exists an integer $B_\varepsilon$ such that for all positive integers $n$ and all real $x>0$,
$$
\#\{d\in\mathbb Z_{>0}:d\mid n,\ x\le d\le x(1+n^{-\varepsilon})\}
\le B_\varepsilon .
$$

The interval in the question recorded on p. 358 of Erdős and Rosenfeld [2] has length $(\sqrt n)^{1-\eta}=n^{1/2-\eta/2}$ for fixed $\eta>0$. Setting $x=\sqrt n$ and $\varepsilon=\eta/2$ gives the bound in the question, including the endpoints. The modern formulation with length $n^{1/2-\varepsilon}$ is [Erdős Problem #886](https://www.erdosproblems.com/886). Taking $x=n^\theta$ also gives Letendre's Conjecture 2 [3], with a bound depending only on $\varepsilon$ and not on $\theta$. Letendre's Theorem 1 gives an unconditional estimate in terms of arithmetic functions of $n$; the bound here is conditional.

## Proof

It suffices to take $0<\varepsilon\le1$. Fix an integer $m>2/\varepsilon$ and put $\delta=\varepsilon/2$. On $X=(\mathbb P^1_{\mathbb Q})^m$ let $\pi_i$ be the coordinate projections and set
$$
D=\sum_{i=1}^m\pi_i^*([0]+[1]+[\infty]),\qquad
L=\mathcal O_X(1,\ldots,1).
$$
In each factor the three points are distinct, so at any point of $X$ the components of $D$ are locally distinct coordinate hyperplanes. Thus $D$ has simple normal crossings. Also $K_X+D\sim L$, and $L$ is ample. For coprime integers $u,v$, write $h(u/v)=\log\max(|u|,|v|)$.

Vojta's Conjecture 2.3, Eq. (2.3.1) in [1], with $r=1$ and $S=\{\infty\}$, gives a proper Zariski-closed set $Z\subsetneq X$ and a constant $C$ such that
$$
(1-\delta)\sum_{i=1}^m h(z_i)\le N^{(1)}(D,P)+C
\quad\text{for }P=(z_1,\ldots,z_m)\in X(\mathbb Q)\setminus(Z\cup D).
\tag{1}
$$
The discriminant term is zero for rational points. On the product model over $\mathbb Z$, the count $N^{(1)}(D,P)$ charges $\log p$ once for each prime $p$ at which $P$ reduces into the support of $D$, even if several components meet $P$ modulo $p$. This is the truncation in §1 of [1], applied to the whole divisor. A change of fixed model would only alter $C$ by a bounded amount.

Let $A$ be the set of divisors in the theorem, and suppose it is nonempty. Put $a=\min A$ and $T=\{b/a:b\in A\setminus\{a\}\}$. For a tuple $P\in T^m$, write $z_i=b_i/a=u_i/v_i$ in lowest terms with $u_i,v_i>0$. Both $u_i$ and $v_i$ divide $n$, and $u_i>v_i$. Because $b_i-a\le xn^{-\varepsilon}\le b_i n^{-\varepsilon}$, we have
$$
1\le u_i-v_i\le u_i n^{-\varepsilon}, \qquad h(z_i)=\log u_i\le\log n.
$$
A prime contributes to $N^{(1)}(D,P)$ exactly when it divides $\prod_i u_i v_i(u_i-v_i)$. All primes from the factors $u_iv_i$ already divide $n$, and the remaining primes are bounded by the prime support of the differences. Thus
$$
\begin{aligned}
N^{(1)}(D,P)
&\le \log\operatorname{rad}(n)+\sum_{i=1}^m\log(u_i-v_i)\\
&\le \sum_{i=1}^m h(z_i)+(1-m\varepsilon)\log n .
\end{aligned}
$$
If $P\notin Z$, then (1) implies
$$
(m\varepsilon-1)\log n\le \delta\sum_i h(z_i)+C
\le m\delta\log n+C.
$$
Since $m\varepsilon/2>1$, the inequality fails for all sufficiently large $n$, with a threshold independent of $x$. For each such $n$, the whole grid $T^m$ lies in $Z$.

The affine chart $\mathbb A^m\subset X$ is dense, so $Z\cap\mathbb A^m$ is contained in the zero set of a nonzero polynomial $f$. Let $d$ be its maximum degree in any one variable. A nonzero polynomial of these degrees cannot vanish everywhere on $T^m$ if $|T|>d$. Indeed, after fixing the first $m-1$ coordinates, the univariate root bound shows that each coefficient in the last variable vanishes throughout $T^{m-1}$, and induction on $m$ concludes the argument. Hence $|A|=|T|+1\le d+1$. Each of the finitely many smaller $n$ has at most $n$ positive divisors, giving the claimed uniform constant.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI's Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. P. Vojta, *A more general ABC conjecture*, International Mathematics Research Notices 1998 (1998), no. 21, 1103–1116. [DOI](https://doi.org/10.1155/S1073792898000658); [§1](https://arxiv.org/pdf/math/9806171#page=4), [Conjecture 2.3](https://arxiv.org/pdf/math/9806171#page=6).
2. P. Erdős and M. Rosenfeld, *The factor-difference set of integers*, Acta Arithmetica 79 (1997), no. 4, 353–359. [DOI](https://doi.org/10.4064/aa-79-4-353-359); [p. 358](https://bibliotekanauki.pl/articles/1390928.pdf#page=6).
3. P. Letendre, *Divisors of an integer in a short interval*, Integers 26 (2026), Paper A115. [Conjectures 1–2 and Theorem 1](https://math.colgate.edu/~integers/aa115/aa115.pdf#page=2); [DOI](https://doi.org/10.5281/zenodo.23217012).
