# Weighted Sidon sets: exact pressure, phase transitions, and typical spatial profile

Alexey Kravatskiy  
6 December 2026

## Statements

A subset $A$ of $[n]=\{1,\ldots,n\}$ is **Sidon** if its unordered two-term sums, allowing equal summands, are distinct. All logarithms are natural. Let

$$
Z_n(\lambda)=\sum_{A\subseteq[n]\ {\rm Sidon}}\lambda^{|A|},
\qquad \mathbb{P}_{n,\lambda}(A)=\lambda^{|A|}/Z_n(\lambda),\qquad \lambda>0.
$$

Cameron and Erdős [1] initiated the enumeration problem ([Erdős Problem #861](https://www.erdosproblems.com/861)). Yang's Theorem 1.3 [2] already gave $\log Z_n(1)\sim\frac12\log(5)\sqrt n$. The results below extend it to weighted counts and describe the location of points in a typical Sidon set. Earlier total and fixed-size bounds and results about Sidon sets in a random host are in [5]. That random-host model is different from $\mathbb{P}_{n,\lambda}$.

**Theorem 1 (Pressure and transitions).** Set

$$
f_a(\lambda)=\frac{\log(1+a\lambda)}{\sqrt a},
\qquad C(\lambda)=\max_{a\in\mathbb Z_{\ge1}} f_a(\lambda).
$$

Then $\log Z_n(\lambda)=(C(\lambda)+o(1))\sqrt n$, uniformly on compact activity intervals in $(0,\infty)$. Let $z_*>0$ be the unique positive solution to $\log(1+z)=2z/(1+z)$. For every integer $a\ge1$ there is exactly one transition $\lambda_a\in(z_*/(a+1),z_*/a)$, with precisely $a$ and $a+1$ as maximizing widths. Everywhere else the width is unique. At $\lambda_a$ the optimum changes from $a+1$ to $a$ as $\lambda$ increases; the derivative of $C$ with respect to $\log\lambda$ jumps strictly upward. The transitions accumulate only at zero.

**Theorem 2 (Spatial profile).** If the maximizing width $a$ is unique and $T=\lambda\sqrt a/(1+a\lambda)$, then for every $\varepsilon>0$ there is $c>0$ such that, for all large $n$,

$$
\mathbb{P}_{n,\lambda}\left[
\max_{J\subseteq[n]\ {\rm interval}}
\left|\,|A\cap J|-\frac{T|J|}{\sqrt n}\right|>\varepsilon\sqrt n
\right]\le e^{-c\sqrt n}.
$$

In particular, at $\lambda=1$ the width is $a=4$ and $T=2/5$.

**Corollary 3 (Fixed sizes and coexistence).** Let $a$ be any maximizing width at $\lambda$, including either one at a transition. Put $\rho=\lambda\sqrt a/(1+a\lambda)$ and $H(x)=-x\log x-(1-x)\log(1-x)$. For any integers $k=k(n)$ with $k/\sqrt n\to\rho$,

$$
\log\#\{A\subseteq[n]\ {\rm Sidon}:|A|=k\}
=\left(\frac{H(\rho\sqrt a)}{\sqrt a}+\rho\log a+o(1)\right)\sqrt n.
$$

At a transition, every fixed positive neighborhood of either one-sided slope of $C$ with respect to $\log\lambda$ has probability $\exp(-o(\sqrt n))$ for $|A|/\sqrt n$. For any fixed positive enlargement of the interval between the slopes, its complement has probability $\exp(-\Omega(\sqrt n))$. This is coexistence only on the exponential scale: it does not determine the limiting mixture weights or counts at intermediate cardinalities. When the maximizing width is unique, Theorem 2 still holds after conditioning on any such size sequence, with possibly a different $c$.

## 1. Weighted container estimates

We use Yang's [Section 4](https://arxiv.org/html/2611.39808v1#S4), particularly Lemmas 4.1 and 4.4–4.7 and Claim 4.8 [2]. For arbitrarily small fixed $\delta>0$, all Sidon sets are covered by at most $\exp(\delta\sqrt n)$ coarse containers $U$ of size $O_\delta(\sqrt n)$, after rescaling the coarse parameter for natural logarithms. For each $U$, the proof of Theorem 2.3 and Lemma 4.6 encodes every Sidon set in $U$ by an inner container $C$, a removal record and a retained subset selecting at most one element of each small part $P\in\mathcal{P}(C)$. The small parts are disjoint. The number of joint inner-container and removal records per $U$ is $\exp(o(\sqrt n))$. The records remove at most $n^{o(1)}+O_\delta(\sqrt n/L)=o(\sqrt n)$ elements with $L=(\log n)^{1/3}$ up to a constant: delete one endpoint per short pair as needed, and then at most one point per large part. The retained and removed elements are recorded with their original positions.

Set $\phi_C(x)=|P|^{-1/2}$ for $x$ in a small part $P$, and zero otherwise. The function vanishes outside $[n]$. Yang's estimates also give, uniformly in the inner containers for fixed coarse parameter,

$$
\Phi(C)=\sum_x\phi_C(x)=\sum_{P\in\mathcal{P}(C)}\sqrt{|P|}
\le (1+o(1))\sqrt n,\qquad
R(C)=\sum_{d\ge1}\left(\sum_x\phi_C(x)\phi_C(x+d)-1\right)_+=o(n).
$$

For site weights $0<w_x\le M$ with $M$ fixed, write $Z_n(w)$ for the sum where $A$ weighs $\prod_{x\in A}w_x$. The removed weights in each record cost at most $\max(1,M)^{o(\sqrt n)}$, while the sum over retained subsets is bounded above by the unrestricted product of one-element choices. Consequently

$$
\log Z_n(w)\le
\delta\sqrt n+o(\sqrt n)+
\max_C\sum_{P\in\mathcal{P}(C)}\log\left(1+\sum_{x\in P}w_x\right).
\tag{1}
$$

The small error is uniform over these weights for fixed $\delta,M$. This step does not assume the choices in an actual Sidon set are independent.

## 2. Exact pressure, widths, and fixed sizes

For $w_x=\lambda$, each part of size $m$ contributes at most $C(\lambda)\sqrt m$ to (1). The bound on $\Phi(C)$ gives the pressure upper bound on sending $\delta$ to zero. On each compact activity interval the values $f_a(\lambda)$ tend uniformly to zero as $a\to\infty$ while $f_1(\lambda)$ is bounded away from zero. Only finitely many widths can maximize there.

For the lower bound fix a width $a$, and take the largest prime $q$ with $a q(q-1)\le n$. The prime number theorem gives $q=(1+o(1))\sqrt{n/a}$. Ruzsa's modular Sidon set [3, Section 2] consists of $q-1$ residues modulo $q(q-1)$. For a generator $g$ of $\mathbb{F}_q^\times$, choose $x_i\equiv i\pmod{q-1}$ and $x_i\equiv g^i\pmod q$, for $i$ modulo $q-1$. A modular sum collision gives the product and sum of the two field elements, hence their unordered pair, with multiplicity. For each residue select no representative or one of its $a$ representatives in $[a q(q-1)]$. Every resulting set is Sidon: a sum collision would identify the residue multiset, and each selected residue has a unique representative. This uses the same modular lifting as Saxton and Thomason [4] at width four. Here its contribution is $(1+a\lambda)^{q-1}$, proving the matching lower bound. On a compact activity interval there are only finitely many relevant $a$, so the bounds are uniform there.

For continuous width $u>0$, the derivative of $\log(1+\lambda u)/\sqrt u$ has the sign of $G(\lambda u)$, where $G(z)=2z/(1+z)-\log(1+z)$. Since $G'(z)=(1-z)/(1+z)^2$, $G(0)=0$, $G(2)>0$, and $G(z)\to-\infty$, the unique positive zero $z_*$ exceeds 2. The continuous objective increases up to $z_*/\lambda$ then decreases. The candidate integer widths are the floor and ceiling of $z_*/\lambda$ (or just 1 if it is below 1).

On $(z_*/(a+1),z_*/a)$ write $D=f_a-f_{a+1}$. Strict unimodality makes $D$ negative at the left endpoint and positive at the right. Moreover,

$$
D'(\lambda)=\frac{\sqrt a}{1+a\lambda}-
             \frac{\sqrt{a+1}}{1+(a+1)\lambda}
$$

has the sign of $\lambda\sqrt{a(a+1)}-1$, positive throughout the displayed interval because $z_*>2$. Thus each transition is unique and the derivative jump is $\lambda_a D'(\lambda_a)>0$. Yang checks directly that the unique width at $\lambda=1$ is four [2, (4.8)].

For size $k$, the modular construction gives $\binom{q-1}{k}a^k$ sets. If $k/\sqrt n\to\rho$ as in Corollary 3, then $0<\rho\sqrt a<1$, and Stirling's formula gives the rate in the corollary. Its constant is also $C(\lambda)-\rho\log\lambda$, exactly the upper bound from $\lambda^k\#\{|A|=k\}\le Z_n(\lambda)$. Taking one such size sequence at each slope proves both fixed neighborhoods have full exponential rate. The identity $\mathbb{E}_{n,\lambda} e^{h|A|}=Z_n(\lambda e^h)/Z_n(\lambda)$, exponential Markov and the right derivative at $h=0$ control the upper tail beyond the larger slope with $h>0$; the left derivative and $h<0$ handle the tail below the smaller slope.

## 3. Concentration for every interval

Fix an activity with unique maximizing width $a$ and let $T$ be as in Theorem 2. Multiply the site weights in an interval $J$ by $e^h$, and denote the resulting sum by $Z_{n,J}(\lambda,h)$. For a small part $P$, put $m=|P|$, $r=|P\cap J|$, $F_P(h)=\log(1+\lambda(m-r)+\lambda r e^h)$. For all sufficiently small $|h|$ and uniformly in $m,r$,

$$
F_P(h)\le C(\lambda)\sqrt m+hT r/\sqrt m+K h^2\sqrt m .
\tag{2}
$$

Indeed for $m=a$, equality holds at zero, $F_P'(0)=Tr/\sqrt a$ and $0\le F_P''(h)\le1/4$. For $m\ne a$, the strict gap $C(\lambda)-\sup_{m\ne a} f_m(\lambda)>0$ is uniform (the normalized tail tends to zero), and the change in $F_P(h)/\sqrt m-hTr/m$ is at most $|h|(1+T)$.

Fix the coarse parameter $\delta$. Choose an integer $u=o(n)$, common to all these containers, with $(\sqrt n+\max_CR(C))/u\to0$, and define $g(y)=u^{-1}\sum_{x=y}^{y+u-1}\phi_C(x)$ for $y\in\mathbb{Z}$. It is supported in $I=[2-u,n]\cap\mathbb Z$ and $\sum g=\sum\phi_C$. Write $\phi=\phi_C$. Then

$$
\begin{aligned}
\|g\|_2^2
&=\frac1u\sum_x\phi(x)^2+
\frac{2}{u^2}\sum_{1\le d<u}(u-d)\sum_x\phi(x)\phi(x+d)\\
&\le \frac{\Phi(C)}{u}+\frac{u-1}{u}+\frac{2R(C)}{u}
\le1+o(1).
\end{aligned}
$$

The replacement of $\sum_{x\in J}\phi(x)$ by $\sum_{y\in J}g(y)$ costs at most the $\phi$-mass in the two $O(u)$-size boundary neighborhoods. For a union $V$ of a fixed number of intervals of total length $O(u)$, this mass is bounded by the $g$-mass of $V-\{0,\ldots,u-1\}$, since that expanded set receives the full mass of each $x\in V$. By Cauchy–Schwarz this is $O(\sqrt u)=o(\sqrt n)$, uniformly in $J$.

Sum (2), perform this replacement, and apply Cauchy–Schwarz to the sum of $g(y)(C(\lambda)+Kh^2+hT 1_J(y))$ over $I$. Substituting into (1) gives

$$
\frac{\log Z_{n,J}(\lambda,h)}{\sqrt n}
\le \sqrt{(1-\tau)(C(\lambda)+Kh^2)^2+
          \tau(C(\lambda)+Kh^2+hT)^2}+\delta+o(1),
\qquad \tau=|J|/n.
$$

Here replacing $|I|$ by $n$ costs $o(1)$ in the normalized bound. The square root is $C(\lambda)+hT\tau+O(h^2)$ uniformly in $J$, since $C(\lambda)>0$. The exact leading constant for the denominator is $C(\lambda)$. Apply exponential Markov with $h$ of either sign fixed sufficiently small and then choose $\delta<|h|\varepsilon/4$: each violation has probability at most $\exp(-c'\sqrt n)$ uniformly over $J$. A union bound over at most $(n+1)^2$ intervals proves Theorem 2. For size sequences in Corollary 3, conditioning divides the violation probability by $\exp(-o(\sqrt n))$, so the exponential concentration remains valid.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. P. J. Cameron and P. Erdős. On the number of sets of integers with various properties. In *Number Theory: Proceedings of the First Conference of the Canadian Number Theory Association, Banff 1988*, pp. 61–80. de Gruyter, Berlin, 1990. [doi:10.1515/9783110848632-008](https://doi.org/10.1515/9783110848632-008).
2. T. Yang. Hypergraph containers with deferred constraints. [arXiv:2611.39808v1](https://arxiv.org/abs/2611.39808v1), 29 November 2026.
3. I. Z. Ruzsa. Solving a linear equation in a set of integers I. *Acta Arithmetica* **65**(3) (1993), 259–282. [doi:10.4064/aa-65-3-259-282](https://doi.org/10.4064/aa-65-3-259-282).
4. D. Saxton and A. Thomason. Hypergraph containers. *Inventiones Mathematicae* **201**(3) (2015), 925–992. [doi:10.1007/s00222-014-0562-8](https://doi.org/10.1007/s00222-014-0562-8).
5. Y. Kohayakawa, S. J. Lee, V. Rödl, and W. Samotij. The number of Sidon sets and the maximum size of Sidon sets contained in a sparse random set of integers. *Random Structures & Algorithms* **46**(1) (2015), 1–25. [doi:10.1002/rsa.20496](https://doi.org/10.1002/rsa.20496).
