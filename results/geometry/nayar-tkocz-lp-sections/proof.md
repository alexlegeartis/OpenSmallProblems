# The Nayar–Tkocz section conjecture from log–Brunn–Minkowski

Alexey Kravatsky · December 5, 2026

## Statement

For $p>0$ let $B_p^n=\{x\in\mathbb R^n:\sum_i|x_i|^p\le1\}$ and $D_t=\operatorname{diag}(e^{t_1},\ldots,e^{t_n})$. For every linear subspace $H\subseteq\mathbb R^n$, the function $V_{p,H}(t)=\operatorname{vol}_H(H\cap D_tB_p^n)$ is log-concave on $\mathbb R^n$, with intrinsic Lebesgue measure on $H$. This proves the entire $p>1$ conjecture of [Nayar–Tkocz (2018 preprint, 2020 publication), §1 after Theorem 1](https://arxiv.org/html/1810.02038v2#S1). The proof uses [OpenAI's symmetric log–Brunn–Minkowski theorem (2026), Theorem 1.1](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-logarithmic-Brunn-Minkowski-conjecture-September-23-2026/paper.pdf).

## Proof

If $H=\{0\}$ the result is constant. Otherwise put $k=\dim H$, $Q(t)=\prod_i[-e^{t_i},e^{t_i}]$, $K_t=H\cap Q(t)$ and $F(t)=\operatorname{vol}_H(K_t)$.

**Rectangular sections.** For $0<\lambda<1$, let $W$ be the logarithmic Wulff interpolation of $K_s$ and $K_t$ in $H$. Thus each $x\in W$ satisfies $\langle x,v\rangle\le h_{K_s}(v)^{1-\lambda}h_{K_t}(v)^\lambda$ for every nonzero $v\in H$, using homogeneity to pass from unit vectors. At $v=\pm\pi_He_i$ the displayed bound is at most $e^{(1-\lambda)s_i+\lambda t_i}$. A zero coordinate projection imposes no constraint. Hence $W\subseteq K_{(1-\lambda)s+\lambda t}$. Each $K_t$ is a bounded origin-symmetric convex body with nonempty relative interior. The symmetric logarithmic Brunn–Minkowski inequality inside $H$ gives
$$
 F((1-\lambda)s+\lambda t)\ge\operatorname{vol}_H(W)\ge F(s)^{1-\lambda}F(t)^\lambda .
$$

**Transfer to finite $p$.** Let $\rho_p(u)=p\exp(pu-e^{pu})$. Its logarithm is concave, and substituting $v=e^{pu}$ gives
$$
e^{-r^p}=\int_{\log r}^\infty\rho_p(u)\,du\quad(r\ge0,\ \log 0=-\infty).
$$
Apply this independently to $r=e^{-t_i}|x_i|$. Tonelli's theorem gives the identity
$$
I(t):=\int_H\exp\!\left(-\sum_i(e^{-t_i}|x_i|)^p\right)\,dx
 =\int_{\mathbb R^n}F(t+u)\prod_i\rho_p(u_i)\,du .
$$
The right integrand is jointly log-concave, so [Prékopa's marginal theorem (1973)](https://doi.org/10.1016/0047-259X(73)90024-9) gives log-concavity of $I$. The sublevel set of the sum in the exponent at level $a>0$ has volume $a^{k/p}V_{p,H}(t)$ by homogeneity. A second application of Tonelli gives
$$
 I(t)=\int_0^\infty e^{-a}a^{k/p}V_{p,H}(t)\,da
     =\Gamma(1+k/p)V_{p,H}(t).
$$
Division by this positive constant completes the proof, including $0<p<1$, since only the boxes had to be convex.

## Scope and attribution

As $p\to\infty$, the inclusions $n^{-1/p}Q(t)\subseteq D_tB_p^n\subseteq Q(t)$ give convergence to the box profile. Its all-dimensional equivalence to symmetric log–Brunn–Minkowski is the known cube formulation of [Saroglou (2013 preprint, 2015 publication)](https://arxiv.org/abs/1311.4954). The finite-$p$ transfer above uses the [logarithmic inequality proposed by Böröczky–Lutwak–Yang–Zhang (2012), (1.4)](https://www.renyi.hu/~carlos/log-brunn-minkowski-planar-pub.pdf) and proved by OpenAI in 2026. The upstream theorem has a [Lean formalization](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/docs/091.md); this note's transfer is not formalized. No priority claim is made. OpenAI's Dot assisted with mathematical exploration and drafting.
