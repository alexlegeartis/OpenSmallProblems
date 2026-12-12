# A short correlation proof of the two-family bound

This proves inequality (1) of the [original note](solution.md) by a different route. Its product and sum arguments then give the same exact maxima, with no change of scope.

Let $\mathcal D$ be a nontrivial hereditary family, and let $s$ be the largest star size divided by $|\mathcal D|$. Put $c=1-2s$. Given two cross-intersecting families, let $g$ indicate the upward closure of the first family in the entire Boolean cube. Set $g^*(S)=1-g([n]\setminus S)$; the second family lies in $\{g^*=1\}$. Let $x$ and $y$ be the proportions of $\mathcal D$ on which $g$ and $g^*$ are one, respectively. They bound the corresponding proportions of the original two families from above.

Equip the cube with the uniform law, write $a=\mathbb E g$, $b=1-a$, and let $u=a-x$, $v=b-y$. For $f=1-\mathbf1_{\mathcal D}$ the two covariances are $u$ and $v$ times the measure of $\mathcal D$. They are nonnegative by Harris's inequality. The least coordinate influence of $f$ is $2c$ times the measure of $\mathcal D$, by counting pairs that differ at one coordinate. Parseval gives nonconstant Fourier mass $ab$ for $g$. Thus [Chang, Liu and Liu, Theorem 1.2](https://arxiv.org/abs/2609.19123v1) gives
$$
uv\ge cab(u+v).
$$
If $xy=0$, the desired bound is immediate. If $c=0$, it follows from $x+y\le1$, since $x\le a$ and $y\le b$. Otherwise $cab>0$, and the positive spectral left-hand side excludes zero total covariance, so the displayed inequality forces $u,v>0$.

Write $m=u+v=1-x-y$. Cauchy–Schwarz gives
$$
\frac{mab}{uv}
=m+\frac{x(1-x)}{u}+\frac{y(1-y)}{v}
\ge \frac{m^2+\big(\sqrt{x(1-x)}+\sqrt{y(1-y)}\big)^2}{m}.
$$
With $A=\sqrt{(1-x)(1-y)}$ and $B=\sqrt{xy}$, the right-hand side is $(A+B)/(A-B)$, because $m=A^2-B^2$. Since $cmab/(uv)\le1$, we get $(1+c)B\le(1-c)A$, or $(1-s)B\le sA$. This inequality is monotone in both size variables (its left side increases and its right side decreases), so it holds for the original proportions. Multiplying through by $|\mathcal D|$ recovers the unnormalized inequality (1).
