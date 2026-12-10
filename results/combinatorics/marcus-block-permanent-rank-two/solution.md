**Theorem 1**. *Let $A$ be a complex Hermitian positive semidefinite matrix of rank at most two, arranged in $m$ by $m$ blocks of size $k$ by $k$. If $G_{ij}=\operatorname{per}(A_{ij})$, then $\operatorname{per}(A)\geq\operatorname{per}(G)$.*


The case $k=1$ is tautological; for $m\leq4$ we use Tubbenhauer’s Theorem 1A.1 [2]. Marcus’s general conjecture [1] has no rank restriction.

## Gaussian normalization

Write $A$ as a Gram matrix of vectors $v_{ij}\in\mathbb C^2$, $1\leq i\leq m$, $1\leq j\leq k$. If a vector is zero, both permanents vanish. Rescaling to unit vectors rescales both sides by the same factor. Let $Z$ be a standard circular complex Gaussian in $\mathbb C^2$, and let $P_i(Z)=\prod_{j=1}^k\langle v_{ij},Z\rangle$. The Gaussian moment formula gives $$\operatorname{per}(A)=\mathbb E\left|\prod_i P_i(Z)\right|^2,\qquad
 G_{ij}=\mathbb E[P_i(Z)\overline{P_j(Z)}].$$ In particular, $G$ is positive semidefinite and $G_{ii}\leq k!$, so $\operatorname{per}(G)\leq m!(k!)^m$.

The squared radius of $Z$ is gamma distributed with shape $2$ and scale $1$, independently of its uniform unit direction $z$. For a unit $v$, $|\langle v,z\rangle|^2$ is uniform on $[0,1]$, so its expected logarithm is $-1$. Jensen’s inequality yields $$\frac{\operatorname{per}(A)}{m!(k!)^m}\geq
 L_{m,k}:=\frac{(km+1)!}{m!(k!)^m e^{km}}.$$ The inequality $L_{4,3}>1$ follows by using $e<2719/1000$. For $m\geq4,k\geq3$, the ratio in the $k$ direction is at least $((km+2)/(e(k+1)))^m>1$. The ratio in the $m$ direction is $\prod_{j=2}^{k+1}(km+j)/((m+1)k!e^k)$, increasing in $m$; at $m=4$, arithmetic–geometric mean on $1,\ldots,k$ gives a lower bound $(7/e)^k/5>1$. For $k=2$, $L_{7,2}>1$ and $L_{m+1,2}/L_{m,2}=(2m+3)/e^2>1$ for $m\geq7$.

## Five and six pairs

Let $k=2$, $m\in\{5,6\}$. Put $t_i=|\langle v_{i1},v_{i2}\rangle|$, $g_i=(1+t_i^2)/2$, $U=\prod_i g_i$, and $b=1-U^{1/m}$. Write $w_i$ for the normalized symmetric tensor from the two vectors in packet $i$, and $M=m^{-1}\sum_i w_iw_i^*$. Let $\lambda$ be its largest eigenvalue, and $s=\max(\lambda,1/2)$. The Gram matrix of the $w_i$ is $G$ with unit diagonal after rescaling. If $W$ is a standard circular complex Gaussian in their tensor space, arithmetic–geometric mean bounds $\prod_i|\langle W,w_i\rangle|^2$ by $(W^*MW)^m$. The expectation of the latter is $m!$ times the complete homogeneous polynomial in the eigenvalues of $M$. It is symmetric and convex as a function of the eigenvalues; $(s,1-s,0)$ majorizes that spectrum. It follows that $$\frac{\operatorname{per}(G)}{m!2^m}\leq
 (1-b)^m h_m(s,1-s),\qquad h_m(x,y)=\sum_{j=0}^m x^j y^{m-j}.$$ Let $\ell_5=47/100,\ell_6=4/5$. Direct factorial comparison against $e<2719/1000$ gives $L_{m,2}>\ell_m$. We may therefore assume that the last upper bound exceeds $\ell_m$. In particular, $\lambda>1/2$, since $h_m(1/2,1/2)<\ell_m$.

Choose a unit leading eigenvector $w$ of $M$. For packet $i$, there is a unit $u_i$ for which the squared pure-state trace distance from $w_i$ to $u_i\otimes u_i$ is $e_i=(1-t_i)^2/[2(1+t_i^2)]\leq1-g_i$. Indeed, after aligning phases, the sum and difference of the two packet vectors give its orthogonal Schmidt directions. In this basis the reduced density of $w_i$ differs from the mean of the two one-vector projectors in operator norm by $t_i(1-t_i^2)/[2(1+t_i^2)]\leq(1-g_i)/2$. The mean squared distance from $w$ to the $w_i$ is $1-\lambda$. The triangle inequality for pure-state trace distance and Minkowski on the packet index show that some $u=u_i$ has squared distance at most $(\sqrt{1-\lambda}+\sqrt b)^2$ from $w$ to $u\otimes u$. Here we used $m^{-1}\sum_i(1-g_i)\leq b$. Since $M\succeq\lambda ww^*$, the raw mean of all $2m$ one-vector projectors has $u$-mass at least $$r=\lambda\bigl[1-(\sqrt{1-\lambda}+\sqrt b)^2\bigr]_+-b/2.$$

Tilt the uniform measure on $z$ by density $2|\langle u,z\rangle|^2$. Its relative entropy is $\log 2-1/2<1/5$. Under the tilted measure the expected log projection at a unit $v$ is $-1+|\langle u,v\rangle|^2-1/2$: in the basis $v,v^\perp$, the off-diagonal terms vanish and the required integrals are $2\int_0^1 t\log t\,dt=-1/2$ and $2\int_0^1(1-t)\log t\,dt=-3/2$. Applying Jensen after the measure change gives $$\frac{\operatorname{per}(A)}{m!2^m}
 \geq \ell_m \exp\!\bigl(2m(r-1/2)-1/5\bigr)
 \geq \ell_m(2mr+4/5-m).$$

#### Exact comparison.

Cover $1/2\leq\lambda\leq1$, $0\leq b\leq1/2$ by boxes of side $1/128$. On a box $[x,X]\times[y,Y]$, put $$\overline U=(1-y)^m h_m(X,1-X),\qquad
 \underline r=x[1-(a+c)^2]_+-Y/2,$$ where $a,c$ are upper roundings of $\sqrt{1-x},\sqrt{Y}$ to multiples of $1/10000$, obtained by comparing integer squares. Here $h_m(X,1-X)$ is increasing for $X\geq1/2$ by the same symmetric convexity. Boxes with $\overline U\leq\ell_m$ are handled by the baseline. On the other boxes, exact rational arithmetic gives $\ell_m(2m\underline r+4/5-m)\geq\overline U$. The accompanying script checks 237 boxes for $m=5$ and 19 for $m=6$, out of 4096 in each case. This completes both comparisons.

## AI Usage

This note is part of OpenSmallProblems, a project in automated mathematical research. OpenAI Dot develops and checks arguments and drafts notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. M. Marcus and H. Minc, *Permanents*, Amer. Math. Monthly **72** (1965), 577–591. [DOI](https://doi.org/10.1080/00029890.1965.11970575).
2. D. Tubbenhauer, *Positivity in symmetric webs and block permanents* (2026). [arXiv:2611.22058](https://arxiv.org/abs/2611.22058).
