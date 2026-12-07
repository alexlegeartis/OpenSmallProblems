# The sharp planar Firey difference-body deficit

## Abstract

We determine the largest area of a planar Firey difference body at each value of a marked inscribed-parallelogram area ratio. Extremizers are explicit hexagons in one range and parallelograms in the other. The exact profile gives a sharp linear deficit bound and a containment estimate. The proof extends the quadratic support-energy method to all finite $p>1$.

## Statement

Write $K=z+C\subset\mathbb R^2$, where $C=-C$ is a convex body and $0\in K$; thus $\pm z\in C$. Fix $1<p<\infty$, set $1/p+1/q=1$, and let $D=K\oplus_p(-K)$, whose support function is $(h_K^p+h_{-K}^p)^{1/p}$. Let $|\cdot|$ be area. For $z\ne0$, define
$$
 A=2\max_{v\in C}|\det(z,v)|,\qquad r=\frac{|C|}{A}\in[1,\infty).
$$
Here $A$ is the area of the largest inscribed parallelogram $P=\operatorname{conv}\{\pm z,\pm v\}$ of $C$ with that prescribed diagonal, equivalently the area of the largest one in $K$ whose diagonal is $[0,2z]$. Define
$$
 \beta=2^{1/p},\quad f(s)=((s+1)^p+(s-1)^p)^{1/p},\quad
 \psi_p(s)=\beta^2-f'(s)^2\quad(s\ge1),\qquad
 M_p(a)=\int_a^\infty\psi_p(s)\,ds.
$$
The **exact upper envelope at each fixed $r$** is
$$
 \boxed{\quad \frac{|D|}{|K|}\ \le\ \beta^2+\frac{M_p(\max\{1,r/2\})}{r}.\quad} \tag{1}
$$
All equality cases for finite $r$, up to nonsingular linear maps fixing the origin, are $K=e_1+C$ with
$$
 C=
 \begin{cases}
 \operatorname{conv}\big(\{(\pm1,0)\}\cup\{(\pm(r-1),\pm1)\}\big),&1\le r\le2,\\[1mm]
 [-r/2,r/2]\times[-1,1],&2\le r<\infty .
 \end{cases} \tag{2}
$$
The signs in the second set are independent. At $r=1$ this is a parallelogram with the marked origin a vertex; for $1<r<2$ it is a hexagon; at $r=2$ both branches are the same square with the marked origin a side midpoint. For $r>2$ the marked origin is in the interior. If $z=0$, define $r=\infty$; the right side of (1) is $\beta^2$, attained by every such $K$ because $D=\beta K$.

In particular, put $J_p=M_p(1)$ and $\kappa_p=\beta^2+J_p$. Then for $z\ne0$,
$$
\kappa_p-\frac{|D|}{|K|}\ \ge\ J_p\left(1-\frac{A}{|K|}\right). \tag{3}
$$
The coefficient is optimal, and the complete equality locus of (3) comprises the first branch of (2), including both endpoints. The centered case attains (3) with the degenerate convention $A=0$. For $z\ne0$ and $r>2$, (1) is strictly stronger than (3). The sharp constant of [Fradelizi–Manui–Meyer–Ndiaye 2026, Corollary 29](https://arxiv.org/html/2607.03582v1#S4) is $\kappa_p=2+2\Gamma(1+1/q)^2/\Gamma(1+2/q)$.

## Proof

Both the ratio and $r$ are invariant under nonsingular linear changes; the Firey operation commutes with these changes by the support formula. For $z\ne0$, normalize $z=e_1$ and write $H(t)=h_C(1,t)$, $b=h_C(0,1)>0$, $m=\min H$. Then $H\ge1$, $H$ is convex, coercive and $b$-Lipschitz, and $A=2b$. These follow from $\pm e_1\in C$, and from writing $H(t)$ as the supremum of $x+ty$ over $(x,y)\in C$ with $|y|\le b$ and with both extreme $y$-values attained. The slope-chart support of $D$ is $F(t)=f(H(t))$.

For an origin-symmetric body with circular support $w(\theta)$, the usual planar area formula and $\pi$-periodicity give area $\int_{-\pi/2}^{\pi/2}(w^2-w'^2)\,d\theta$. It follows from the boundary parametrization $w e+w'e^\perp$ and Green's theorem for a smooth positive-curvature support. Convolution of the angular support with smooth approximate identities, plus the support of a disk tending to zero, extends it to Lipschitz supports by uniform support convergence and $L^2$ convergence of derivatives. Angular convolution represents rotation Minkowski averaging, and so preserves support functions. In the chart $t=\tan\theta$, if $G(t)=w(\theta)/\cos\theta$, then
$$
 (w^2-w'^2)d\theta=-G'(t)^2dt
              +d\left(\frac{tG(t)^2}{1+t^2}\right).
$$
Apply this to $G=F$ and $G=\beta H$ on $[-T,T]$, then subtract before passing to infinity. The difference of boundary terms vanishes because $f(s)=\beta s+O(s^{-1})$. Indeed the function $((1+x)^p+(1-x)^p)^{1/p}$ is smooth and even near 0; expressing $f(s)$ as $s$ times this function at $1/s$ also yields $f'(s)=\beta+O(s^{-2})$. For $p>1$, $f$ is strictly convex (the two-component vectors on this affine ray at distinct values are not positively proportional), so $0<f'(s)<\beta$ for all finite $s\ge1$, with the right derivative at 1. The chain rule holds a.e. even if $H=1$ on a whole interval, by extending $f$ as a $C^1$ function through the endpoint. Consequently $\psi_p>0$ is continuous and integrable and
$$
 |D|-\beta^2|C|
  =\int_{\mathbb R}\psi_p(H)|H'|^2\,dt
  \le b\int_{\mathbb R}\psi_p(H)|H'|\,dt
  =2b M_p(m). \tag{4}
$$
The last equality integrates the absolutely continuous antiderivative of $\psi_p(H)\,H'$ along each monotone branch of $H$. Its minimum plateau, if any, contributes zero.

Choose $t_0$ attaining $m$. Origin symmetry gives
$$
 C\subset\{(x,y): |x+t_0 y|\le m,\ |y|\le b\},
$$
whose area is $4bm$. Therefore $m\ge r/2$, and independently $m\ge1$. Since $M_p$ is strictly decreasing, this proves (1).

Equality in (1) requires $m=\max(1,r/2)$ and $|H'|\in\{0,b\}$ a.e.; the latter follows from $\psi_p>0$. If $1\le r\le2$, then $m=1$. On the open intervals outside its compact minimum plateau, a convex $H$ is strictly decreasing or increasing. Monotonicity of $H'$, together with the allowed slopes, forces $H(t)=\max\{1,a+bt,d-bt\}$ for some $a,d$ with $a+d\le2$. Also $a+d\ge0$, since for any $(x_0,b)\in C$ comparison against it and its negative gives $a\ge x_0$ and $d\ge-x_0$. The shear $(x,y)\mapsto(x-(a-d)y/(2b),y)$, and then vertical scaling $y\mapsto y/b$, preserve $e_1$ and give the support $\max(1,u+|t|)$ with $u=(a+d)/2\in[0,1]$. The support on this chart determines the centrally symmetric body by homogeneity, continuity and reflection; it is the first shape in (2) with $u$ in place of $r-1$. Its area is $2(1+u)$, and $A=2$, so $u=r-1$. Conversely its support verifies both equality requirements. If $r\ge2$, then $m=r/2$ and the containing parallelogram above has area exactly $|C|$. Equal area and containment of convex bodies force equality of the bodies. Shear by $(x,y)\mapsto(x+t_0y,y)$ and scale vertically to obtain the second shape. Its $H=r/2+|t|$ attains (4) and (1). At $r=2$ these independent descriptions agree.

The square $[0,1]^2$ is a nonsingular linear image of the $r=1$ extremizer. Its Firey difference body has the two same-sign unit-square quadrants and two mixed quadrants equal to positive $\ell_q^2$-ball quadrants up to reflection, by Hölder duality applied to its support and the bounds $|x_i|\le1$. This gives the stated beta-integral value of $\kappa_p$ directly. At $p=2$, $\psi_2(s)=2/(1+s^2)$; thus (1) reads
$$
 \frac{|D|}{|K|}\le 2+\frac{\pi-2\arctan(\max\{1,r/2\})}{r}.
$$

## Relation to previous work

Corollary 29 of Fradelizi, Manui, Meyer and Ndiaye [1] gives the sharp unconditioned bound. Kitamura [2] proved the equality direction posed as Conjecture 5 by a different argument based on fiber rigidity. Our result instead fixes the marked-area ratio $r$ and finds the exact maximum and all extremizers at each such ratio.

Wang [3] gives a $p=2$ support-energy identity, a cut-angle deficit and a formula for translated parallelograms. In his identity set $\ell(\theta)=\cos\theta$ after normalizing the translation to $e_1$. Changing from angle to slope on the half-circle takes the stated integrand to $H'(t)^2/(1+t^2)\,dt$. By symmetry this is exactly the quadratic case of the energy identity above. In particular, the $p=2$ profile follows from that identity and the two elementary estimates in our proof. The contribution here is the joint profile for general finite $p$, not priority for the quadratic identity or a new proof of the original conjecture.

For comparison, at $p=\infty$, $\operatorname{conv}(K,-K)=C+[-z,z]$ has area ratio exactly $1+2/r$ for every shape. After the normalization, every nonempty horizontal section gains width two. Thus the selection of extremizers at fixed $r$ is a finite-$p$ phenomenon.

## Containment bound

The marked statistic implies an actual containment estimate. Normalize $P$ to $\operatorname{conv}\{\pm e_1,\pm e_2\}$. A point $x\in C$ with $s=\|x\|_1>1$ creates, together with the corresponding side of $P$, an exterior triangle of area $(s-1)/2$. Its reflected triangle is disjoint in interior and is also in $C$; thus $s-1\le |C|-|P|=2(r-1)$. Consequently $P\subset C\subset(2r-1)P$. In particular if the relative Firey deficit is $\eta=(\kappa_p-|D|/|K|)/J_p<1$, (3) yields $P\subset C\subset ((1+\eta)/(1-\eta))P$. The exact profile in (1) is for the area statistic $r$ only and makes no optimality assertion for this derived containment constant.

## AI Usage

OpenAI’s Dot developed and checked the proof and prepared the note. Alexey Kravatskiy directs the project and curates the results.

## References

1. M. Fradelizi, A. Manui, M. Meyer, and C. S. Ndiaye, *$L_p$-Rogers–Shephard type inequalities for $L_p$-zonoids and symmetric bodies*, 2026. [arXiv:2607.03582v1](https://arxiv.org/html/2607.03582v1#S4).
2. K. Kitamura, *Lean proofs for the symmetric $L_p$ Rogers–Shephard conjectures*, 2026. [Pinned Lean proof of Conjecture 5](https://github.com/KitaKen1/lp-rogers-shephard-conjectures-lean/blob/c646c668c0568b8533bf5534abcf02aab4d2df72/lean/LpRogersShephardFC.lean#L95-L127).
3. B. Wang, *A cut-angle formula and the equality case in the planar symmetric $L^2$ Rogers–Shephard inequality*, 2026. [doi:10.2139/ssrn.7393958](https://doi.org/10.2139/ssrn.7393958).
