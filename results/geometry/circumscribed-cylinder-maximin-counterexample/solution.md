## Question

Must every origin-symmetric convex body $K\subset\mathbb R^n$ have a direction whose normalized circumscribed-cylinder statistic is at most the ellipsoidal value? Here the statistic is
$
F_K(u)=\frac{2\operatorname{vol}_{n-1}(P_{u^\perp}K)\rho_K(u)}{\operatorname{vol}_n(K)},\qquad \|u\|_2=1.
$
It uses projection and the central chord $2\rho_K(u)$, not central section and width. This is the least normalized volume among possibly oblique containing cylinders with generators parallel to $u$: any such cylinder contains the central chord, and choosing opposite supporting planes at $\pm\rho_K(u)u$ realizes the chord's length.

## Answer

No. In $\mathbb R^3$, take $K=\operatorname{conv}(\{\pm e_i\}_{i=1}^3\cup(4/7)[-1,1]^3)$. Its minimum is $77/50$, above $3/2$ for an ellipsoid. This refutes the proposed universal bound and gives a lower bound for the still-open maximum of the minimum.

## Proof

Write $t=4/7$ and $s=(1-t)/t=3/4$. Let $N=\{\pm e_i\pm s e_j:i\ne j\}$ with independent signs. The halfspaces $v\cdot z\le1$ for $v\in N$ contain every generator of $K$. In the chamber $z_1\ge z_2\ge z_3\ge0$ they reduce to $z_1+sz_2\le1$. That chamber section is the simplex with vertices $0,e_1,t(1,1,0),t(1,1,1)$, all in $K$ (the third is a midpoint of two cube vertices). Signed permutations prove the halfspace description globally.

For $v=(1,s,0)$ the facet consists of the triangle through $e_1,(t,t,t),(t,t,-t)$. Its outward area vector is $t^2v$, by the cross product. The same holds for all 24 facets by symmetry, so the pyramids from the origin give volume $8t^2$. Cauchy's projection formula gives projection area $(t^2/2)\sum_{v\in N}|v\cdot u|$.

By symmetry use $u=x/\|x\|_2$ for $x=(1,b,c)$, $0\le c\le b\le1$. Its radial function is $\|x\|_2/(1+sb)$, and summing the four signs for each ordered coordinate pair gives
$
 \frac{F_K(u)}{2}=\frac{\sum_{i\ne j}\max(x_i,sx_j)}{4(1+sb)}.
$
The numerator is nondecreasing in $c$, so consider $c=0$. Then it is $2+\max(b,s)+b+s+sb$. The quotient is decreasing up to $b=s$ (derivative sign $1-2s$), and increasing after that (sign $1-s$). At $b=s=3/4$, its value is $(2+s)(1+s)/(4(1+s^2))=77/100$.

## References

1. H. Martini and Z. Mustafaev, [On unit balls and isoperimetrices in normed spaces](https://www.impan.pl/shop/en/publication/transaction/download/product/87738?download.pdf=#page=5), Colloq. Math. 127 (2012), 133–142, Problem 2. The printed inequality is strict; this example also refutes its non-strict version.
2. H. Martini, Z. Mustafaev, and S. M. Zarbaliev, [Some new minimax inequalities for centered convex bodies](https://doi.org/10.1007/s00010-024-01109-6), Aequationes Math. 99 (2025), 1143–1152, discussion after (2).

## AI Usage

OpenAI’s Dot found the candidate, developed and independently checked the proof, and drafted this note as part of OpenSmallProblems. Alexey Kravatskiy directs and curates the project.
