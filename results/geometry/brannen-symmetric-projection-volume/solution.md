# A counterexample to Brannen's symmetric projection-volume conjecture

Alexey Kravatskiy · 8 December 2026

## Question

For an $n$-dimensional convex body $K$, its projection body $\Pi K$ has support function $h_{\Pi K}(u)=\operatorname{vol}_{n-1}(K\mid u^\perp)$ for unit $u$, where the right side denotes the $(n-1)$-dimensional volume of the orthogonal projection. Write $R_n(K)=|\Pi K|/|K|^{n-1}$. Brannen (1996) conjectured that among centrally symmetric bodies this ratio is maximized by a largest-volume centrally symmetric subset of an $n$-simplex.

## Answer

Let
$
 P_n=\bigl\{x\in[-1,1]^n:\bigl|\textstyle\sum_{i=1}^{n}x_i\bigr|\le1\bigr\}.
$
The conjectured extremizer in dimension $n$ is affinely equivalent to $P_n$. The centrally symmetric ten-dimensional polytope $P_5\times P_5$ instead gives
$
 \frac{R_{10}(P_5\times P_5)}{R_{10}(P_{10})}
   =\frac{181561972207}{179919258048}>1.
$
This refutes the centrally symmetric conjecture. It is separate from the 2026 counterexamples to Brannen's unrestricted simplex conjecture.

## 1. The proposed extremizer
Projection volume transforms by $\Pi(TK)=|\det T|T^{-{\mathsf T}}\Pi K$ for invertible $T$, so $R_n$ is invariant under affine changes. Translation invariance is immediate. For polytopes the linear formula follows from Cauchy's projection formula: each outward facet area vector $a$ transforms to $|\det T|T^{-{\mathsf T}}a$. We therefore use the regular simplex
$
 S=\bigl\{y\in H:\ y_i\le1,\ 1\le i\le n+1\bigr\},\qquad
 H=\bigl\{y\in\mathbb R^{n+1}:\textstyle\sum_i y_i=0\bigr\},
$
whose centroid is the origin.

For a putative center $c\in S$, the largest symmetric subset with that center is $c+A_c$, where $A_c=(S-c)\cap(c-S)$. The set-valued map $c\mapsto A_c$ is Minkowski-concave: if $c\pm x$ and $d\pm y$ are in $S$, then $(1-t)c+td\pm[(1-t)x+ty]\in S$. Coordinate permutations $g$ preserve $S$, and their average sends $c$ to $0$. Thus
$
 \frac{1}{(n+1)!}\sum_g g A_c\subseteq A_0.
$
This sum is a Minkowski average. Brunn–Minkowski proves $|A_c|\le |A_0|$. If equality holds, all summands are full-dimensional, their volumes are equal and equality holds in Brunn–Minkowski. The equality condition implies the summands are translates (homotheties with equal volume); they are all centered at the origin, so they coincide. Hence $A_c\subseteq A_0$ has the same volume and is equal to $A_0$. Therefore every maximum-volume centrally symmetric subset of $S$ is a translate of $A_0$. Here $A_0=S\cap(-S)=[-1,1]^{n+1}\cap H$; the coordinate projection dropping the last coordinate sends it bijectively and linearly to $P_n$.

## 2. Exact geometry of $P_n$
Let
$
 F_m(v)=\bigl|\{x\in[-1,1]^m:\textstyle\sum_i x_i\le v\}\bigr|
   =\frac{1}{m!}\sum_{j=0}^{m}(-1)^j\binom mj(m+v-2j)_+^m .
$
The second equality follows by using $x_i+1\in[0,2]$ and inclusion–exclusion of the bounds $x_i+1\le2$ in the nonnegative-coordinate simplex of total coordinate sum at most $m+v$; shifted violating coordinates subtract $2j$ from that sum. Thus for $n\ge2$, writing $V_n=|P_n|$ and $a_n=F_{n-1}(0)-F_{n-1}(-2)$,
$
 V_n=F_n(1)-F_n(-1),\qquad
 \Pi P_n=a_n\left([-1,1]^n+[-\mathbf 1,\mathbf 1]\right).
$
To see the second identity, the facet $x_i=1$ has area $a_n$, since the other coordinates have sum in $[-2,0]$. The opposite facet has the same area, and their area vectors are $\pm a_n e_i$. For the facet $\sum x_i=1$ write $x_n=1-\sum_{i<n}x_i$. The remaining $n-1$ coordinates have sum in $[0,2]$, with coordinate domain of volume $a_n$ by central reflection, and the parametrization has area Jacobian $\sqrt n$. Hence the diagonal pair's area vectors are $\pm a_n\mathbf 1$. Each displayed inequality defines a facet (take points on its equality hyperplane strictly satisfying all other constraints); thus this list is complete. In Cauchy's formula $h_{\Pi K}(u)=\tfrac12\sum_F |u\cdot a_F|$, each opposite pair contributes one centered segment, which gives the identity.

The zonotope $[-1,1]^n+[-\mathbf1,\mathbf1]$ has volume $2^n(n+1)$: the $n+1$ possible $n$-subsets of the generators $e_1,\dots,e_n,\mathbf1$ all have absolute determinant 1. Equivalently, adding the segment $[-\mathbf1,\mathbf1]$ to the cube adds $2\sqrt n$ times its perpendicular shadow of area $n2^{n-1}/\sqrt n$, by Fubini along $\mathbf1$ and Cauchy's formula for the cube. It follows that
$
 R_n(P_n)=\frac{(n+1)(2a_n)^n}{V_n^{\,n-1}}.
$

## 3. Product and the strict comparison
For full-dimensional polytopes $K\subset\mathbb R^a$, $L\subset\mathbb R^b$, every facet of their Cartesian product has one whole factor and a facet of the other factor. Multiplying its area vector by the volume of the whole factor and applying Cauchy's formula gives
$
 \Pi(K\times L)=(|L|\Pi K)\times(|K|\Pi L),\qquad
 R_{a+b}(K\times L)=R_a(K)R_b(L).
$
This product identity is used by OpenAI (2026) for the separate unrestricted conjecture. Here the two factors are both centrally symmetric. The finite calculations give
$
 \begin{array}{c|c|c|c}
 n &V_n&a_n&R_n(P_n)\\ \hline
 5&88/5&22/3&6875/162\\
 10&381773117/907200&34706647/181440&
       216916543750000/121541485527
 \end{array}
$
Combining the last column gives the asserted strict rational comparison. The difference between its numerator and denominator is $1642714159>0$.

## References

1. N. S. Brannen, [Volumes of projection bodies](https://doi.org/10.1112/S002557930001175X), *Mathematika* **43** (1996), 255–264. The abstract explicitly poses the unrestricted and centrally symmetric conjectures separately.
2. M. Henk, [Note on projection bodies of zonotopes with $n+1$ generators](https://link.springer.com/article/10.1007/s10473-025-0107-9), *Acta Mathematica Scientia* **45** (2025), 96–103. A separate lower bound $2^n(9/8)^{\lfloor n/3\rfloor}$ for the symmetric maximum; in $n=10$ it is 1458, below $R_{10}(P_{10})$ and below our example.
3. Y. Feng, S. Hu, W. Liu, and L. Xu, [On the Reverse Projection Inequality](https://arxiv.org/abs/2610.13953), 2026. Counterexamples in $n\ge9$ to the *unrestricted* simplex bound, explicitly their target (1.3).
4. OpenAI, [A product counterexample to the simplex maximum for projection-body volume](https://github.com/openai/math/tree/main/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026), 24 September 2026. Its Cartesian product uses two simplices in dimension 20, not two symmetric simplex cores; credit for the product argument.
5. A.-J. Li and Q. Huang, [A sharp Zhang projection inequality for centrally symmetric convex bodies](https://arxiv.org/abs/2612.00606), 1 December 2026. This concerns the volume of the *polar* projection body, not $R_n$.

## AI Usage

This work is part of OpenSmallProblems. OpenAI's Dot identified the symmetric variant in Brannen's paper, developed the Cartesian-product counterexample, checked its exact ratio, and prepared the draft. Alexey Kravatskiy directed and curated the research.

