# The disjoint-edge threshold for many triangles

## Abstract

Lee and Noel asked whether the number of disjoint edges needed to make a union of $k$ triangles uncommon has a limiting ratio to $k$. We prove that the threshold is $k\rho+O(1)$, characterize $\rho$ by a simultaneous constraint on the two triangle densities of a graphon and certify $1.964<\rho<1.9653$. The key step perturbs a limiting equality in both colors into a strict witness with controlled slack, which also handles the integer grid.

## Question

A graph is *common* if a uniformly random two-edge-coloring asymptotically minimizes the monochromatic copy density. For a graph $H$, let $\mathrm{DE}(H)$ denote the least $\ell\ge0$ for which adjoining $\ell$ vertex-disjoint edges to $H$ makes it uncommon. Here $kK_3$ denotes $k$ vertex-disjoint triangles. [Lee and Noel, Question 47](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p1/pdf/#page=25), asked whether $\mathrm{DE}(kK_3)/k$ converges and what its limit is. The question originally appeared as Question 7.2 in the [March 2023 preprint](https://arxiv.org/pdf/2303.09296v1#page=24). Theorems 3 and 4 of their article give respective asymptotic bounds $5/3$ and $1.9665$.

## Main theorem

The threshold is $\mathrm{DE}(kK_3)=k\rho+O(1)$. The constant $\rho$ has the following attained variational characterization. For a graphon $W$, let $p=t(K_2,W)$, $x=2p-1$, $A=8t(K_3,W)$, $B=8t(K_3,1-W)$, $P=1+x$, and $Q=1-x$. Then
$$
\rho=\min\{r\in[0,197/100]:\ \exists W,\ 1/10\le x\le1/3,\
  AP^r\le1,\ BQ^r\le1\}.
$$
At any minimizing W both inequalities are equalities. In particular $\rho$ is the smallest nondegenerate logarithmic corner of the simultaneous red/blue triangle profile, not an infimum of the original sequence. Exact elementary/triangle-density bounds proved below:
$$
1.964 < \rho < 1.9653 .
$$
The formula also yields a certified procedure to approximate $\rho$ to arbitrary prescribed precision using finite graphs, described below. We do not yet identify a closed form or prove an analytic optimal graphon.

## Normalization and endpoint exclusions

Graphon commonness fails precisely when some graphon W has
$$
(AP^r)^k+(BQ^r)^k<2,\qquad r=\ell/k.
$$
This is multiplicativity over disjoint unions (and the published equivalence of graphon and asymptotic graph commonness). Swap W and its complement so $x\ge 0.$ The graphon identity
$a+b=1-3p+3\int d_W^2$, obtained by expanding all eight red/blue triangle terms, gives by Jensen
$A+B\ge2+6x^2$.
At x=0, convexity then precludes a witness for any k.

For $k\ge 200$ and $0\le r\le R=197/100$, Hölder applied to the candidate strict witness gives
$$
 A+B<2\left[\frac{(1+x)^{-\gamma}+(1-x)^{-\gamma}}2\right]^\tau,\qquad
 \tau=1-1/k,\quad \gamma=r/\tau\le2.
$$
For $0<x\le1/10$, the average in brackets is at most
$1+\gamma(\gamma+1)x^2/2+11x^4/2$.
Indeed the even coefficient of degree $2j$ is $(\gamma)_{2j}/(2j)!\le2j+1$, and $2\sum_{j\ge2}(2j+1)x^{2j}\le11x^4$ for $x\le1/10$ (bound the geometric series; its normalized factor at 1/10 is less than 11). Concavity of $y^\tau$ at 1 consequently bounds the coefficient of $x^2$ in this upper estimate by
$r(r+1)+r^2/(k-1)+11/100<6$, contradicting Goodman. The same computation with $\tau=1,\gamma=r$ rules out any nontrivial simultaneous corner with $x\le1/10$.

At the high end, for $p\ge2/3$ the triangle lower bound
$a\ge2\int d_W^2-p\ge2p^2-p$ follows by integrating $W(x,y)$ times the inequality $W(x,z)W(y,z)\ge W(x,z)+W(y,z)-1$. Thus $A\ge 16/9$, and $AP^r\ge16/9$ excludes both corners and strict witnesses for $k\ge 2.$ Hence both relevant limits and large-k witnesses have $x\in[1/10,1/3]$, with endpoints not themselves giving corners.

## Strictification and integer grid

The set of triples $(p,a,b)$ from graphons is compact by compactness of graphon space in the cut metric and continuity of homomorphism densities; see Lovász–Szegedy, *Limits of dense graph sequences*, JCTB 96 (2006), 933–957, https://arxiv.org/abs/math/0408173. All constraints in the formula are continuous on the indicated fixed ranges. Nonemptiness follows from the explicit strict witness below. Thus the minimum exists and is positive, since at r=0 Goodman rules out both $A,B\le 1$ for x>0.

At a minimizer red-only equality (or both strict) would permit a slight decrease of r since P>1 and Q<1. Blue-only equality is impossible too: increase W toward the constant graphon 1 by a small amount $\epsilon$. The complement scales by $1-\epsilon$, so $BQ^r$ scales by $(1-\epsilon)^{3+r}<1$, while red remains strict by continuity. Then decrease r slightly, contrary to minimality. Hence both are equalities.

Let W be a corner with both equalities, $0<x<1/3$, $r\le R$. Put $s=\log P>0$, $u=-\log Q>s$. Vary $W_\epsilon=(1-\epsilon)W$. At fixed r the red logarithmic derivative is $-(3+r)$. For the blue derivative $D$, differentiate its triangle density to get
$$
D=3(\int d_{1-W}^2/b-1)+r\,p/(1-p),
$$
where $a=t(K_3,W),\,b=t(K_3,1-W)$. Goodman exactly gives $3\int d_{1-W}^2=a+b+2-3p$. Substituting $a=P^{-r}/8,b=Q^{-r}/8$ yields
$$
D-(3+r)=(Q/P)^r+4(1-3x)Q^r-5+2rx/Q<0.
$$
Indeed $(Q/P)^r\le1,\ Q^r\le1,\ 1-3x>0$, and $2r/Q<6$, so the right side is at most $-12x+6x<0$. Now choose $r(\epsilon)=\log B(\epsilon)/[-\log Q(\epsilon)]$ to keep blue at equality. It has derivative $D/u$. The red logarithmic derivative along this curve is $-(3+r)+(s/u)D<0$, since $0<s/u<1$ and $D<3+r$. For small positive $\epsilon$ red is strict; a further tiny increase in r makes blue strict too. There is thus a strict simultaneous witness arbitrarily close to the minimizing r, within the fixed range ($\rho<R$ by the strict explicit witness). By continuity a fixed such witness works on an open interval of r, meeting the grid $\ell/k$ for every sufficiently large k, and it witnesses uncommonness there for every k. This proves the limsup at most $\rho$ and removes both endpoint and arithmetic-alignment concerns.

For the liminf, choose any subsequence tending to the liminf of $\ell_k/k$, with $\ell_k=\mathrm{DE}(kK_3)$, and witnesses on this subsequence. Theorem 4, or the fixed strict witness and adjacent grid ratios, ensures eventually $r\le R$. Orient with $x\ge 0.$ The endpoint argument gives x in the compact density range; pass to a convergent triangle-profile subsequence. Each normalized color factor is less than $2^{1/k}$; in the limit both are at most one. The limiting r is at least $\rho$ by its definition. This proves convergence as claimed.

## Exact numerical bracket

Upper: choose $x=132787/10^6$, $p=(1+x)/2,q=(1-x)/2$. Put no red edges in the part of size q, all red cross-edges between the parts, and within the part of size p split it into equal halves and put red weight $2x/p\le1$ between the halves, zero elsewhere in that part. All degrees equal p, and triangles only use the small part and the two large-part subparts. Thus $A=6x(1-x^2), B=2+6x^2-A$. At the rational rate $19653/10000=1.9653$, both factors are strictly below 1. This is checked just by raising to the 10000th power and comparing the resulting positive rational integers; the exact fractions are recorded by the [exact-integer checker](verify.cjs). Openness yields a strict upper bound on $\rho$.

Lower: Theorem 3 gives $\rho\ge5/3$. At any feasible corner the necessary Goodman constraint is
$P^{-r}+Q^{-r}-2-6x^2\ge0$.
Its left side divided by $x^2$ is increasing in x>0, by the positive even binomial expansion after the constant $r(r+1)-6$, and increasing in $r\ge 0$ since all coefficients are increasing. Razborov's triangle density theorem (2008, *On the minimal density of triangles in graphs*, Combin. Probab. Comput. 17, 603–618) gives $A\ge 48z^2(1-2z)$ on $0<x<1/3$, where $z=(2+\sqrt{1-3x})/6$. This lower bound strictly increases with x (z decreases, while $z^2(1-2z)$ decreases for z>1/3). The red constraint $AP^r\le1$ therefore first forces $x<.14$ by evaluating the lower bound at $(x,r)=(.14,5/3)$. Goodman at $(.14,1.961)$ is strictly negative and forces $r>1.961$. The red bound at $(.135,1.961)$ then forces $x<.135$; Goodman at $(.135,1.964)$ is again strictly negative and forces $r>1.964$. Every comparison is checked by exact integer powers using the same checker. The analytic reduction to the bracket uses the full Razborov theorem only for this lower numerical bound, not for convergence.

## Effective evaluation from the variational characterization

Finite graphs give certified approximations to the triple feasible set: random independent sampling of n graphon vertices and conditional independent edges gives bias $O(1/n)$ and variance $O(1/n)$ for the three proportions $p,a,b$, uniformly in W. For the variance expand pairs of copies; disjoint pairs are independent, while pairs sharing a vertex are $O(1/n)$ of the total. Taking $n\ge C\epsilon^{-2}$ with a fixed explicit C (e.g. use a conservative union bound for at most 6 sampled vertices) guarantees existence of a simple graph approximating the three densities within $\epsilon$. Conversely every finite graph gives a graphon. On the compact range $r\in[0,R], x\in[1/10,1/3]$ the objective $\max(AP^r,BQ^r)$ has a uniform Lipschitz bound, also on a slightly wider range in x, and is uniformly Lipschitz in r. Thus a finite mesh in r and the finite enumeration of all graphs on n vertices certify any closed interval strictly below $\rho$ as infeasible once sufficiently refined, checking graph samples with x within $\epsilon$ of the admissible interval. Positive gap follows from compactness; any extraneous graph samples in the $\epsilon$-collar give no issue as $\epsilon\to0$ by the same compactness. On the other side, strict simultaneous witnesses arbitrarily near $\rho$ exist, and the same finite sampling/cut-density approximation finds rational witnesses at rational rates. Dovetail lower and upper certification to produce brackets of any prescribed width. This is a computable exact constant, but its closed form and extremizing graphon remain unknown in this work.

## Bounded additive error

Retain the notation $x,p,a,b,A,B,P,Q,r$; set $R=1.97$, and define $s(x)=\log(1+x)$ and $u(x)=-\log(1-x)$. On the slightly enlarged range $x\in[1/20,2/5]$ both $s,u$ lie between $m=1/25$ and $M=1$. For the actual large-k minimum rates $1\le r\le R$, every strict witness has $x\in[1/10,1/3]$ by the endpoint proof.

A quantitative form of strictification. At any balanced corner with $1\le r\le R$ and $x\in[1/10,1/3]$, let
$$
D(p,a,b,r)=\frac{a+b+2-3p}{b}-3+\frac{rp}{1-p},
\qquad
E(p,a,b,r)=-(3+r)+\frac{s(x)}{u(x)}D(p,a,b,r).
$$
On the compact algebraic/logarithmic reference set $a=(2p)^{-r}/8,\ b=(2(1-p))^{-r}/8$ in these ranges, the strictification argument above gives
$$
D-(3+r)\le(-12+3R)x\le-0.609.
$$
If $D\ge0$, it follows $E\le-0.609$ since $s/u<1$; if $D<0$, then $E\le-(3+r)\le-4$. Thus $E<-1/2$ on some fixed open neighborhood of the whole reference set, by compactness and continuity (the arguments of the logs and $b$ are uniformly bounded away from zero).

For any nearby initial graphon $W$, use $W_v=(1-v)W$, with red triangle $a_v=(1-v)^3a$, mean $p_v=(1-v)p$, and blue triangle $b_v=t(K_3,1-W_v)$. Telescoping products gives $|b_v-b|\le3v$ uniformly. Set $r_v=\log(8 b_v)/u(x_v)$, where $x_v=2p_v-1$; this keeps the normalized blue factor exactly one. The calculation above, applied at $W_v$, gives
$$
\frac{d}{dv}\log\!\bigl(8a_v(2p_v)^{r_v}\bigr)=(1-v)^{-1}E(p_v,a_v,b_v,r_v).
$$
The factor is from $dW_v/dv=-W_v/(1-v)$. If at the starting $r$ the logs of both color factors are $O(\delta)$, then $a,b$ are within $O(\delta)$ of the reference values at $(p,r)$; the estimates on $p_v,a_v,b_v$ and uniform lower bound on $u(x_v)$ show that $r_v-r=O(\delta+v)$ and all four profile coordinates remain within $O(\delta+v)$ of the reference point. All constants are uniform since $p,r$ are in the fixed compact ranges and $a,b$ stay positive near the reference set. In particular, for every fixed C, along $0\le v\le C\delta$ the log-red derivative is at most $-1/2$ once $\delta$ is sufficiently small. This supplies uniformity without assuming an attained extremum for the perturbed graphons.

Lower bound. Let $r=\mathrm{DE}(kK_3)/k$. If $r\ge\rho$, done. Otherwise $r<\rho<R$; put $\delta=\log2/k$. Both normalized factors are at most $e^\delta$ by the strict witness. Use $T=M/m+2=27$. If the red log is $\le-T\delta$, increase r by $\delta/u(x)$, bringing the blue log down to at most zero and leaving the red log below zero. If the blue log is $\le-T\delta$, decrease r by $\delta/s(x)$, fixing red and not exhausting blue slack. A zero factor is interpreted as having log $-\infty$ and is automatically covered by its slack case; the shift formulas do not divide by or take the log of that factor. Both shifts stay in $[0,R]$ for large k: $r\ge1$, and $r<\rho<R$ leaves fixed upper room. They produce a feasible corner at $r+O(\delta)$.

Otherwise both logs lie in $[-T\delta,\delta]$. First take $r_0=\log B/u(x)$, so blue equals one and $|r_0-r|\le T\delta/m$. Red log is at most $K\delta$, $K=1+MT/m$. Follow the blue-equality scaling path to $v=2(K+1)\delta$. The uniform negative derivative makes red log at most $-\delta$, and $r_v=r+O(\delta)$, still in $[0,R]$. The path keeps $x_v>0$ and $\le1/3$; if its final $x_v$ were $\le1/10$, the previously proved small-x configuration exclusion would contradict simultaneous feasibility. Thus it gives a feasible corner in the defining range for $\rho$. In every case $\rho\le r+O(1/k)$.

Upper bound. Start at any minimizing corner $(W,\rho)$, with $1/10<x<1/3$; its blue-equality scaling path has red log $\le -v/2$ and $r_v=\rho+O(v)$. Increase $r_v$ further by $v/(4M)$; red log remains at most $-v/4$, and blue log at most $-mv/(4M)$. Choose $v=C'/k$ for a fixed $C'>2M^2/m+2M$. Round the resulting rate to the nearest integer multiple of $1/k$. The log change in each color is at most $M/(2k)$, less than both margins. Hence both factors are strictly below one on this grid, witnessing uncommonness with $\ell/k=\rho+O(1/k)$. Fixed room $0<\rho<R$ ensures the construction and rounding stay within the allowed rate interval for all sufficiently large k. Together the bounds give the claimed additive error.

## AI Usage

OpenAI’s Dot found the question in the literature, developed and checked the proof, and prepared the note. Alexey Kravatskiy directs the project and curates the results.

## References

1. Jae-baek Lee and Jonathan A. Noel, *Disconnected common graphs via supersaturation*, Electronic Journal of Combinatorics 33(2) (2026), #P2.1. [doi:10.37236/12664](https://doi.org/10.37236/12664).
2. László Lovász and Balázs Szegedy, *Limits of dense graph sequences*, Journal of Combinatorial Theory, Series B 96 (2006), 933–957. [arXiv:math/0408173](https://arxiv.org/abs/math/0408173).
3. Alexander A. Razborov, *On the minimal density of triangles in graphs*, Combinatorics, Probability and Computing 17 (2008), 603–618. [Author’s copy](https://people.cs.uchicago.edu/~razborov/files/triangles.pdf).
