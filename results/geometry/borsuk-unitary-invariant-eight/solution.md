---
title: "Borsuk Covers for Unitary-Invariant Sets in Eight Dimensions"
author: Alexey Kravatskiy
date: 6 December 2026
abstract: |-
  Every bounded unitary-conjugation-invariant subset of traceless Hermitian three-by-three matrices admits a Borsuk partition into at most nine pieces. The cover is obtained by lifting an analytic nine-cap cover of the complex projective plane along either the top or the bottom eigenlines. We also identify the unique diametrical completion of the embedded projector plane, find its exact Borsuk number, and give an explicit diameter gap that applies to some non-invariant supersets.
documentclass: article
fontsize: 11pt
geometry: margin=0.85in
hyperrefoptions: hidelinks
---

# Setting and prior work

Let $V$ be the real Euclidean space of traceless Hermitian $3\times3$ matrices with Frobenius norm. Set
$$
 X=\{uu^*-I/3:\|u\|=1\},\qquad
 K=\bigcap_{x\in X}\overline B(x,\sqrt 2).
$$
The diameter of $X$ is $\sqrt 2$: the squared distance between the projectors onto $u$ and $v$ is $2-2|u^*v|^2$. The real-projector counterexample to Borsuk's assertion in dimension nine [1] motivates testing related sets in dimension eight. The complex projector set $X$ itself has Borsuk number nine, as shown in [2, Propositions 2–3].

# Unitary-invariant sets

**Theorem 1.** Every bounded set of positive diameter in $V$ that is invariant under unitary conjugation can be partitioned into at most nine pieces of strictly smaller diameter.

We can work with the compact closure $S$, which has the same diameter $D$. Suppose $A,B\in S$ are a diameter pair. Then $B$ minimizes $\operatorname{tr}(AUBU^*)$ over unitary $U$. Differentiation at the identity shows $[A,B]=0$ (pair the commutator with all skew-Hermitian matrices). Hence we can use a common orthonormal eigenbasis. Writing $a_i,b_i$ for the paired eigenvalues, no two positions have $a_i>a_j$ and $b_i>b_j$, because transposing the two eigenvectors of $B$ would lower the trace. In particular, if the top line of $A$ is simple, it lies in the bottom eigenspace of $B$. It is therefore orthogonal to every top line of $B$ unless $B=0$. Reversing top and bottom gives the analogous implication for a simple bottom line.

Write the ordered eigenvalues of each orbit as $(z+y,-2y,-z+y)$, where $z\ge0$ and $3|y|\le z$. The preceding trace minimization, or the rearrangement inequality, gives squared diameter $8z^2$ within that orbit. No diameter pair involves $0$: for a nonzero $A$, $\|A\|^2=2z^2+6y^2<8z^2$, and the whole orbit is present. Moreover, at most one orbit in $S$ can have internal diameter $D$. Indeed two such orbits have equal $z$, and if their parameters are $y\ne y'$ then pairing their ordered spectra in reverse gives squared distance $8z^2+6(y-y')^2>D^2$.

The orbits with a repeated top eigenvalue are $-tX$, and those with a repeated bottom eigenvalue are $tX$, for $t>0$. Two points in distinct orbits of the same sign, with scales $0<s<t$, have squared distance at most
$$
 \frac23(t^2+ts+s^2)<2t^2,
$$
where $2t^2$ is the squared diameter of the larger orbit. Thus a diameter pair with both top eigenvalues repeated must lie in an orbit of internal diameter $D$, and likewise for both bottom eigenvalues repeated. Since only one orbit can have internal diameter $D$, and a nonzero traceless matrix cannot have both ends repeated, these two kinds of pairs cannot coexist.

If there is no diameter pair with both tops repeated, use top eigenlines; otherwise use bottom eigenlines. In either case, for every diameter pair at least one endpoint has a simple selected eigenspace, and every selected line at one endpoint is orthogonal to every selected line at the other. The analytic construction in Section 6 gives nine closed caps covering the space of lines with no orthogonal pair within a cap. For each cap take the set of matrices admitting a selected eigenline in that cap. These sets are compact by continuity of the extreme eigenvalues and compactness of the space of lines. They cover $S$ and contain no diameter pair, so each has diameter strictly less than $D$. Restriction to the original set and assignment to the first containing piece conclude the proof.

# Extensions of the projector plane

**Theorem 2.** The set $K$ has diameter $\sqrt 2$ and is the unique diametrically complete set of that diameter containing $X$. It admits a cover by nine compact sets of squared diameter at most $2-1/3200$, so its Borsuk number is exactly nine. More generally, if $X\subseteq S\subseteq V$ and $\operatorname{diam}(S)^2\le 2+1/10000$, then $S$ can be partitioned into nine or fewer pieces of strictly smaller diameter.

# The completion and its diameter pairs

For $Y\in V$, maximizing the squared distance to $X$ gives $\|Y\|^2+2/3-2\lambda_{\min}(Y)$. Thus $K$ is given by $\|Y\|^2-2\lambda_{\min}(Y)\le4/3$. For a traceless Hermitian matrix, $\lambda_{\min}(Y)\le-\|Y\|/\sqrt6$: if all eigenvalues are at least $-a$, their sum is zero and their squared sum is at most that of $(2a,-a,-a)$. The inequality defining $K$ therefore gives $\|Y\|^2\le2/3$.

Write $s=(2/3-\|Y\|^2)/2$, so $0\le s\le1/3$. Then $M=Y+(1/3+s)I$ is positive semidefinite; if $Y\in\partial K$, it has eigenvalues $p\ge q\ge0$ and zero. Taking the trace and the trace of the square yields
$$
 p+q=1+3s,\qquad pq=3s(1+s).
$$
In particular $p\ge1/2$ and $q\ge2s$: the polynomial with roots $p,q$ at $2s$ equals $s+s^2$, and $2s\le(p+q)/2$. At $s=0$ we have $(p,q)=(1,0)$ and $Y\in X$.

For two boundary points with shifts $s,s'$, direct expansion gives
$$
 \|Y-Y'\|^2=2+6ss'-2\operatorname{tr}(MM').
$$
Since $M\ge qQ$ for a rank-two orthogonal projection $Q$, and likewise $M'\ge q'Q'$, we have $\operatorname{tr}(MM')\ge qq'\operatorname{tr}(QQ')\ge qq'\ge4ss'$. The middle inequality follows because the two planes intersect in at least one line. Thus distances are at most $\sqrt2$ and are strictly smaller if both shifts are positive. As $K$ is compact and contains the origin in its interior, any nonzero $Y\in K$ lies between the origin and its radial boundary point. Convexity of squared distance in radial scales, together with $\|Y\|^2\le2/3$, extends the diameter bound to $K$ and shows that a diameter pair lies on its boundary. Every such pair has an endpoint in $X$. For each $Y\in\partial K\setminus X$ there is exactly one diameter partner in $X$: the projector onto the kernel of $M$, translated by $-I/3$. Finally, any diameter-$\sqrt2$ superset of $X$ lies in $K$ by definition; $K$ itself cannot be enlarged without increasing its diameter. This proves uniqueness of the completion.

# Lifting the nine-piece cover

Use the nine compact caps $C_i$ of [2, Proposition 3] on the complex projective plane, with threshold $T=21/40$. Any two lines in the same cap have $|u^*v|\ge\gamma=2T-1=1/20$, by choosing phases relative to the center line and using Cauchy–Schwarz on its perpendicular component.

Let $K_i$ consist of matrices in $K$ having at least one top eigenline in $C_i$. These nine sets are compact by continuity of the largest eigenvalue and compactness of the space of lines, and cover $K$. If $Y,Y'\in K_i\cap\partial K$, we can use unit top eigenvectors $u,v$ in the same cap. The inequalities $M\ge p uu^*$ and $M'\ge p'vv^*$ give $\operatorname{tr}(MM')\ge\gamma^2/4$, in addition to the earlier bound $4ss'$. Therefore
$$
 2-\|Y-Y'\|^2\ge
 \max\{\gamma^2/2-6ss',\,2ss'\}\ge\gamma^2/8=1/3200.
$$
Positive radial scaling preserves top eigenlines. Applying convexity of squared distance as before gives the same bound on all of $K_i$. Thus $b(K)\le9$, and $X\subseteq K$ with the same diameter and $b(X)=9$ gives equality.

For the last assertion of Theorem 2, set $\Delta=\operatorname{diam}(S)^2-2\ge0$. Every $Y\in S$ satisfies $F(Y)\le4/3+\Delta$, where $F(Y)=\|Y\|^2-2\lambda_{\min}(Y)$. For $t\ge1$, $F(tY)\ge tF(Y)$, and hence $S\subseteq (1+3\Delta/4)K$. For $0\le\Delta\le10^{-4}$, the lifted pieces have squared diameter bounded by
$$
 (1+3\Delta/4)^2(2-1/3200)
 \le (1+3/40000)^2(2-1/3200)<2.
$$
Intersecting with $S$ and assigning each point to the first piece containing it yields a partition. This rules out extensions of the *whole* projector plane in the stated diameter range. It gives no bound for an arbitrary subset of $K$ measured against its own possibly smaller diameter.

# An analytic nine-cap cover

This section proves the cap existence used in Theorem 1 without the numerical certificate of [2]. The explicit margin in Theorem 2 still uses its stronger threshold $21/40$.

Let $\omega=e^{2\pi i/3}$ and $\delta=\pi/9$. For $\rho>1$ sufficiently close to one, take the nine centers
$$
 p_{j,k}=\frac{e_j-\rho e^{i\delta}\omega^k e_{j+1}}{\sqrt{1+\rho^2}},
 \qquad j,k\in\{0,1,2\},
$$
where indices are taken modulo three. We show that for every unit vector $u$, at least one squared overlap with these centers is strictly greater than $1/2$. Compactness then supplies a common closed-cap threshold $T>1/2$ and the same Cauchy–Schwarz argument as above precludes orthogonal lines within a cap.

Write $u_j=a_j e^{i\theta_j}$ with $a_j\ge0$, and put $\phi_j=\theta_{j+1}-\theta_j$. Define the $2\pi/3$-periodic function $h(\phi)=\max_k[-\cos(\phi-2\pi k/3)]$. It satisfies $h\ge1/2$, with equality exactly at $\phi\in(2\pi/3)\mathbb Z$. The maximum squared overlap over $k$ at fixed $j$ is
$$
 R_j=\frac{a_j^2+\rho^2 a_{j+1}^2+2\rho a_ja_{j+1}h(\phi_j-\delta)}{1+\rho^2}.
$$
At $\rho=1$, if all $R_j\le1/2$, then $a_ja_{j+1}\le a_{j+2}^2$ for all $j$. When all coordinates are nonzero, multiplying the inequalities forces equality in each; the inequalities for $R_j$ then also force $h(\phi_j-\delta)=1/2$. The phases telescope, so this would imply $3\delta\in(2\pi/3)\mathbb Z$, a contradiction. Exactly one zero coordinate is also impossible by choosing the bank whose two coordinates are nonzero. Thus at $\rho=1$ the only exceptions are the three coordinate axes.

If the claimed strict bound fails for $\rho\downarrow1$, compactness and continuity give a sequence of exceptions converging to a coordinate axis $i$ (after passing to a subsequence). Write $A=a_i$, $x=a_{i-1}$, $y=a_{i+1}$. The bound $h\ge1/2$ gives
$$
 R_{i-1}+R_i\ge 1-x^2-y^2+\frac{\rho A}{1+\rho^2}(x+y).
$$
The last coefficient tends to $1/2$, so the bound is strictly greater than one for sufficiently small nonzero $x+y$. At $x=y=0$ the incoming bank has $R_{i-1}=\rho^2/(1+\rho^2)>1/2$. Both cases contradict the assumed exceptions.

# AI Usage {-}

OpenSmallProblems is a project in automated mathematical research. OpenAI's Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

# References {-}

1. OpenAI. [*A nine-dimensional counterexample to Borsuk's covering assertion*](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-nine-dimensional-counterexample-to-Borsuks-covering-assertion-September-23-2026/paper.pdf). Preprint, September 2026.
2. acprk. [*The complex projector set of CP² has Borsuk number 9*](https://github.com/acprk/openai-math-remarks/blob/5d85bdd9e13f4ba837e72f295f78a9300c9e835b/remarks/R23-cp2-borsuk-nine/README.md#statement-before--after), Remark R23, 2026. Computer-certified nine-cap cover at threshold $21/40$ and the matching lower bound.
