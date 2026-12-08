# Preserved Spanning Trees and Nonconvex Wall Terms in the Kneser–Poulsen Problem

Alexey Kravatskiy  
8 December 2026

## Abstract

We reduce the intersection inequality in any Euclidean dimension, for arbitrary corresponding radii, to contractions preserving distances along a spanning tree. For nine balls in $\mathbb R^3$, we construct rational centers within that class for which an individual time-integrated wall contribution in the dimension-lift formula is not convex. Separate choices of radii give the same obstruction for the nearest and farthest power diagrams. The volume inequalities for nine balls remain open.

## The spanning-tree reduction

Let $P=(p_0,\ldots,p_{n-1})$ and $Q=(q_0,\ldots,q_{n-1})$ be labeled configurations in $\mathbb R^d$. The map $P\mapsto Q$ is a contraction if $\|q_i-q_j\|\leq \|p_i-p_j\|$ for all $i,j$. For radii $r_i>0$, write $$I(Q)=\operatorname{vol}_d\!\left(\bigcap_{i=0}^{n-1}\operatorname{B}(q_i,r_i)\right).$$ The intersection inequality in the Kneser–Poulsen problem (see References) is $I(Q)\geq I(P)$. Arman, Bondarenko, Prymak, and Radchenko [Arman et al. Theorem 1.1](https://arxiv.org/html/2611.41086v1) proved the intersection and union inequalities for at most $d+5$ balls and ask about nine balls in $\mathbb R^3$ in their Open Problem 7.1.

**Theorem 1**. *Fix $P$ and positive radii in $\mathbb R^d$. For every contraction $Q$ of $P$ there is a contraction $Q_*$ of $P$ with $I(Q_*)\leq I(Q)$, provided $I(P)>0$, such that the graph whose edges are the pairs with unchanged distance is connected in $Q_*$. Thus to establish the intersection inequality it suffices to consider contractions preserving distances along a spanning tree. Moreover, after fixing $q_0=0$, the extreme points of the convex set of all contractions are exactly the targets with a connected unchanged-distance graph.*

*Proof.* Let $\mathcal C$ be the set of all contractions of $P$ with $q_0=0$. It is compact and convex. If $I(P)>0$, choose a point $x$ in the interior of every source ball. The finite contraction extends to $x$ by the Euclidean Kirszbraun theorem, so every $Q\in\mathcal C$ has a point strictly inside all its balls. For $Q,Q'\in\mathcal C$, the Minkowski average of the two intersections lies inside the intersection for the target $(1-t)Q+tQ'$. The Brunn--Minkowski inequality therefore gives $$I((1-t)Q+tQ')^{1/d}\geq (1-t)I(Q)^{1/d}+tI(Q')^{1/d}.$$ A target with disconnected unchanged-distance graph is not extreme: translate one component not containing $0$ by small opposite vectors, leaving all other centers fixed. All cross-component inequalities are strict and therefore remain valid. Conversely, if $Q$ is the midpoint of two feasible targets, the difference vector on each unchanged edge is the midpoint of two vectors of norm at most its own norm. Strict convexity forces the two vectors to coincide. Connectivity, together with the anchor $q_0=0$, forces the two targets to coincide.

For a direct finite reduction, translate a component along a line to either endpoint of the maximal feasible parameter interval. At each endpoint some new cross-component distance becomes tight, and all old tight distances stay tight. Concavity guarantees that at least one endpoint has no larger intersection. At most $n-1$ such steps suffice. When $I(P)=0$, the intersection inequality is automatic. ◻

## An individual wall of negative curvature

In the affine squared-distance motion of [Arman et al. (2.4)--(2.6)](https://arxiv.org/html/2611.41086v1), embed the centers in $\mathbb R^7$ as $$z_\ell(t)=(\sqrt{1-t}\,p_\ell,\sqrt t\,q_\ell,0),\qquad 0\leq t\leq 1.$$ Put $\ell_{ij}(t)=\|z_i(t)-z_j(t)\|$ and $\Delta_{ij}=\|p_i-p_j\|^2-\|q_i-q_j\|^2$. For fixed radii and squared-radius increment $s$, let $W_{ij}(t,s)$ denote the six-dimensional volume of the $ij$ wall of the nearest or farthest power diagram after truncation by the balls. As in [Arman et al. (2.6) and (2.8)](https://arxiv.org/html/2611.41086v1), the gain in dimension seven is the weighted sum of $$J_{ij}(s)=\int_0^1\frac{W_{ij}(t,s)}{\ell_{ij}(t)}\,dt,$$ with positive weights $\Delta_{ij}/2$ on the shortened pairs. The desired signed gain in dimension three is $1/\pi^2$ times its second derivative. Section 7 of [Arman et al.](https://arxiv.org/html/2611.41086v1) identifies convexity of the individual integrated wall terms as a sufficient route, and notes that convexity of the sum alone would suffice.

**Theorem 2**. *There is a contraction of nine rational centers in $\mathbb R^3$ whose unchanged-distance graph is exactly a path on the nine labels, and a shortened pair $ij$, for which $J_{ij}''(s)<0$ for all sufficiently large $s$. This holds for the nearest and farthest power diagrams with separate choices of positive rational squared radii.*

*Proof.* *The centers.* Number the centers $0$ through $8$, with $p_0=q_0=0$, and obtain the remaining centers by taking cumulative sums of the steps in Table [1](#tab:steps). A row $(u,v,\sigma)$ denotes the rational unit vector $$\frac{(\sigma(10000-u^2-v^2),\,200u,\,200v)}{10000+u^2+v^2}.$$ The eight adjacent distances are $1$ at both endpoints. All source steps have first coordinate greater than $4/5$, while each sum of two consecutive target steps has norm less than $6/5$. For $k\geq 2$ consecutive steps, the source distance thus exceeds $4k/5$, whereas the target distance is at most $\frac65\lfloor k/2\rfloor+(k\bmod 2)<4k/5$. The unchanged-distance graph is exactly the path.

<a id="tab:steps"></a>

| Step | Source $(u,v,\sigma)$ | Target $(u,v,\sigma)$ |
| ---: | ---: | ---: |
| 1 | $-4,-30,+$ | $-30,-38,+$ |
| 2 | $-13,8,+$ | $14,-16,-$ |
| 3 | $15,1,+$ | $-6,31,+$ |
| 4 | $15,-24,+$ | $19,25,-$ |
| 5 | $-4,3,+$ | $20,24,+$ |
| 6 | $13,18,+$ | $-10,-12,-$ |
| 7 | $12,7,+$ | $-33,-40,+$ |
| 8 | $29,-16,+$ | $-28,9,-$ |

**Table 1.** Consecutive unit steps for the nine rational centers.

*Affine dependencies and radii.* Let $i=1$, $j=6$, and let $L$ be the set of the other seven labels. Write $E_\ell=(p_\ell,q_\ell)$. Form the $7\times7$ matrix $T$ with rows $(1,E_\ell)$ for $\ell\in L$ in increasing order. Its determinant is nonzero. For $\ell\in L$ let $T_{\ell,i}$ and $T_{\ell,j}$ replace its row $\ell$ by $(1,E_i)$ and $(1,E_j)$, respectively. Put $$g_\ell=(-\det T_{\ell,i},-\det T_{\ell,j})\quad(\ell\in L),\qquad
g_i=(\det T,0),\quad g_j=(0,\det T).$$ By Cramer's rule, these vectors encode two independent affine dependencies: $\sum_\ell g_\ell=0$ and $\sum_\ell g_\ell E_\ell=0$, the latter interpreted coordinatewise. Put $A=g_4$, $B=g_8$, and $V=\sum_\ell g_\ell(\|q_\ell\|^2-\|p_\ell\|^2)$. Table [2](#tab:cone) gives rational enclosures for their coordinates in the basis $(A,B)$. In particular every $g_\ell$ for $\ell\in L$ is a nonzero nonnegative combination of $A,B$, and $V=V_AA+V_BB$ has $V_A>0>V_B$. These signs, the determinant tests, and the distance comparisons can be reproduced from the rational steps by the accompanying exact-arithmetic checker.

<a id="tab:cone"></a>

| Vector | $A$ coordinate $\times 1000$ | $B$ coordinate $\times 1000$ |
|:-------|:----------------------------:|:----------------------------:|
| $g_0$  |         $(409,410)$          |        $(1050,1051)$         |
| $g_2$  |         $(105,106)$          |        $(1276,1277)$         |
| $g_3$  |         $(673,674)$          |         $(145,146)$          |
| $g_4$  |            $1000$            |             $0$              |
| $g_5$  |         $(113,114)$          |        $(1899,1900)$         |
| $g_7$  |         $(493,494)$          |         $(174,175)$          |
| $g_8$  |             $0$              |            $1000$            |
| $V$    |        $(3744,3745)$         |       $(-6140,-6139)$        |

**Table 2.** Exact rational enclosures in the two-dimensional dependency space. The intervals are open.

Write $M=\sum_\ell g_\ell\|p_\ell\|^2=M_AA+M_BB$. Let $\varepsilon=1$ for the nearest diagram and $\varepsilon=-1$ for the farthest diagram. For $K=A,B$, set $t_K=1/4$ if $\varepsilon V_K>0$, and $t_K=3/4$ otherwise. Define $$c_4=M_A+t_AV_A,\qquad c_8=M_B+t_BV_B,\qquad R=1+|c_4|+|c_8|.$$ Use squared radii $r_\ell^2=R$ except at labels $4,8$, where they are $R+c_4$ and $R+c_8$, respectively. All these numbers are positive and rational. An arbitrary common positive increment can also be added to these squared radii.

*The wall.* In the first six coordinates, let $$f_\ell(x,t)=2\langle x,z_\ell(t)-z_i(t)\rangle
             -\|z_\ell(t)\|^2+\|z_i(t)\|^2+r_\ell^2-r_i^2.$$ The bisector is $f_j=0$, and its untruncated wall $F(t)$ is specified by $h_\ell=-\varepsilon f_\ell\geq0$ for $\ell\in L$. Since the map from $x\in\mathbb R^6$ to $(f_j,(f_\ell)_{\ell\in L})$ has rank six, the two affine dependencies give its complete image constraints. On the bisector these are $$\sum_{\ell\in L}g_\ell h_\ell
  =\varepsilon V_A(t-t_A)A+\varepsilon V_B(t-t_B)B.$$ The left-hand side ranges over the nonnegative cone spanned by $A,B$. The right-hand side belongs to that cone precisely for $1/4\leq t\leq3/4$. At interior times, both cone coordinates are positive. The slacks at the other five labels can be chosen small and positive before using the slacks at $4,8$ to fill the remainder. Thus $F(t)$ has positive five-dimensional measure in its bisector at all interior times. Moreover, every slack is bounded by a constant times the sum of the two cone coordinates, and the inverse affine parametrization is uniformly bounded on the compact interval $[1/4,3/4]$. Therefore the sets $F(t)$ are uniformly bounded in $\mathbb R^6$.

Integrating out the free seventh coordinate, as in [Arman et al. (6.6)](https://arxiv.org/html/2611.41086v1), gives $$J_{ij}(s)=
\int_{1/4}^{3/4}\!\frac{2}{\ell_{ij}(t)}
  \int_{F(t)}\bigl(\max\{0,\,r_i^2+s-\|x-z_i(t)\|^2\}\bigr)^{1/2}\,d\mathcal H^5(x)\,dt .$$ For sufficiently large $s$ the expression inside the positive part is bounded below by a positive constant. The wall is uniformly bounded and $\ell_{ij}(t)$ is bounded away from zero on the integration interval, so two differentiations under the integral are justified. They give $$J_{ij}''(s)=
-\frac12\int_{1/4}^{3/4}\!\frac{1}{\ell_{ij}(t)}
  \int_{F(t)}\bigl(r_i^2+s-\|x-z_i(t)\|^2\bigr)^{-3/2}
                 \,d\mathcal H^5(x)\,dt<0.$$ The strict inequality is due to the positive wall measure at every interior time, and $\Delta_{ij}>0$ because $i,j$ are not adjacent on the path. ◻

Thus the spanning-tree reduction does not restore individual-wall convexity. The question of convexity of the full weighted sum, or equivalently the corresponding comparison of endpoint volumes, is not decided here.

## AI Usage

This note is part of OpenSmallProblems. OpenAI's Dot developed the spanning-tree reduction, constructed the nine-center example, and prepared the exact arithmetic checks. Alexey Kravatskiy directed and curated the research.

## References

1. E. T. Poulsen, Problem 10, *Mathematica Scandinavica* **2** (1954), 346.
2. M. Kneser, Einige Bemerkungen über das Minkowskische Flächenmaß, *Archiv der Mathematik* **6** (1955), 382–390. [DOI](https://doi.org/10.1007/BF01900510).
3. A. Arman, A. Bondarenko, A. Prymak and D. Radchenko, *The Kneser–Poulsen conjecture for $d+5$ balls and uniform contractions*, 2026. [arXiv:2611.41086v1](https://arxiv.org/html/2611.41086v1).
