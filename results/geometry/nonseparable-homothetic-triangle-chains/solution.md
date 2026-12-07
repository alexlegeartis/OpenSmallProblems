# Exact finite approximations for non-separable homothetic triangles

Alexey Kravatskiy · 7 December 2026

## Abstract

For a finite non-separable family of positive homothetic triangles, the covering factor is the scale of its smallest containing homothet divided by the sum of the individual scales. Lian, Xue and Yuan exhibited a family with factor approximately $1.06318835$ and proposed a continuum model, leaving its approximation by exact finite families open. We give an explicit $9003$-triangle family with covering factor above $1.06330361$. An endpoint continuation argument constructs exact finite approximations to strict continuum solutions, and a second continuation reaches a certified boundary solution. Its limiting covering factor is greater than $1.06330832$, so sufficiently fine finite families already exceed this threshold.

A family is **non-separable** if no line disjoint from its union puts members into both open half-planes. Let $\Lambda$ be the supremum of covering factors over all finite non-separable families of positive homothets of a triangle. Bezdek and Lángi reduced the planar extremum to triangles [1], and Akopyan, Balitskiy and Grigorev proved $\Lambda\le 3/2$ [2]. The strongest exact comparator in [3, Theorem 1.1] is $250000000/235141779$.

**Theorem.** The planar supremum satisfies $\Lambda>106330832/10^8=1.06330832$. More explicitly, a family of exactly $9003$ distinct triangles has covering factor greater than $106330361/10^8$. The stronger lower bound follows by approaching an exact point of the continuum model in [3, §7] with finite positive families. It does not identify the optimizer of that model or the global optimum.

## 1. A finite family with 9,003 triangles

Work in $\Sigma=\{z_i\ge0,\sum z_i=1\}$. For $P=(x,y,z)\ge0$ with $|P|_1<1$, put $T(P)=P+(1-|P|_1)\Sigma=\{w\in\Sigma:w\ge P\}$. Write $V_j(P)=P+(1-|P|_1)e_j$, and $\rho(x,y,z)=(z,x,y)$. The reader may equivalently use the two-dimensional triangle with vertices $(0,0),(1,0),(0,1)$.

Fix

$$
\begin{gathered}
m=3000,\quad d=415868/10^6,\quad \tau=673753/10^6, \\
v=\frac{1-d+d\tau}{1+\tau+\tau^2},\quad u=\tau v, \\
\kappa=1-u-v,\quad D=v-d,\quad E_f=\kappa(v-u)+D(v-\kappa).
\end{gathered}
$$

For real $s$ in the exact rational bracket $[1.11356316356,1.11356316358]$, put

$$
\begin{gathered}
h=s/m,\quad a=1+Dh,\quad b=1-\kappa h,\quad E_0(s)=dE_f b^m/v, \\
c(s)=[d(\kappa+D)-E_0(s)]/\kappa, \\
G(s)=(v-c(s))a^m-d(1-\tau)b^m.
\end{gathered}
$$

The finite checker gives $G(\mathrm{left})>2.60\cdot10^{-18}>0$, $G(\mathrm{right})<-3.93\cdot 10^{-17}<0$. Thus choose any zero of this polynomial in the bracket. The certificate is uniform on the bracket; uniqueness is immaterial. At the chosen zero define for $j=0,\ldots,m$

$$
\begin{gathered}
R_j=\frac{v-c}{E_0}a^j,\qquad Y_j=\frac{d}{E_0}b^j,\qquad \\
E_j=\frac{D\kappa}{\kappa R_j+D Y_j-1},\qquad \\
x_j=v-E_jR_j,\quad y_j=E_jY_j .
\end{gathered}
$$

Set $P_0=(c,d,0)$. For $j\ge1$, let $P_j=(x_j,y_j,1-x_j-y_j-hE_j)$. The desired family is the $3(m+1)=9003$ triangles $T(\rho^iP_j)$, $i=0,1,2,\ j=0,\ldots,m$.

The exact replay checks over the whole bracket

$$
\begin{gathered}
0<u<v<d<1-u,\quad u+v>d,\quad 0<c<v, \\
c+d<1-u,\quad d(\kappa+D)>\kappa c, \\
0<h<1/\kappa,\quad \kappa<v .
\end{gathered}
$$

These are exactly the strict hypotheses (5.15) and the distinctness condition in the source's Theorem 5.3. The displayed formula for $v$ enforces the terminal conic (5.17) identically. Specifically, $Y_m=v/E_f$ by choice of $E_0$, and $G(s)=0$ implies $R_m/Y_m=(v-u)/v$, so $R_m=(v-u)/E_f$, the other exact terminal constraint. The inverse formula returns $E_m=E_f,\ x_m=u,\ y_m=v$ because $\kappa(v-u)+Dv-E_f=D\kappa$. No unproved proximity to a floating root is used.

Theorem 5.3 of [3] gives positivity, non-separability, and distinctness. The three supports make the coordinate minima zero. Thus the minimal containing translate of a positive homothet of $\Sigma$ has scale $1$: any such container has inequalities $z_i\ge b_i$, and containment forces $b_i\le0$, hence scale $1-\sum_i b_i\ge1$. Its covering factor is $1/S$ for total scale $S=3(1-c-d+\sum_{j=1}^m hE_j)$. The replay gives $0.94046515814114164935<S<0.94046515816452930003$ and compares $S$ with the exact rational $100000000/106330361$.

## 2. Approximating a strict continuum solution

Use the notation of [3], (5.15)–(5.19) and §7 at any strictly feasible continuum solution. Fix its $d,\tau$; these fix $u,v,\kappa,D,E_f,R_f,Y_f$. Suppose $c,s>0$ satisfy both continuous endpoint equations $R_0e^{Ds}=R_f,\ Y_0e^{-\kappa s}=Y_f$, strict initial and terminal data (5.15), and finite positive recovery $E(t)$ along $0\le t\le s$. Set

$$
\begin{gathered}
F_R(c,s,w)=\log(R_f/R_0(c))-\frac{\log(1+wDs)}{w}, \\
F_Y(c,s,w)=\log(Y_f/Y_0(c))-\frac{\log(1-w\kappa s)}{w}.
\end{gathered}
$$

They are real-analytic through $w=0$ by Taylor series. At $w=0$ the Jacobian of $(F_R,F_Y)$ in $(c,s)$ is

$$
\begin{pmatrix}1/(v-c)-\kappa/E_0 & -D\\-\kappa/E_0&\kappa\end{pmatrix},
\quad
\det=-\frac{\kappa D(1-u-c-d)}{(v-c)E_0}>0.
$$

The implicit function theorem therefore yields $c(w),s(w)$ through the continuous solution; at $w=1/m$, both products hold exactly for the $m$ equal steps $h=s(1/m)/m$. All strict inequalities persist, and Theorem 5.3 yields actual finite positive families. We use $\kappa<v$, so all members are distinct.

The geometric progression at mesh $j/m$, for both $R_j,Y_j$, converges uniformly to the exponential trajectory at $t=sj/m$. The recovery denominator has positive distance from zero on the compact continuous trajectory, so the $E_j$ converge uniformly to $E(sj/m)$. Then the sums of bridge scales converge to $\int_0^s E(t)\,dt$ by Riemann sums, and total scales converge to the continuous objective. This proves realizability by exact finite families of every such strict feasible continuum parameter; it does not assume endpoint equality persists with fixed support, does not cover the degenerate boundary $1-u-c-d=0$ by this Jacobian, and does not establish cyclic or global optimality.

## 3. Approaching the boundary

The singular initial boundary $A_0=1-u-c-d=0$ is suggested by the near-optimal numerical parameters in Lian–Xue–Yuan [3, §7]. The fixed-$(d,\tau)$ Jacobian in the preceding section vanishes exactly there. We use a different continuation through a boundary solution at rational $d=415868/10^6$, and a certified lower bound **strictly larger than $106330832/10^8=1.06330832$**, realized by sufficiently large *finite* families. No claim is made that the boundary point equals the optimizer of the paper's continuum objective, or that the global supremum is attained.

Write $a_0=1-u-c-d$, keep $d$ fixed and let $\tau$ vary. Set $c=\kappa+D-a_0$, and use the same endpoint definitions as above. At $a_0=0$,

$$
 E_0=(d-\kappa)c,\qquad R_0=1/c.
$$

For $a_0$ near zero use the unrestricted formulas $E_0=d(\kappa+D)-\kappa c$ and $R_0=(v-c)/E_0$. Define

$$
\begin{gathered}
s(a_0,\tau)=\frac{\log(Y_0/Y_f)}{\kappa}, \\
G_{\mathrm{b}}(a_0,\tau)=\log(R_f/R_0)-D\,s(a_0,\tau).
\end{gathered}
$$

Thus $G_{\mathrm{b}}=0$ enforces both continuous terminal constraints. On the exact rational boundary interval

$$
 \tau\in[0.6737624841402,\ 0.6737624841405]
$$

the replay proves the left residual in $(8.4646,8.4647)10^{-15}$, the right residual in $(-13.9559,-13.9558)10^{-15}$. It also gives $-0.074734838220<\partial_\tau G_{\mathrm{b}}<-0.074734838130$ throughout. Therefore there is a unique simple boundary root, and by the implicit function theorem there is an exact continuous branch $\tau(a_0)$ for small $a_0>0$. The logarithmic derivative sign in the replay follows from differentiating the explicit rational quantities $v,u,\kappa,D,c,E_0,E_f$ at $a_0=0$; the formula then differentiates each $\log X$ as $X'/X$.

The interval check proves the strict hypotheses in (5.15) other than $A_0>0$, plus $\kappa<v$, throughout the boundary interval. Its continuous trajectory denominator $Q(t)=\kappa R_0e^{Dt}+DY_0e^{-\kappa t}-1$ is bounded above by $-0.0631413<0$ for the entire time interval, not just at the quadrature nodes: both $R(t)$ and $Y(t)$ decrease, so their separate endpoint ranges bound $Q$. Hence $E(t)=D\kappa/Q(t)>0$. This condition and all strict endpoint signs persist to small $a_0>0$ by uniform continuity on the normalized compact time interval. To explicitly see the remaining continuous geometric conditions of §7, write $r=v-x=ER,\ y=EY,\ L=r-y$. Differentiation gives

$$
\begin{gathered}
E'=-LE,\quad r'=Br,\quad y'=-Ay, \\
A'=-LA+(\kappa+D)r,\quad B'=-LB-(\kappa+D)y .
\end{gathered}
$$

Here $r,y>0$; the formula for $A$ implies $A(t)>0$ for $t>0$ if $A(0)=0$, and also at $0$ if $a_0>0$. The formula for $B$ integrated backward from $B(s)=u+v-d>0$ gives $B>0$ throughout. Thus $x$ decreases and remains at least $u>0$, while $y>0$ and $1-x-y=u+A>0$. The limits and continuation are in the actual feasible model. For small positive $a_0$, apply the preceding continuation argument; a diagonal sequence of the resulting finite equal-step chains converges in covering factor to the exact boundary objective at $a_0=0$. Each approximating chain is strictly positive, not a continuum or zero-scale family.

The rigorous quadrature enclosures use only outward-rounded rational arithmetic. For logarithms write $w=(x-1)/(x+1)$, use terms through degree 55 in $2\sum_{i\ge0} w^{2i+1}/(2i+1)$, and check $|w|<1/4$; the omitted geometric tail is less than $10^{-34}$. At the small time step use the exponential Taylor polynomial through degree 12 and $|x|<10^{-3}$, with remainder less than $10^{-34}$. Powers propagate the resulting intervals for the entire mesh. The integral uses composite trapezoid with $n=4096$ and the bound $s^3 \sup|E''|/(12n^2)$. Indeed $Q'=\kappa D(R-Y)$, $Q''=\kappa D(DR+\kappa Y)$, so

$$
 |E''|\le |D\kappa|\left(2|Q'|^2/|Q|^3+|Q''|/|Q|^2\right)<0.037885468
$$

over the full continuous trajectory. The quadrature error is $<2.654\times10^{-10}$. The exact enclosing interval for the objective and its reciprocal gives

$$
\begin{gathered}
0.94046099032507489008<S_{\mathrm{cont}}<0.94046099193866457242,\qquad \\
1.06330832280305 <1/S_{\mathrm{cont}}< 1.06330832462743.
\end{gathered}
$$

Its lower factor endpoint is bigger than $106330832/10^8$. Since this inequality is strict at the limiting value, finite positive families from the continuation also obey it for sufficiently large indices. The separately certified 9,003-member family remains a concrete explicit record witness (with the slightly weaker numerical factor) requiring no asymptotic existence step.


The finite root bracket and the boundary enclosure can be reproduced with [the finite checker](verify-finite.cjs) and [the boundary checker](verify-boundary.cjs). Both use outward-rounded integer interval arithmetic, not a numerical tolerance on the endpoint equations.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. K. Bezdek and Z. Lángi. [On non-separable families of positive homothetic convex bodies](https://arxiv.org/abs/1602.01020v3). *Discrete & Computational Geometry* 56 (2016), 802–813, §2.
2. A. Akopyan, A. Balitskiy, and M. Grigorev. [On the Circle Covering Theorem by A. W. Goodman and R. E. Goodman](https://doi.org/10.1007/s00454-017-9883-x). *Discrete & Computational Geometry* 59 (2018), 1001–1009, Corollary 2.3.
3. Y. Lian, F. Xue, and Q. Yuan. [Non-Separable Homothetic Triangles, Part I: Constructions and Lower Bounds](https://arxiv.org/abs/2609.06558v1). arXiv:2609.06558v1 (2026), Theorems 1.1 and 5.3, §7.
