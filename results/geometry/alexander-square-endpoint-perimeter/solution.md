# Alexander's endpoint perimeter inequality for square source configurations

Alexey Kravatskiy · 6 December 2026

## Abstract

We prove a restricted case of Alexander's disk-intersection perimeter conjecture. The source consists of the four vertices of a square of circumradius $0<R\le1$ and finitely many additional centres near the square's centre. Any number of additional centres are allowed within $.29R$ for every $R$, within $.40R$ for $R\ge .90$, and within $.45R$ for $R\ge .99$. A single additional centre is allowed within $.40R$ for every $R$. These are arbitrary labelled endpoint contractions in the plane; no continuous contracting motion is assumed. The proof compares the unit ball hull of the target with that of a circular cap.

## Statement and inputs

All disks have radius one. Let $X$ and $Y$ be finite labelled configurations in $\mathbb R^2$ with $|y_i-y_j|\le |x_i-x_j|$. Let $I(X)=\bigcap_{x\in X}B(x,1)$ and $C_1(X)=I(I(X))$. Alexander's conjecture [1] asserts that $\operatorname{per}I(Y)\ge \operatorname{per}I(X)$ for arbitrary endpoint contractions. For nonempty intersections, the dual perimeter identity of [2, Cor. 1] says that $\operatorname{per}I(X)+\operatorname{per}C_1(X)=2\pi$. Thus we aim to show that $\Phi(X)=\operatorname{per}C_1(X)$ cannot increase.

**Theorem.** Suppose $X$ consists of the four vertices of a square of circumradius $R\in(0,1]$ and additional points at distance at most $kR$ from the square's centre. For every endpoint contraction, $\operatorname{per}I(Y)\ge \operatorname{per}I(X)$ in the following cases:

| Additional centres | Radius $R$ | Admissible $k$ |
|---|---:|---:|
| Any finite number | $0<R\le1$ | $.29$ |
| Any finite number | $.90\le R\le1$ | $.40$ |
| Any finite number | $.99\le R\le1$ | $.45$ |
| At most one | $0<R\le1$ | $.40$ |

The general conjecture is not asserted. The related primary results [2,3] distinguish the continuous case, arbitrary contractions of four disks, and configurations whose source labels lie on the source ball-hull boundary. The last of these is used here as an input, not reproved or extended without further conditions. The source class here can have strictly interior labels that become actual target ball-hull generators (§5).

We use elementary one-point Lipschitz extension [4]. For completeness, with new source location $o$, minimize over $z$ the function $\max_i(\|z-y_i\|^2-\|o-x_i\|^2)$. At a minimizer $q$, there are convex weights $\lambda_i$ on active terms with $\sum_i\lambda_i y_i=q$ (otherwise a small move toward the convex hull of active centres reduces the maximum). The minimum equals
$$
 \tfrac12\sum_{i,j}\lambda_i\lambda_j\|y_i-y_j\|^2-\sum_i\lambda_i\|o-x_i\|^2
 \le -\left\|\sum_i\lambda_i(x_i-o)\right\|^2\le0.
$$
Thus the extension sends $o$ to $q$ and satisfies the required distances. In particular all targets are in $B(q,R)$ and any inner label's image is in $B(q,kR)$.

## Circular cap lemma

Let $H=B(0,R)\cap\{y\ge-h\}$ where $h=kR$, $0\le k<1$. Then
$$
 \operatorname{per}C_1(H)= (\pi+2\arcsin k)R+2\arcsin(R\sqrt{1-k^2})=:F_R(k).
$$

**Proof.** Write $d=\sqrt{R^2-h^2}$. The unit disk centred at $(0,-h+\sqrt{1-d^2})$ contains $H$: its centre has nonnegative height and the two chord endpoints $(-d,-h),(d,-h)$ are at distance one, giving the maximum over $H$. This disk imposes the lower minor unit-circle arc. In the region $y\ge-h$, all unit disks with centre $-(1-R)u$, where $u$ is a unit vector with $Ru\in H$, also contain $H$. If $w_y\ge-h$ and $\|w\|>R$, then $u=w/\|w\|$ is allowed and its disk excludes $w$. Hence there is no added region above the chord. Below the chord the first disk bounds the possible addition by its lower cap; this cap is contained in the unit spindle of the two chord endpoints, so it is entirely present. Thus the two boundary arcs have the claimed lengths. $\square$

Let $P$ denote the four outer labels. If every ordinary convex hull vertex of the target is an image of an outer label, the target unit hull is the unit hull of their four images. The all-boundary theorem [2, Prop. 3] applied to $P$ gives the result. Its hypothesis holds because each vertex $Ru$ admits the containing unit disk centred at $(R-1)u$, tangent there. Otherwise some ordinary extreme position is an image of an inner label. A supporting line through that position puts all targets on one side at signed distance at most $kR$ from $q$. After rotation and enlargement they lie in $H$. Therefore it suffices to show
$$
 D_k(R):=8\arcsin(R/\sqrt2)-F_R(k)\ge0. \tag{1}
$$
The first term is the square's unit hull perimeter, four minor unit arcs of chord $\sqrt2 R$. It is a lower bound for $\Phi(X)$, regardless of the added source points. For $R=1$ the opposite corners force any covering unit disk to have the square centre, so $\Phi(X)=2\pi$ and the comparison is automatic.

## Evaluation for arbitrary cardinality

Let $p=1/\sqrt2$, $c=\sqrt{1-k^2}$. For the stated $k<1/\sqrt2$ we have $c>p$. Then $D_k(0)=D_k(1)=0$, and on $(0,1)$ the sign of $D_k''$ is the sign of
$$
 4p^3\left(\frac{1-c^2R^2}{1-p^2R^2}\right)^{3/2}-c^3,
$$
which is decreasing. Thus $D_k$ is convex and then concave, allowing an empty phase. If $D_k'(0)\ge0$, it is nonnegative throughout $[0,1]$. More generally a strictly positive value at $R_0$ guarantees nonnegativity on $[R_0,1]$: if $R_0$ lies in the convex phase, its derivative is at least $D_k(R_0)/R_0>0$ up to the inflection; in the subsequent concave phase use the chord to $D_k(1)=0$.

For $k=.29$, the slope $4\sqrt2-\pi-2\arcsin k-2c$ is positive, as follows from $\sqrt2>1.414$, $\pi<22/7$, $\arcsin(.29)<.295$, and $c<.9571$. The last two bounds follow from the three-term rational sine lower bound and squaring. For the other rows, the enclosed lower values in the companion verifier are
$$
 D_{.40}(.90)>0.010451154729044956850716,\qquad
 D_{.45}(.99)>0.000086318492918487971297.
$$
The verifier truncates the positive Taylor series of $\arcsin$ at 300 terms, rounds terms outward, and bounds the tail geometrically because its coefficients are at most one. All argument square roots are enclosed by integer square roots. The upper bound for $\pi$ is $6\arcsin(1/2)$ evaluated the same way. 

**Limitation of this envelope, not of the conjecture.** For the square, $D_k'(1)=8-\pi-2\arcsin k-2c/k$ for $k>0$. The cap comparison works in a left neighbourhood of $R=1$ exactly when this derivative is negative (the derivative of $D_k$ is unimodal and strictly decreases near $1$). The limiting $k$ is between $.4550$ and $.4551$, the unique root of $\pi+2\arcsin k+2c/k=8$, since the left side has derivative $-2c/k^2$. Larger $k$ only enlarges the cap. This limit does not give a negative example to the perimeter conjecture.

## Finite cap for one extra site

Only the case in which the image $e'$ of the extra site is ordinary extreme remains. Let its supporting line cut $B(q,R)$ along a chord, so the permitted circular arc has span at most $L=\pi+2\arcsin k$. Along the ray from $e'$ through each of the four outer target positions, extend that position to the circle. The old target is contained in the ordinary convex hull of the four extensions and $e'$, so its unit hull perimeter cannot increase relative to this containing configuration.

For any two labelled configurations with nonempty unit intersections, the Minkowski interpolation of their intersections is contained in the intersection for the interpolated centres. Planar perimeter is monotone and Minkowski-linear; the dual perimeter identity therefore makes $\Phi$ jointly convex in the label positions. Holding the four radial extensions fixed, replace $e'$ by one of the chord endpoints so as not to decrease this upper bound. There are now at most five points on the permitted arc.

For $g_R(v)=2\arcsin(R\sin(v/2))$, concave on $[0,2\pi]$, a set of at most five points spanning a circular arc of angle $s$ has perimeter at most $g_R(s)+4g_R(s/4)$. This is Jensen's inequality for the four intervening gaps, after padding with repetitions if needed; the closing gap has identical arc cost $g_R(2\pi-s)=g_R(s)$. Every circle point is boundary-active for $R<1$ by the radial disk argument above. By concavity and $g_R'(2\pi-s)=-g_R'(s)$, the bound is increasing up to $s=8\pi/5$. Hence at $k=.4$ the bound becomes
$$
 2\arcsin(Rc)+8\arcsin(Rd),\qquad d=\sin((\pi+2\arcsin(.4))/8).
$$
Subtract this from $8\arcsin(pR)$. The difference is zero at 0 and 1, has positive slope at 0, and the sign of its second derivative is the sign of $4-H(R^2)$, where
$$
 H(u)= (c/p)^3\!\left(\frac{1-p^2u}{1-c^2u}\right)^{3/2}
      +4(d/p)^3\!\left(\frac{1-p^2u}{1-d^2u}\right)^{3/2}.
$$
Here $d<p<c$ and $c^3(c^2-p^2)>4d^3(p^2-d^2)$; after removing a common positive factor from $H'(u)$, the positive term has the smaller denominator and already dominates at $0$. Thus $H$ is increasing, and the same convex-then-concave argument applies. The checker verifies the needed slope and coefficient inequality using $.916<c<.917$ and $d<.476$.

## A genuinely discontinuous five-generator endpoint example

Take $R=1/2$. Let the four source square vertices have directions east, north, west, south with labels $A,B,C,D$, and let $E$ be at their centre. Keep $E'=0$ and set the target outer directions, in increasing angle order, to
$$
 A':(1,0),\quad C':(24/25,7/25),\quad B':(4/5,3/5),\quad D':(3/5,4/5),
$$
scaled by $R$. Every spoke to $E$ is preserved and all outer pair distances strictly decrease. All five target labels generate the unit hull: for each outer position, translating its radially tangent unit disk a sufficiently small distance away excludes that point while retaining the other four, while $B((11/10,0),1)$ contains all four but excludes $E'$. The cyclic order of the four outer labels changes from $A,B,C,D$ to $A,C,B,D$ (not just reversal). A planar contracting motion preserving the initial and final exact spokes has all four labels on the same circle throughout. A collision of any two would force them to remain coincident, contrary to the distinct target labels. The cyclic order therefore cannot change in such a motion. This is a true arbitrary endpoint test, not an instance settled by counting at most four target generators or by assuming continuous motion.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. R. Alexander, *Lipschitzian mappings and total mean curvature of polyhedral surfaces I*, Trans. Amer. Math. Soc. **288** (1985), 661–678. [DOI](https://doi.org/10.1090/S0002-9947-1985-0776397-6).
2. K. Bezdek, R. Connelly and B. Csikós, *On the perimeter of the intersection of congruent disks*, Beiträge Algebra Geom. **47** (2006), 53–62. [Primary PDF](https://pi.math.cornell.edu/~connelly/Bezdek-Connelly-Csikos.pdf).
3. K. Bezdek, Z. Lángi and M. Naszódi, *Selected topics from the theory of intersections of balls*, Discrete Appl. Math. **382**, 60–82, Problem 2.22. [Journal DOI](https://doi.org/10.1016/j.dam.2025.11.040) · [arXiv v2 (June 2025)](https://arxiv.org/html/2411.10302v2#S2).
4. M. D. Kirszbraun, *Über die zusammenziehenden und Lipschitzschen Transformationen*, Fund. Math. **22** (1934), 77–108. [DOI](https://doi.org/10.4064/fm-22-1-77-108).
