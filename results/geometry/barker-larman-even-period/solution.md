# Even-period reduction for the planar Barker–Larman problem

Alexey Kravatskiy  
8 December 2026

## Abstract

Two convex bodies strictly containing a common disk may be compared by the lengths of their chords on every line tangent to the disk. We show that if two distinct planar bodies have identical data, their tangent maps must have a common rational rotation number of even denominator at least four. The intervals where the maps differ cycle with exactly this period. The proof uses a conserved weighted area between the two tangent maps and does not require smoothness.

## Statement and scope

Fix a disk of radius $r>0$ strictly inside two planar convex bodies $K,L$. Assume equal chord lengths on every tangent to the disk. This is the planar circle case of Barker and Larman’s conjecture [1], also stated as Problem 1.1 in [2]. For each body the two tangents through a boundary point define an orientation-preserving tangent map, specified below.

**Theorem.** If $K\ne L$, the coincidence set of the two tangent maps is nonempty and invariant in both directions. Its complementary intervals form cycles of the same even period $q\ge4$, and the two maps have the same reduced rotation number $p/q$. Accordingly the chord lengths determine a body uniquely whenever its tangent map has an irrational rotation number or a reduced rotation number of odd denominator. The even-denominator case of the planar problem remains open.

Earlier positive results include the comparison with a concentric disk, attributed to Santaló in [3], and the case of two polytopes [4]. The theorem here applies to arbitrary planar outer bodies and singles out which tangent-map dynamics can support nonuniqueness.

## Geometry and exact functional equation
Center the inner disk at 0. On the tangent line with outward unit normal $n_x=(\cos x,\sin x)$ and unit tangent $t_x=(-\sin x,\cos x)$, write the positive endpoint $p_K^+(x)=r n_x+a_K(x)t_x$, and the negative endpoint $p_K^-(x)=r n_x-b_K(x)t_x$; the arm lengths $a_K,b_K>0$ are continuous and periodic. To see continuity without smoothness, on a fixed tangent every point strictly between its foot and either endpoint is interior to $K$, by convexity and because the foot is interior. Perturbing the same parameter point to nearby tangent lines thus gives the lower semicontinuity of the extremal arm lengths, while compactness gives upper semicontinuity. Their positive minima and finite maxima follow by compactness.

Each $p\in\partial K$ lies outside the inner disk and has exactly one tangent in the positive-end role and one in the negative-end role. The two endpoint parametrizations are therefore continuous bijections of the circle onto $\partial K$, hence homeomorphisms. In radial angles their lifts are $x+\arctan(a_K(x)/r)$ and $x-\arctan(b_K(x)/r)$, respectively, so both are orientation preserving. Define $F=(p_K^-)^{-1}\circ p_K^+$ as a circle map, using the lift with $0<F(x)-x<\pi$. The two tangents through the same point have equal arm lengths and are symmetric around its radial ray. Therefore
$$
 a_K(x)=r\tan\big((F(x)-x)/2\big),\qquad
 b_K(x)=r\tan\big((x-F^{-1}(x))/2\big).
$$
Use the same normalization for $G=F_L$; equality of tangent chord data means $a_K+b_K=a_L+b_L$. With $D=a_K-a_L$ and $A(s)=r\tan(s/2)$, this gives
$$
 D(x)=A(F(x)-x)-A(G(x)-x)
     =A(F^{-1}(x)-x)-A(G^{-1}(x)-x).
$$
In particular the directions of strict inequality in the two differences $F-G$, $F^{-1}-G^{-1}$ agree, in these lifts, wherever nonzero.

## Gap transport and conservation
Let $Z=\{x\pmod{2\pi}:F(x)=G(x)\}$ with equality in the indicated lifts. If $Z$ were empty, one map would be strictly greater everywhere, and its inverse strictly less everywhere, contradicting the last formula. Equality $F=G$ at $x$ gives equality of inverse values at their common image $y$, and hence equality of forward values there as well. Likewise equality at $x$ yields equality of inverses there and then of the forward maps at their common inverse. Thus $Z$ is invariant in both directions. If $Z$ is the full circle, the equal positive endpoints already reconstruct $K=L$.

Take a complementary interval $I$ of $Z$, lift it to the real line, and put $J=F(I)=G(I)$, which is itself a complementary interval. Their endpoints agree in the chosen lifts; the order of the two forward maps on $I$ reverses for their inverse maps on $J$. The formula above therefore reverses the sign of $D$ from $I$ to $J$. Define $\mu(I)=\int_I|D(x)|\,dx>0$. Write $w(s)=A'(s)=\tfrac r2\sec^2(s/2)$. By Fubini, the $w(y-x)$-weighted area of the open region between the two graphs above $I$ can be integrated in either order:
$$
 \begin{split}
 \mu(I)&=\int_I\left|\int_{G(x)}^{F(x)} w(y-x)\,dy\right|dx\\
 &=\int_J\left|\int_{F^{-1}(y)}^{G^{-1}(y)}w(y-x)\,dx\right|dy
 =\int_J|D(y)|\,dy=\mu(J).
 \end{split}
$$
The last equality uses the evenness of $w$ and the inverse formula for $D$. The graph strip lies a fixed positive distance from the pole $y-x=\pi$, since both displacements are continuous and everywhere strictly between 0 and $\pi$; all integrals are well defined. Use lifts of $I,J$ throughout and periodicity for their circle interpretation; no modular seam is used as a graph coordinate.

The $\mu$-mass over the circle is finite. An infinite forward orbit of disjoint complementary intervals of equal positive mass is impossible. Thus there is a least period $q$ of $I$; alternating sign forces $q$ even. Each endpoint of $I$ has least period $q$ under $F$ and $G$. Indeed a returning orientation-preserving map of a proper interval fixes each endpoint, and fixing its left endpoint already forces return to the unique complementary interval leaving that endpoint on the right. The case of a single-point $Z$ also gives interval period 1 and is excluded by the alternating sign. On $Z$ the maps and iterates are the same; lift increments at the periodic endpoints therefore coincide. For an orientation-preserving circle homeomorphism with a periodic point of least period $q$, the rotation number has reduced denominator $q$. One way to see this is to order the $q$ orbit points cyclically: the map shifts them by a number of positions coprime to $q$, and the increasing lift sandwiches every other orbit between translates of that periodic one. Hence the two maps have the same rotation number and all gap periods equal its reduced denominator.

Since every lift increment lies strictly between $0$ and $\pi$, a two-step orbit advances by strictly less than $2\pi$ and cannot return to its starting point on the circle. Thus the even denominator is at least four.

## References

1. J. A. Barker and D. G. Larman, *Determination of convex bodies by certain sets of sectional volumes*, Discrete Mathematics **241** (2001), 79–96. [DOI](https://doi.org/10.1016/S0012-365X(01)00111-X).
2. A. Fish, D. Ryabogin, W. R. Sun and V. Yaskin, *On determination of convex bodies by their section functions*, 2026. [arXiv:2610.10229v1](https://arxiv.org/abs/2610.10229v1).
3. J. Haddad and D. Ryabogin, *On convex bodies with constant non-central sections*, 2026. [arXiv:2605.00299v1](https://arxiv.org/abs/2605.00299v1).
4. V. Yaskin, *Unique determination of convex polytopes by non-central sections*, Mathematische Annalen **349** (2011), 647–655. [Author’s copy](https://www.math.ualberta.ca/~vladyaskin/papers/non-central.pdf).

## AI Usage

OpenAI’s Dot developed and checked the reduction and drafted this note as part of OpenSmallProblems. Alexey Kravatskiy directs and curates the project.

