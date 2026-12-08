# Schneider's higher-order difference-body minimum in dimension three

Alexey Kravatskiy · December 8, 2026

## Question

Do ellipsoids minimize the normalized volume of Schneider's higher-order difference body in dimension three, without assuming central symmetry?

## Answer

Yes, for every integer \(m\ge2\). For a convex body \(K\subset\mathbb R^3\), put
\[
D^m(K)=\{(x_1,\ldots,x_m):K\cap(K+x_1)\cap\cdots\cap(K+x_m)\ne\varnothing\}.
\]
Then
\[
\frac{|D^m(K)|}{|K|^m}\ge (m+1)+3m(m+1)+\frac{9\pi^2}{16}\binom{m+1}{3}.
\]
Equality holds exactly for ellipsoids. Blaschke symmetrization cannot increase this ratio in dimension three, and decreases it strictly for a body without a center of symmetry.


## A cone comparison

For an independent triple \(u=(u_1,u_2,u_3)\) of unit vectors let Γ(u) be normalized solid angle of its positive cone. Let μ be the surface area measure of K, so ∫u dμ(u)=0, and denote
\[
 b=B(K,K,K)=\int |\det(u_1,u_2,u_3)|\Gamma(u)\,d\mu^3(u).
\]
We prove \(b\ge 3|\Pi K|/4\), with equality for centrally symmetric K. This extends the Weil–Schneider comparison to nonsymmetric bodies. A second proof follows from the mixed Aleksandrov–Fenchel inequality of Kotrbatý and Wannerer [3, Theorem 1.4], as detailed in the PDF.

First suppose K is a polytope, so μ has finite support. Choose a generic r on S² and let \(s_i=\operatorname{sign}((U^{-1}r)_i)\), with U=[u₁ u₂ u₃]. The sphere average of \(1_{r\in\mathrm{pos}(u_i)}\) equals Γ. Ignore dependent tuples (determinant zero) and the finitely many exceptional great circles in r. The even part under r↦−r of \(8\,1_{r\in\mathrm{pos}(u_i)}=\prod_i(1+s_i)\) is \(1+s_1s_2+s_1s_3+s_2s_3\). Consequently, it suffices to show that each pair term contributes nonnegatively for generic r.

For the pair 1,2, condition on w=u₃ and project to the oriented plane W=w⊥. Write p_i=proj_W u_i, q=proj_W r, with planar determinant oriented by w. Then \(|\det U|=|\det_2(p_1,p_2)|\). The coefficients of u₁,u₂ in U⁻¹r are precisely the two coefficients of q in the basis (p₁,p₂). Push μ to S(W) by \(u\mapsto \operatorname{proj}_W(u)/|\operatorname{proj}_W(u)|\) with weight \(|\operatorname{proj}_W(u)|\), dropping zero projections; call this ν. Both the determinant and the two signs now reduce exactly to those for the planar measure ν. It is centered since \(\int \theta\,d\nu(\theta)=\operatorname{proj}_W\int u\,d\mu(u)=0\). Its support spans W since μ spans R³; centering then excludes containment in a closed semicircle. Thus ν is the surface area (edge length) measure of a planar polygon L=L_w, by the planar Minkowski existence theorem, or by rotating its atoms by π/2 and concatenating the resulting weighted edge vectors in angular order.

Write \(D=\det_2(a,b)\), with a,b unit vectors sampled with ν, and define \(F_2(q)=\iint |D|1_{q\in\mathrm{pos}(a,b)}\,d\nu^2\). Again omit D=0. For generic q, planar signs satisfy \(|D|s_a=D\,\operatorname{sign}(\det_2(q,b))\) and the analogous identity for s_b. Each singleton integrates to zero, because D is linear in the variable not appearing in its sign factor. Therefore the conditioned pair term is
\[
 \iint |D|s_as_b\,d\nu^2=4F_2(q)-\iint |D|\,d\nu^2.
\]
Here \(F_2(q)=2V_2(L,-L)\). One elementary proof: in \(a_0L-b_0L\), choose the point maximizing ⟨q,z⟩ in each fiber \(a_0L\cap(b_0L+x)\). A pair of edges with outward normals a,b contributes its difference parallelogram precisely when q is in their positive cone. It has area \(a_0b_0|D|\) times the two edge lengths. Cells are disjoint up to null sets by unique maximizers. Vertex-interior cells contribute only \(a_0^2\) or \(b_0^2\); face pairs with total codimension >2, or dependent pairs, have lower-dimensional difference images. Whole-edge maxima are excluded by generic q. Comparing the \(a_0b_0\) coefficient proves the formula. Equivalently, this is Schneider (2000), equations (25), (28), (32), in dimension two.

The standard planar zonoid determinant formula and \(\Pi L=R_{\pi/2}(L-L)\) give \(\iint |D|\,d\nu^2=2|L-L|=4(|L|+V_2(L,-L))\). Thus the conditioned pair term equals \(4(V_2(L,-L)-|L|)\ge0\) by Minkowski's mixed area inequality. The same computation applies to each pair. Averaging over r is legitimate since all terms are bounded on the finite support. Cauchy's projection-body formula and the zonoid volume determinant formula in dimension three now give \(8b\ge \int |\det U|\,d\mu^3=6|\Pi K|\). If K is centrally symmetric, each ν is even, L is centrally symmetric up to translation, and every pair term vanishes. For arbitrary K approximate by polytopes, using continuity of mixed volumes and projection-body volume for the limit. (No continuity of inverse U or sign functions is needed.) In fact the polytope calculation gives
\[
 b=\tfrac34|\Pi K|+\tfrac32\int\!\big(V_2(L_w,-L_w)-|L_w|\big)\,d\mu(w).
\]


## All-order coefficient calculation

For m+1 sets the translative volume of the intersection support is the volume of the linear image of their Cartesian product under \(f(z_0,\ldots,z_m)=(z_0-z_1,\ldots,z_0-z_m)\). Insert scales t_i on the factors. By Schneider (2000), (2) or (25)–(28), this volume polynomial has only exponents 0≤a_i≤3 summing to 3m. A permutation of the factors induces a unimodular linear change of difference coordinates (for base swap 0↔j, new j block is minus old j and other blocks subtract old j), so coefficients are symmetric in their labelled exponent pattern. Deficits \(3-a_i\) sum to 3. If an exponent is 3, use that factor as base: writing the Minkowski sum as \(\Delta_m(t_0K)+\sum_{j=1}^m\iota_j(-t_jK)\), the coefficient of \(t_j^3\) in a coordinate block is v times the lower-dimensional projection obtained by deleting that block. To see this directly, for a fixed nontrivial fiber of the unscaled remaining sum, adding \(t_j(-K)\) in the fiber gives 3D volume with normalized leading coefficient v, uniformly bounded by a fixed enclosing dilation for dominated convergence. Fubini identifies the coefficient as the projected volume times v. By permutation the same holds in any factor; see also Schneider (2000), pp. 536–537.

The deficits have three possible types:
* (3): m+1 choices, coefficient v^m.
* (2,1): m(m+1) ordered choices. After removing all full-exponent factors, it is a term of \(|aK-bK|\) in R³, with coefficient \(3V_3(K,K,-K)\); swapping the two bodies gives the same value by reflection. Thus each contributes \(3v^{m-1}V_3(K,K,-K)\).
* (1,1,1): \(\binom{m+1}{3}\) choices, each contributes \(v^{m-2}b\). The reduced coefficient is \(V^{(0)}_{2,2,2}\), exactly b by Schneider (2000), (18), (30), or Chen–Feng–Li–Xi–Xu (2026), Lemma 5.1 (their \(90V_6\) is the multinomial coefficient 6!/(2!)³ times mixed volume, not an extra multiplier in this formula).

At scales one this proves
\[
 S_m(K)=(m+1)+3m(m+1)\frac{V_3(K,K,-K)}{v}
            +\binom{m+1}{3}\frac b{v^2}.
\]
Minkowski gives \(V_3(K,K,-K)\ge v\), while \(b/v^2\ge \frac34|\Pi K|/v^2\ge 9\pi^2/16\) by Theorem 1.1 of Chen–Feng–Li–Xi–Xu. Their theorem applies to all full-dimensional convex K without assumed symmetry; their internal reduction to symmetric bodies is through the Blaschke body and the equality conclusion covers arbitrary K. Since m≥2 the last coefficient is positive, so equality forces equality in the cited Petty inequality, precisely an ellipsoid. Conversely ellipsoids are centrally symmetric up to translation; they give equality in all three comparisons. All constructions are translation invariant. For the ball \(\Pi B^3=\pi B^3\), giving \(|\Pi B^3|/|B^3|^2=3\pi^2/4\).

The argument also gives a Blaschke symmetrization inequality in dimension three: for the body \(\nabla K\) whose surface area measure is the even part of μ, \(|\Pi\nabla K|=|\Pi K|\), \(|\nabla K|\ge |K|\), and equality for \(\nabla K\) in the cone bound, while its mixed-volume ratio is one. Hence \(S_m(K)\ge S_m(\nabla K)\), strictly when K is not centrally symmetric up to translation. This is Blaschke averaging of surface area measures, not the Steiner symmetrization disproven in Haddad–Langharst–Livshyts–Putterman.


## References

1. R. Schneider, [*Eine Verallgemeinerung des Differenzenkörpers*](https://doi.org/10.1007/BF01303445), Monatshefte für Mathematik 74 (1970), 258–272.
2. R. Schneider, [*Mixed functionals of convex bodies*](https://doi.org/10.1007/s004540010054), Discrete & Computational Geometry 24 (2000), 527–538.
3. J. Kotrbatý and T. Wannerer, [*On mixed Hodge–Riemann relations for translation-invariant valuations and Aleksandrov–Fenchel inequalities*](https://arxiv.org/abs/2011.10248), Communications in Contemporary Mathematics 24 (2022), 2150049.
4. J. Haddad, D. Langharst, G. V. Livshyts and E. Putterman, [*On the polar of Schneider’s difference body*](https://arxiv.org/abs/2503.06191v4), 2025.
5. D. Langharst, [*On moment-entropy inequalities in the space of matrices*](https://doi.org/10.1214/26-EJP1552), Electronic Journal of Probability 31 (2026), no. 95. Page 5 describes the dimension-three connection with Petty.
6. S. Chen, Y. Feng, Y. Li, D. Xi and L. Xu, [*Petty’s conjectured projection inequality in dimension three*](https://www.researchgate.net/publication/411808818_PETTY%27S_CONJECTURED_PROJECTION_INEQUALITY_IN_DIMENSION_THREE), 2026. Theorem 1.1 is the sharp three-dimensional projection-volume inequality used here.

## AI Usage

OpenAI’s Dot identified the nonsymmetric reduction, developed and checked the proof, and drafted the note. Alexey Kravatskiy directs and curates OpenSmallProblems.
