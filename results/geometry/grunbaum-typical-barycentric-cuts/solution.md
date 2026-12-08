# Infinitely many barycentric cuts through one point of a typical convex body

Alexey Kravatskiy · December 8, 2026

## Abstract

A hyperplane section of a convex body is barycentric at a point if that point is its centroid. In every dimension at least two, we prove that a Baire-generic convex body has an interior point at which infinitely many distinct hyperplane sections are barycentric. We construct local clusters of regular cuts and a persistent source of further cuts, then use nested target balls to keep all of the cuts at one common point.

## Question and result

Grünbaum asked in 1961 whether every convex body in $\mathbb R^n$ has an interior point that is the centroid of at least $n+1$ distinct hyperplane sections [1](https://doi.org/10.4064/cm-8-1-39-42). The point is free to vary with the body; it is not required to be the centroid or the Tukey median of the body. Patáková, Tancer and Wagner obtained four cuts in all dimensions $n\ge3$ [2](https://doi.org/10.1007/s00454-021-00364-7). Jiao and Zhu raised the universal bound to five and settled the question in dimension four [3, Theorem 4.5 and Corollary 4.6](https://arxiv.org/abs/2608.01721v2); their Remark 4.7 leaves the general bound open in dimensions $n\ge5$. Karasev's dimension-dependent coincidence results for section-center maps are related [4, §3](https://arxiv.org/abs/1106.6176).

Let $\mathcal K^n$ be the space of compact convex sets in $\mathbb R^n$ with nonempty interior, with the Hausdorff metric. For a hyperplane $H$ meeting $\operatorname{int}K$, write 

$$
\Gamma_K(H)=c(K\cap H)
$$

 for the centroid of the section, computed in $H$. Hyperplanes are counted without orientation.

**Theorem 1**. *For every $n\ge2$ there is a dense $G_\delta$ subset of $\mathcal K^n$ such that each of its bodies has an interior point $p$ with $\#\Gamma_K^{-1}(p)=\infty$.*

The point $p$ is the same for all the cuts of a given body. The statement is about a Baire-generic body, not every body.

## Cap coordinates and an initial degenerate cut

In graph coordinates, write the hyperplane as $H(y,s)=\{z=y\cdot x'+s\}$, where $x',y\in\mathbb R^{n-1}$. Write $W(y,s)$ for the volume above it, $A(y,s)>0$ for the volume of the horizontal projection of the section, and $r(y,s)$ for the projected centroid. For smooth positively curved $K$, every section through the interior is transverse to the boundary. In these coordinates, 

$$
\tag{1}
W_s=-A,\qquad W_y=-Ar,\qquad
 \Gamma_K(H(y,s))=(r,s+y\cdot r).
$$

The first two formulas follow by differentiating the cap integral; the constant graph area factor cancels in the centroid. In particular, the critical orientations of the cap-volume function through a point are exactly its barycentric cuts, as in [2](https://doi.org/10.1007/s00454-021-00364-7), [3](https://arxiv.org/abs/2608.01721v2).

For a unit vector $u$ and $0<\delta<\operatorname{vol}K$, let $h_\delta(u)$ be the intercept of the upper cap of volume $\delta$ in direction $u$. This is smooth at intermediate levels. At a fixed level, let $s_\delta(y)$ be its graph intercept. From $W(y,s_\delta(y))=\delta$, 

$$
Ds_\delta(0)=-r(0,s_\delta(0)).
$$

For $p=\Gamma_K(H(0,s_\delta(0)))$, the cap through $p$ has intercept $s_\delta(0)-r(0,s_\delta(0))\cdot y$. Its Hessian at $y=0$ is $-W_sD^2s_\delta(0)$. Using 

$$
s_\delta(y)=\sqrt{1+|y|^2}\,
 h_\delta\bigl((-y,1)/\sqrt{1+|y|^2}\bigr)
$$

 identifies $D^2s_\delta(0)$ with $\nabla^2_{\mathbb S}h_\delta+h_\delta I$.

For small $\delta$, this operator is positive definite. Indeed, near a support point write the upper boundary as $z=-b(u,x')$, with $b$ vanishing to second order and with positive Hessian. The parameter-dependent Morse lemma makes $b=|w|^2$. A cap of height $\tau$ then has volume $\tau^{(n+1)/2}\Psi(u,\sqrt{\tau})$, with $\Psi$ smooth and positive at $\tau=0$, by scaling the integral over $|w|\le\sqrt\tau$. The implicit function theorem gives $\tau\to0$ in $C^2$ in $u$. Consequently $h_\delta$ tends in $C^2$ to the support function of $K$, whose curvature operator is positive definite. The identity $h_{\operatorname{vol}K-\delta}(u)=-h_\delta(-u)$ gives negative definiteness at the opposite end. For any fixed $u$, a first zero of the least eigenvalue supplies a barycentric cut with positive semidefinite directional cap Hessian and nonzero kernel.

## Local perturbation at a degenerate cut

**Lemma 1**. *Let $K$ be smooth and positively curved, and let $H$ be a barycentric cut at $p$ with positive semidefinite directional cap Hessian and nonzero kernel. In an arbitrarily small Hausdorff perturbation of $K$, remaining smooth and positively curved, one can produce at the same $p$ any prescribed finite number of regular cuts and an additional cut with corank-one positive semidefinite Hessian and nonzero cubic along its kernel. All these cuts can be confined to any neighborhood of $H$.*

Translate $p$ to $0$ and take $H=\{z=0\}$. Put $m=n-1$ and use the radial graph of the horizontal slices in a thin collar: 

$$
(R_0(\omega,z)\omega,z),\qquad
  \omega\in\mathbb S^{m-1},\qquad a_0(\omega)=R_0(\omega,0)>0.
$$

Every small horizontal slice contains its horizontal origin. For a slope $tv$, put $\phi=v\cdot\omega$. The radius $R(t,\omega)$ of the projected slanted section satisfies $R(t,\omega)=R_0(\omega,t\phi R(t,\omega))$. Thus for the cap profile $F(y)=W(y,0)$, (1) gives 

$$
\frac{d}{dt}F(tv)
   =-\frac1{m+1}\int_{\mathbb S^{m-1}} R(t,\omega)^{m+1}\phi\,d\sigma(\omega).
$$

If only the $(j-1)$st vertical jet at $z=0$ is changed by $B(\omega)$, with all lower jets fixed, the leading change of $R$ is $B(t\phi a_0)^{j-1}/(j-1)!$. Hence the lower positive-order directional jets do not change, and 

$$
\tag{2}
 \Delta D^jF(0)[v^j]=-\int_{\mathbb S^{m-1}}
B(\omega)a_0(\omega)^{m+j-1}(v\cdot\omega)^j\,d\sigma(\omega).
$$

The sphere $\mathbb S^0$ is given counting measure when $m=1$.

For $j=2$, any small Hessian correction is possible with $B$ equal to $a_0^{-m-1}$ times a homogeneous quadratic. The corresponding quadratic moment Gram matrix is positive definite. Multiplying $zB(\omega)$ by a fixed collar cutoff realizes the change with arbitrarily small $C^2$ norm. Lift all but one kernel direction, leaving a positive block in transverse variables $w$ and a one dimensional kernel variable $x$. Solve $F_w(x,w(x))=0$ by the implicit function theorem, with $w(0)=w'(0)=0$, and write $g(x)=F(x,w(x))$. There are no transverse variables for $n=2$. A change in $F$ starting in homogeneous degree $j\ge3$ changes the reduced degree-$j$ term just by its restriction to $w=0$. Indeed the implicit solutions then differ by $O(|x|^{j-1})$; stationarity in $w$ makes the resulting change to the old function quadratic in that difference.

To kill the reduced cubic in (2), set 

$$
B=-a_0^{-m-2}(M+b),
$$

 where $b$ is an odd cubic on the sphere, chosen for the required scalar moment, and $M>\|b\|_\infty$. The constant has zero cubic moment. The second vertical jet correction is pointwise negative, and can be realized without losing curvature. Write the change as $(-B(\omega))\varphi(z)$ with $\varphi(0)=\varphi'(0)=0$ and $\varphi''(0)=-1$. Choose $\varphi''$ even, equal near zero to a nonpositive bump supported in $|z|<\eta$, and compensate on $z>0$ by two fixed bumps with distinct first moments. The two coefficients make the zeroth and first moments on $z>0$ vanish and are $O(\eta)$. Reflect to $z<0$ and integrate twice. This gives a compactly supported smooth $\varphi$ with $C^1$ norm $O(\eta)$ and positive part of $\varphi''$ bounded by $O(\eta)$. The unnormalized outward normal of the radial graph is 

$$
\bigl(\omega-R_0^{-1}\nabla_\omega R_0,\,-(R_0)_z\bigr).
$$

The vertical entry of the second fundamental form defined using this normal is $-(R_0)_{zz}$ exactly. It can increase in the core of the change and decreases by at most $o(1)$ away from it; all other entries change by $o(1)$. Strict positive curvature survives.

For $j\ge4$ any needed scalar moment in the kernel direction is available in (2). A cutoff times $B(\omega)z^{j-1}/(j-1)!$ in a sufficiently narrow collar has arbitrary small $C^2$ norm and keeps lower jets fixed. Thus one can kill the reduced jets through any fixed finite order $L$. All perturbations have preserved $R_0(\omega,0)$, so the original section still has centroid $0$. The modified closed surface remains convex: its positive second fundamental form makes its Gauss map a local diffeomorphism, and the $C^1$-small embedding perturbation preserves degree one. The Gauss map is therefore a diffeomorphism. Extrema in each normal direction give the unique support point.

We now prescribe the cap profile exactly on a small orientation patch. Rubin's hemispherical transform $T$ is an isomorphism on smooth odd functions [5](https://doi.org/10.1007/BF02791259), [3](https://arxiv.org/abs/2608.01721v2). It is continuous in the $C^\infty$ topology, for example by commuting with infinitesimal rotations; the Fréchet open mapping theorem gives constants $C,L$ such that 

$$
\|T^{-1}\psi\|_{C^2}\le C\|\psi\|_{C^L}
       \quad\text{for smooth odd }\psi.
$$

Take this $L$ (increased to at least three) in the preceding construction. If the current body's radial function about $0$ is $\rho$, its cap profile is $T(\rho^n)/n$. Thus $\rho_{\mathrm{new}}^n=\rho^n+nT^{-1}\psi$ realizes an exact cap change $\psi$. For $\psi$ sufficiently small in $C^L$ its radial graph is still positive and has positive curvature.

In slope coordinates subtract $g(x)-g(0)$, multiplying by a cutoff supported on a shrinking box and equal to one in its smaller box. Extend the change oddly on the antipodal orientation patch. Since all the reduced jets through $L$ vanish, the $C^L$ norm of this subtraction tends to zero with box size. In a small interval the curve $(x,w(x))$ stays in the smaller box, and the reduced profile is constant there. Add small smooth functions of $x$, constant in $w$ near the curve, with any finite number of simple critical points and with a nonzero cubic germ at an additional point. These prescriptions can use disjoint intervals and smooth cutoffs; an overall small multiplier makes the $C^L$ norm as small as needed. The transverse Hessian remains positive, so each simple critical point yields a nondegenerate cap Hessian and hence a regular point of $\Gamma_K$ by (1). At a barycentric cut, translate the target to $0$ and make the plane horizontal. In (1), $D_y r=-D^2 F/A$, while the last coordinate of $\Gamma_K$ has derivatives $0$ in $y$ and $1$ in $s$. The derivative of $\Gamma_K$ is therefore invertible when $D^2F$ is. The cubic germ yields the additional cut stated in Lemma 1. All directions are in one small orientation patch and hence distinct as unoriented cuts.

## Persistence and proof of Theorem 1

Call the extra cubic cut a *marked cut*. It provides a short path in the space of hyperplanes on which the least cap-Hessian eigenvalue, computed at the moving barycenter of each section, has opposite strict signs at the endpoints, with all other eigenvalues uniformly positive. To check this, use the locus of transverse stationarity $y=(x,w(x))$ and the graph planes of slope $y$ through the marked target $0$, shifting the local $x$ coordinate so the cubic is at $0$. Their centroids $p_x$ are $O(x^2)$ by (1) since $\nabla F=(g'(x),0)$ on this locus. At the fixed target $0$ the transverse block stays positive and the Schur complement is $g''(x)$, with a simple zero at $0$. Replacing the target by $p_x$ changes the Hessian by $O(x^2)$, so the two strict endpoint signs persist for a sufficiently short path. The path's entire centroid image lies arbitrarily close to the marked target.

We use two forms of persistence. First, $\Gamma_K$ is continuous under Hausdorff perturbation, uniformly on compact local charts of hyperplanes cutting the interior. For graph planes near any fixed one, choose the point $c_s=(0,s)$ in a common interior ball and put $L_yx'=(x',y\cdot x')$. The reciprocal projected section radius in direction $\omega$ is 

$$
\max_{v\in\mathbb S^{n-1}}
       \frac{v\cdot L_y\omega}{h_K(v)-v\cdot c_s}.
$$

The denominator is bounded away from zero. Hence radii and the polar integrals defining section volume and first moment converge uniformly. In particular, a regular cut has a small open hyperplane window with compact closure and nonzero local degree at its target. If the target varies in a sufficiently small closed ball avoiding the image of the window boundary, that degree persists for all bodies nearby, including nonsmooth ones.

Second, the marked path retains its signs and transverse gap for nearby smooth positively curved bodies. With a common interior origin, the convex gauges $q_J$ of $J\to K$ converge uniformly on compact sets. If both bodies are smooth, the gradients converge uniformly on compact subsets away from the origin: for each partial derivative bound it by forward and backward secants, first taking the increment small for the smooth limit, then taking $J$ close. For a hyperplane of the frozen path recenter at its moving section centroid $p_J$. In the consistently oriented local frame, the slice radius satisfies $q_J(p_J+R_0\omega+zu)=1$. At the rim $z=0$, 

$$
(R_0)_z=-\frac{\nabla q_J\cdot u}{\nabla q_J\cdot\omega}.
$$

The denominator is uniformly positive: homogeneity gives $R_0\nabla q_J\cdot\omega=1-\nabla q_J\cdot p_J
\ge1-q_J(p_J)$, and the latter is bounded below by interior compactness. Thus the rim radii and their first vertical derivatives are uniformly close along the path. Formula (2) with $j=2$, or direct differentiation of the projected first moment, gives uniform convergence of the cap Hessians at the moving barycenters. The path retains a positive semidefinite corank-one cut by the intermediate value theorem. This second persistence is needed only for smooth bodies used in refinements.

We finish with a nested Baire argument. A neighborhood in $\mathcal K^n$ will carry a closed target ball $B$, contained in the interior of every body in the neighborhood, and disjoint hyperplane windows with nonzero degrees throughout $B$. It also carries a disjoint active window containing a marked path whose centroid image stays in $\operatorname{int}B$ and whose tests above hold for every smooth body in the neighborhood. Every nonempty open set contains such a neighborhood: smooth positively curved bodies are dense, and the initial degenerate cut and Lemma 1 give a regular cut and a marked one at the same target.

Every nonempty open refinement of such a neighborhood contains a new one with one more counted window. Take a smooth member of the refinement. Its active path supplies a degenerate cut with target in $\operatorname{int}B$. Apply Lemma 1 inside the refinement and inside the old active window. This makes a new regular cut and a new marked cut at that target. Choose their disjoint windows inside the old active window, and choose a new closed target ball strictly inside $B$, small enough for the new degree and the new marked path. Keep the old degree windows, and use only the new marked window for the next active step. Shrink the neighborhood to ensure the stated persistence, and require the target ball at generation $j$ to have diameter at most $2^{-j}$.

Take a maximal disjoint family of these open neighborhoods at the first level, then in each parent at every succeeding level. Each family is countable by second countability; its union is dense in its parent by the refinement property. The unions at successive levels are nested open dense sets. The space $\mathcal K^n$ is Baire, being the open full-dimensional subspace of the complete Hausdorff space of nonempty compact convex sets. A body in the intersection belongs to a unique nested chain. Its nested closed target balls shrink to one interior point $p$. The counted source windows in this chain are pairwise disjoint and each has nonzero degree at $p$. Each therefore contains a preimage of $p$ under $\Gamma_K$. These are infinitely many distinct hyperplanes through $p$, proving the theorem.

## AI Usage

This note is part of OpenSmallProblems. OpenAI's Dot developed the collar perturbation and nested Baire argument, checked the proof against the cited literature, and drafted the manuscript. Alexey Kravatskiy directs and curates the project.

## References

1. B. Grünbaum, *On some properties of convex sets*, Colloquium Mathematicum 8 (1961), 39–42. [Source](https://doi.org/10.4064/cm-8-1-39-42)
2. Z. Patáková, M. Tancer and U. Wagner, *Barycentric cuts through a convex body*, Discrete & Computational Geometry 68 (2022), 1133–1154. [Source](https://doi.org/10.1007/s00454-021-00364-7)
3. X. Jiao and H. Zhu, *Barycentric cuts at maximal depth and a five-cut theorem*, arXiv:2608.01721v2 (2026). [Source](https://arxiv.org/abs/2608.01721v2)
4. R. N. Karasev, *Geometric coincidence results from multiplicity of continuous maps*, arXiv:1106.6176 (2011). [Source](https://arxiv.org/abs/1106.6176)
5. B. Rubin, *Inversion and characterization of the hemispherical transform*, Journal d’Analyse Mathématique 77 (1999), 105–128. [Source](https://doi.org/10.1007/BF02791259)
