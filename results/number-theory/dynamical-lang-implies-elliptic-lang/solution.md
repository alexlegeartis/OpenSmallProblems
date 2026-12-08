# Dynamical Lang implies Lang’s elliptic height conjecture

Alexey Kravatskiy · 8 December 2026

## Abstract

The degree-four, one-dimensional case of the moduli-height form of the dynamical Lang conjecture implies Lang's lower bound for the canonical height of a non-torsion rational point on an elliptic curve. The bound controls the minimal discriminant, not just the $j$-invariant, and is uniform over number fields of bounded degree. The extra step recovers a bounded-height model of the **actual twist** from the coordinates of the point on a chosen representative of its $j$-class.

## Statement

Let $h$ be the absolute logarithmic Weil height, $\widehat h_E$ the Néron–Tate height normalized by $2\widehat h_E(P)=\lim_{n\to\infty}4^{-n}h(x([2^n]P))$, and $\mathfrak D(E/K)$ the minimal discriminant ideal. Set $\delta_K(E)=[K:\mathbf Q]^{-1}\log N_{K/\mathbf Q}\mathfrak D(E/K)$.

**Theorem.** Fix a positive integer $D$. Assume the case $N=1,d=4$ of the moduli-height dynamical Lang conjecture [1, Conjecture 16.3] in the following form: for every number field $K$ of degree at most $D$, every degree-four morphism $f:\mathbf P^1\to\mathbf P^1$ over $K$, and every $z\in\mathbf P^1(K)$ of infinite forward orbit, one has
$$
 \widehat h_f(z)\ge a_D h_{\mathcal M_4}([f])-b_D
$$
with $a_D>0$ and $b_D$ independent of $K,f,z$. Then there is $c_D>0$ for which every $E/K$ and every non-torsion $P\in E(K)$ obey
$$
  \widehat h_E(P)\ \ge\ c_D\max\{1,h(j(E)),\log N_{K/\mathbf Q}\mathfrak D(E/K)\}.
$$
This is the strengthened Lang height conjecture [2,3, Conjecture VIII.9.9], stated with a non-strict inequality since its constant can be decreased. The fixed-field version [4, Conjecture 25] alone gives the fixed-field conclusion.

## Proof

**Moduli height.** On a nonsingular short model $E:y^2=x^3+Ax+B$, doubling induces the degree-four morphism
$$
 F_E(X)=\frac{X^4-2AX^2-8BX+A^2}{4(X^3+AX+B)}.
$$
The $x$-projection $q:E\to\mathbf P^1$ intertwines $[2]$ and $F_E$. When $P$ is non-torsion, $x(P)$ has infinite orbit: a repetition would give $[2^m]P=\pm[2^n]P$ for $m>n$. By the defining limits, $\widehat h_{F_E}(x(P))=2\widehat h_E(P)$. In particular the point and map used in the input are defined over $K$.

The class of $F_E$ over $\overline K$ is determined by $j(E)$, since an isomorphism of elliptic curves descends to a change of coordinate on the quotient by inversion. Conversely its postcritical set is exactly $q(E[2])$: the local degree at $q(Q)$ is $e_q(2Q)/e_q(Q)$, because $[2]$ is étale. Thus its critical values are the images of the three nonzero two-torsion points, all of which map to $q(O)$. The four branch points recover $j(E)$, for example by the usual cross-ratio formula for a double cover. For $t=j/(j-1728)$, the short models $y^2=x^3-3tx-2t$ give a rational parameterization of this moduli curve on $j\ne0,1728$. Composing its nonconstant map to $\mathcal M_4$ with the fixed projective embedding that defines $h_{\mathcal M_4}$, and extending across the finitely many omitted parameters, gives a nonconstant morphism out of $\mathbf P^1_j$. For some integer $e>0$, the pullback of $\mathcal O(1)$ is therefore $\mathcal O(e)$; hence
$$
 h_{\mathcal M_4}([F_E])=e\,h(j(E))+O(1).
$$
The two exceptional $j$-values do not affect bounded error. The dynamical assumption now gives $h(j(E))\ll_D 1+\widehat h_E(P)$.

**Bounded models for the actual twist.** Unconditionally, write $H=1+h(j(E))+\widehat h_E(P)$. We show that there is a short model of $E$ over $K$ whose coefficient heights are $O(H)$, with absolute implied constant. For $j\ne0,1728$ take the reference model $E_0:y^2=x^3-3tx-2t$ above, and for $j=0,1728$ take respectively $y^2=x^3+1,\ y^2=x^3+x$. All reference coefficients have height $O(1+h(j))$. Let $Q=(X,Y)$ be the image of $P$ on $E_0$ under a scaling isomorphism over $\overline K$. The standard uniform height estimate for a degree-four morphism yields
$$
 h(X)\le2\widehat h_E(P)+O(1+h(j)),\qquad h(Y)=O(H).
$$
For completeness, if $F,G$ are the homogeneous degree-four numerator and denominator, the upper bound for $h([F:G])-4h$ follows by coefficient bounds at every place. For the lower bound the resultant identities express the resultant times each seventh power of a coordinate as a combination of $F,G$ with binary cubics whose coefficients are degree-seven minors of the Sylvester matrix. Summing the local inequalities via the product formula gives the absolute difference $O(1+h_{\rm coeff}(F,G))$. Telescoping for doubling on $E_0$ gives the bound for $h(X)$; the Weierstrass equation gives the bound for $h(Y)$. The height comparison and the use of a point on a fixed quadratic twist have antecedents in [3, Exercises 8.17–8.18].

* If $j\ne0,1728$, write $E$ as the quadratic twist by $d\in K^\times$ of $E_0$, so $X=x/d$ and $Y=y/(\sqrt d)^3$. The nonzero element $Y^2=y^2/d^3\in K^\times$ represents $d$ modulo squares. Twisting $E_0$ by $Y^2$ therefore gives a short model of $E$ with the desired coefficient heights. Non-torsion ensures $y\ne0$.
* If $j=1728$, a short model has form $y^2=x^3+Ax$. For $u^4=A$, $Y=y/u^3$; hence $Y^4=A(y/A)^4$ is a representative of $A$ modulo fourth powers with height $O(H)$. Replace $A$ by this representative.
* If $j=0$, a short model has form $y^2=x^3+B$. For $u^6=B$, $X=x/u^2,\ Y=y/u^3$. Both $a=X^3=x^3/B$ and $b=Y^2=y^2/B$ are nonzero elements of $K$ because $y=0$ gives two-torsion and, for this model, $x=0$ gives three-torsion. Then $a^2b^3=B(xy/B)^6$ represents $B$ modulo sixth powers with height $O(H)$. Replace $B$ by this representative.

For any of these resulting short models, write its coefficients as $A',B'$ and its nonzero discriminant as $\Delta=-16(4(A')^3+27(B')^2)$. At a finite prime $\mathfrak p$ take $b_{\mathfrak p}=\max\{0,-v_{\mathfrak p}(A'),-v_{\mathfrak p}(B')\}$, with zero coefficients ignored. Scaling $x,y$ by $\pi^{2b_{\mathfrak p}},\pi^{3b_{\mathfrak p}}$ over $K_{\mathfrak p}$ gives an integral model of discriminant valuation $v_{\mathfrak p}(\Delta)+12b_{\mathfrak p}$. The local minimal discriminant exponent is no larger. Summing over $\mathfrak p$, and using $h(1/\Delta)=h(\Delta)$, gives
$$
 \delta_K(E)\le h(\Delta)+12h(A')+12h(B')\ll H.
$$
This estimate is absolute and does not require a global minimal Weierstrass equation.

**Removing the additive loss.** Combining the preceding bounds gives $\max\{1,h(j),\delta_K(E)\}\ll_D1+\widehat h_E(P)$. If $\widehat h_E(P)\ge1$, this proves the result. Otherwise $H$ is bounded in terms of $D$, so the short models just constructed have bounded coefficient heights and degrees at most $D$. Northcott's theorem gives finitely many such models. On that finite list, points of canonical height at most 1 and degree at most $D$ form a finite set (use the height-difference estimate on their $x$-coordinates and then the quadratic equation for $y$). Its non-torsion canonical heights have a positive minimum, if the set is nonempty. This removes the additive constant. Finally $\log N_{K/\mathbf Q}\mathfrak D(E/K)=[K:\mathbf Q]\delta_K(E)\le D\delta_K(E)$, so changing the constant gives the stated unnormalized bound.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. R. Benedetto, P. Ingram, R. Jones, M. Manes, J. H. Silverman and T. J. Tucker, “Current trends and open problems in arithmetic dynamics,” *Bull. Amer. Math. Soc.* **56** (2019), 611–685, [doi:10.1090/bull/1665](https://doi.org/10.1090/bull/1665); [arXiv:1806.04980v2 (2018), §16, Conjecture 16.3](https://arxiv.org/html/1806.04980v2#S16).
2. S. Lang, *Elliptic Curves: Diophantine Analysis*, Springer, 1978, p. 92, [doi:10.1007/978-3-662-07010-9](https://doi.org/10.1007/978-3-662-07010-9).
3. J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009, [Conjecture VIII.9.9, p. 253](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=268) and [Exercises 8.17–8.18](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=280).
4. J. H. Silverman, “Dynamical degrees, arithmetic degrees, and canonical heights: history, conjectures, and future directions,” [arXiv:2408.01559 (2024), §12, Conjecture 25](https://arxiv.org/pdf/2408.01559#page=9).
5. J. H. Silverman, *The Arithmetic of Dynamical Systems*, Springer, 2007, Conjecture 4.98, [doi:10.1007/978-0-387-69904-2](https://doi.org/10.1007/978-0-387-69904-2).
6. R. Zhang, “The $abcd$ conjecture, uniform boundedness, and dynamical systems,” *Publ. Math. Besançon Algèbre Théorie Nr.* (2024), 119–134, Conjecture 3.17, [doi:10.5802/pmb.58](https://doi.org/10.5802/pmb.58).

The arithmetic-dynamics conjecture was already introduced as an analogue of Lang's conjecture. The proof here uses only the moduli-height term in [1,4], not the extra minimal-resultant term in the formulation of [5] discussed in [6]. The moduli of the doubling map alone knows $j$ but does not distinguish twists; it is the coordinate-based model estimate that recovers the minimal-discriminant conclusion.

