# The sharp denominator of the first adjoint in dimension four

Alexey Kravatskiy  
7 December 2026

**Theorem.** Let \(M\) be a rank-four lattice, \(N=M^*\), and let \(P\subset M_\mathbb R\) be smooth, full-dimensional, and a lattice polytope. In the primitive inward facet description \(P=\{\langle u_i,x\rangle\ge b_i\}\) with \(b_i\in\mathbb Z\), let \(P_t=\{\langle u_i,x\rangle\ge b_i+t\}\). If \(P_1\) is nonempty, all its vertices belong to \(\tfrac12 M\). Section 5 gives an explicit vertex of denominator two. This includes lower-dimensional nonempty \(P_1\).

## 1. Fixed normal fans and precise toric input

For \(t<1\), \(P_t\) is full dimensional: if \(x\in P_1\) and \(y\in\operatorname{int} P\), the point \(tx+(1-t)y\) satisfies all inequalities for \(P_t\) strictly. If an original inequality ever ceases to be a facet at a time \(s<1\) when \(P_s\) is full dimensional, it is redundant then, and strictly redundant for \(t>s\). Indeed \(g(t)=\min_{P_t^{\setminus i}}\langle u_i,x\rangle-b_i-t\) is convex: once the inequality is redundant it is bounded below via conic LP duality, and the dual expresses \(g\) as the supremum of affine functions of \(t\). Here \(P_t^{\setminus i}\) omits constraint \(i\), \(g(0)<0\) because the original inequality is an actual facet, and \(g(s)\ge0\). The secant inequality gives \(g(t)>0\) for \(t>s\). Thus a removed ray cannot reappear. All active ray supports are always the original \(b_i+t\), in particular the constant terms are integers.

The standard toric wall description used below is Cox–Little–Schenck, *Toric Varieties* (2011), [Chapter 15, §15.4, Proposition 15.4.1, Lemma 15.4.2 and Proposition 15.4.5](https://pi.math.cornell.edu/~tsh/cornell-only/cox-little-schenck-toric.pdf#page=785), and [§15.3, Theorem 15.3.13](https://pi.math.cornell.edu/~tsh/cornell-only/cox-little-schenck-toric.pdf#page=779). Also see Casagrande, [*Contractible classes in toric varieties*](https://doi.org/10.1007/s00209-002-0453-3) (2003), for the smooth case. In a projective simplicial toric variety the nef cone is dual to the polyhedral cone of curves. A rational nef divisor gives the contraction of the face on which it vanishes. As the inward supports of the original rays increase by \(t\), the divisor on a fixed fan changes by \(tK\), since the divisor coefficients are \(-b_i-t\) and \(K=-\sum D_i\). Accordingly, at a first degeneration of a fixed fan, every extremal ray of the contraction face is \(K\)-negative: for each its divisor degree was positive strictly before the degeneration and is zero at it.

Write the primitive circuit relation for such an extremal ray as
\[
 \sum_{a\in A}\lambda_a a=\sum_{b\in B}\lambda_b b,\qquad \lambda_i\in\mathbb Z_{>0}.
\]
Here \(B=J_+\) in the toric wall relation, \(A=J_-\); the invariant divisor intersections are a positive multiple of the signed coefficients (positive on \(B\)). The old local maximal cones are obtained by taking all circuit rays except one \(b\in B\), together with the same complementary cone when the circuit is not full rank. The contracted fan uses the entire circuit in place of its old subdivision. Since \(P_{t_0}\) has full dimension for \(t_0<1\), all rays of the contraction face are birational, excluding \(A=\varnothing\) (fiber type). We have \(|A|+|B|\le5\). A singleton \(A=\{a\}\) is a divisorial contraction centered on the entire torus-invariant divisor \(E_a\); \(E_a\cdot R<0\). For \((1,h)\) the fibers over its image come from the simplex fan associated with the \(h\) rays of \(B\), in particular are \(\mathbb P^{h-1}\) when those coefficients are all 1 and the local basis is unimodular. The contracted image of \(E_a\) is the orbit closure of the \(h\)-dimensional cone on \(B\), of dimension \(4-h\). Thus for \(h=3\) the center maps to a projective curve with general \(\mathbb P^2\) fiber, whereas for \(h=4\) it maps to a point.

Intersecting the circuit relation with the support equalities at the wall yields
\[
 t_0\Delta=\sum_{a\in A}\lambda_a b_a-\sum_{b\in B}\lambda_b b_b\in\mathbb Z,\qquad
 \Delta=\sum_{b\in B}\lambda_b-\sum_{a\in A}\lambda_a>0.
\]
To see the sign directly, on an old cone omitting \(b_j\) the support equation of \(b_j\) has positive slack before \(t_0\); multiply that slack by \(\lambda_{b_j}\) and use the relation to get exactly the right side minus \(t\Delta\). For a fixed complementary maximal link cone, the lattice determinant of the old cone omitting \(b_j\) is \(\kappa\lambda_{b_j}\), where \(\kappa\) is a positive integer by the cofactor formula and primitivity of the relation. For a divisorial circuit, the determinant of the replacement cone is \(\kappa\lambda_a\).

## 2. The complete list of candidate extremal events before 1

Inductively all old maximal cones will have determinant 1 or 2. For determinant 2 we also require that the unique nontrivial linear relation on its four primitive generators modulo \(2N\) is the sum of all four. We verify the preservation in §4, with concurrency handled in §3.

With a smooth old fan \(\kappa=1\), \(\lambda_b=1\) for every \(b\). For \(0<t_0<1\), \(\Delta\ge2\). With \(|A|+|B|\le5\), this leaves exactly:
- \((1,4)\) with \(\lambda_a=1\), \(\Delta=3\): \(t_0=1/3\) or \(2/3\), determinant 1 afterward;
- \((1,3)\) with \(\lambda_a=1\), \(\Delta=2\): \(t_0=1/2\), determinant 1 afterward (for every link);
- \((1,4)\) with \(\lambda_a=2\), \(\Delta=2\): \(t_0=1/2\), determinant 2 afterward, with the required all-four relation \(2a=b_1+b_2+b_3+b_4\). Its uniqueness mod 2 follows from determinant 2.

Now suppose \(t_0\in(1/2,1)\) and the old fan satisfies the determinant-one-or-two invariant. Here \(\Delta\ge3\). Check any fixed maximal link.
- If all old cone determinants for that link are 1, the previous smooth arithmetic applies and the only possibility is \((1,4)\), \(t_0=2/3\) and determinant 1 afterward.
- If the link has mixed determinants, \(\kappa=1\). For an omitted \(b\) with determinant 2 its coefficient is even. Reducing the relation modulo 2 gives a nontrivial dependence among the four generators of that old cone. By the invariant it uses **all four** generators. In particular the circuit has size five (no link), all other coefficients are odd, and just one old coefficient is 2. If \(|A|\ge2\), then \(\sum_B\lambda_b\le4\) and \(\sum_A\lambda_a\ge2\), impossible. Thus \((1,4)\) with old weights \(2,1,1,1\); the sole positive odd \(\lambda_a\) permitting \(\Delta\ge3\) is 1. Hence \(\Delta=4\), \(t_0=3/4\), and determinant 1 afterward.
- If all old determinants for that link are 2 and \(\kappa=1\), all the \(B\)-coefficients are even. Reducing mod 2 in the cone omitting one \(b\) shows no other even coefficient is possible, as above. So there is at most one \(b\), already incompatible with \(\Delta\ge3\). If \(\kappa=2\), all \(B\)-coefficients equal 1. The only possibility for \(\Delta\ge3\) is \(a=b_1+\cdots+b_4\); the mod-two all-four relation in a cone omitting \(b_j\), compared to this relation, would give \(b_j=0\pmod{2N}\), contradicting primitivity.

## 3. Simultaneous contractions

We show that the exceptional divisors of the extremal rays vanishing at any given candidate time are pairwise disjoint. Two such divisors intersect only if their rays lie in a common old maximal cone. A wall ***collapsed*** below means the invariant curve for that wall vanishes under the entire contraction face at \(t_0\), not necessarily that its curve generates an extremal ray. This distinction is important.

**No exterior collapsed wall at a full-rank cap.** Consider a \((1,4)\) circuit
\[
 m_a a=\sum_{j=1}^4 m_j b_j,\quad \Delta=\sum_j m_j-m_a.
\]
The four old cones \(K_i=\operatorname{cone}(a,b_j:j\ne i)\) cover the replacement cone and contain the entire star of the interior ray \(a\). Their four vertices in the old polytopal fan coincide at \(x_0\) at \(t_0\). Suppose the exterior adjacent old cone across \(\operatorname{cone}(b_j:j\ne i)\) is generated by \(z,b_j:j\ne i\) and its wall also collapses. The primitive wall relation is
\[
 p a+q z=\sum_{j\ne i}A_j b_j,\quad p,q>0,\quad A_j\in\mathbb Z,\quad A_i=0.
\]
By cofactors \(p+q\le\det(K_i)+\det(\operatorname{cone}(z,b_j:j\ne i))\). The exterior vertex reaches \(x_0\), so \(z\) is tight there. Set \(D=p+q-\sum A_j\). On \(K_i\) the \(z\)-slack is strictly positive before the collapse and zero at the collapse, so \(D>0\), and \(t_0D\in\mathbb Z\). In every listed \((1,4)\) type the reduced denominator of \(t_0\) is precisely \(\Delta\); thus \(D=k\Delta\), \(k\ge1\).

For every \(h\), the old vertex adjacent to \(K_h\) is \(x_0-(t_0-t)\ell_h\), where \(\ell_h\) evaluates to \(1\) on the four generators of \(K_h\). For \(t<t_0\) close enough the \(z\)-facet is not incident to that vertex (old fan simple and \(z\notin K_h\)), so \(\ell_h(z)<1\). The cap relation gives \(\ell_h(b_h)=1-\Delta/m_h\). Apply \(\ell_h\) to the exterior relation to get \(A_h> -k m_h\), or \(A_h\ge1-km_h\). At least one \(A_j\) for \(j\ne i\) is positive: otherwise the exterior relation is a nonzero nonnegative dependence among rays tight at \(x_0\). Increasing all their original supports past \(t_0\) would violate that relation, incompatible with full dimensionality for \(t_0<t<1\). Use that positive \(A_j\) and the lower bounds for the other two, say indices \(s,r\), to find
\[
 p+q-3\ \ge\ k(\Delta-m_s-m_r).
\]
This is impossible in every case: for the smooth cap \(m_j=1,\Delta=3\), the right side is positive while \(p+q\le3\). For the creation of an index-two cap \(m_j=1,\Delta=2\), the right side is zero while \(p+q\le2\) (old fan smooth). For the mixed removal cap \(m_j=2,1,1,1,\Delta=4\), when \(K_i\) is smooth we have \(p+q\le3\) and \(m_s+m_r\le3\); when \(K_i\) is singular it omits the weight-2 ray, so \(m_s+m_r=2\), yielding right side at least 2 and left side at most 1. This proves no exterior old wall collapsed too.

Consequently if another contraction has a distinct center \(a'\) sharing a maximal cone with this cap's center, then \(a'=b_i\) for some \(i\). Take the other contraction's local connected cluster at the shared cone; all its internal old walls collapse, so the cluster must be entirely inside the cap by the no-exterior property. If the other cluster is \((1,4)\), this is impossible as it has 4 old maximal cones, but only 3 of the cap's old cones contain \(b_i\). If it is \((1,3)\), its three old cones must be exactly the three containing \(b_i\), whose common rays are \(a,b_i\). The link is \(a\) and its other circuit rays are the remaining three \(b\)'s, so its relation \(b_i=\sum_{j\ne i}b_j\) contradicts independence. Two distinct extremal rays cannot have the same center as a full-rank cap: the full cap sends its divisor to a point, and every curve in that divisor therefore has numerical class in its extremal ray.

**Two rank-three caps at \(t_0=1/2\).** If their centers are the same ray, both contractions restrict to maps from the same complete exceptional divisor to curves, with general fibers \(\mathbb P^2\). The second contraction is constant on every general fiber of the first, because a morphism from \(\mathbb P^2\) to a projective curve is constant (a nonconstant map would pull back an ample divisor to a nonzero divisor of square zero, which is impossible). A line in a general fiber then has class in both extremal rays, so these rays are the same.

For distinct centers, suppose a shared old maximal cone has independent basis \(\{a,b,c,r\}\), where the first circuit is \(a=b+c+d\) and \(r\) is its link. The second center is \(b,c,\) or \(r\). In that old maximal cone the two visible outer rays of the second circuit are drawn from the other three. If its visible pair meets \(\{b,c\}\), then across the wall omitting the common visible ray both clusters give the same old neighbor. Therefore the missing outer ray of the second circuit equals \(d=a-b-c\), impossible by comparing coordinates in the displayed basis (coefficient \(+1\) at its center, different from \(-1,-1,0\) in \(d\)). If no visible ray is shared, the second center must be \(b\) (or symmetrically \(c\)), its visible pair \(a,r\), and its missing ray \(q=b-a-r\). But \(c+d+r+q=0\), a positive dependence among rays tight at the common \(x_0\). As before this makes a nonempty \(P_t\) for \(t>t_0\) impossible. This excludes shared maximal cones.

It follows that the exceptional divisors \(E_i\) of all distinct extremal rays \(R_i\) in the contraction face are disjoint. Each \(E_i\cdot R_i<0\) and \(E_i\cdot R_j=0\) for \(j\ne i\), as the contracted curves of \(R_j\) lie in \(E_j\). If a nonzero curve class vanishes at \(t_0\), it is a nonnegative sum of the \(R_i\), hence has negative intersection with some \(E_i\). The actual curve lies in that \(E_i\); disjointness then forces its coefficients on every other \(R_j\) to be zero. Thus there are no additional collapsed walls between the local replacements. Equivalently the common face contraction simultaneously carries out the disjoint elementary replacements, and these give the normal fan of \(P_{t_0}\).

## 4. Iteration and limit

The simultaneous replacement fan is simplicial. For every listed type the new determinants are 1, except the single-cone full-rank replacements at \(1/2\), where the determinant is 2 with the all-four mod-two relation. The assertions about smooth types also hold for links, by the same determinant-cofactor argument for each fixed link; the only linked case is at \(1/2\), before any singularity is created. All old cones elsewhere stay unchanged. The support vector of the remaining rays at \(t_0\) lies in the open ample chamber of the new fan, equivalently the actual full-dimensional \(P_{t_0}\) has that normal fan. It stays in that chamber for \(t>t_0\) sufficiently close. The center inequality of every removed ray is redundant there directly by its positive circuit \(\sum m_b/m_a>1\) and its equality at \(t_0\); no outer ray of a removed-center circuit is another removed center, because the two divisors would meet. Earlier redundant rays stay strictly redundant by §1. This justifies iteration on the **actual** \(P_t\), including simultaneous times and after the singular step, not a generic perturbation.

We start in the smooth fan of \(P\). The preceding list and preservation exhaust all possible wall times in \([0,1)\); in particular no new fan change after \(3/4\) and before \(1\). There is no need to classify events at \(t=1\). For \(t<1\) sufficiently close to \(1\), every vertex is affine in \(t\) and is specified by equality of four primitive original facet normals with lattice determinant one or two. Its limit at \(t=1\) is half-integral by Cramer's rule, as the right sides \(b_i+1\) are integers. Finally the nested compact \(P_t\) converge to \(P_1\) in Hausdorff distance, including if \(P_1\) is lower dimensional. Any vertex of \(P_1\) is uniquely exposed by some linear functional, and so is a limit of a sequence of maximizing vertices chosen from finitely many affine branches. This proves all vertices of \(P_1\) half-integral.

## 5. The sharp example

Take \(m\ge4\) integral, with the standard lattice of coordinates \((y_1,y_2,y_3,t)\). Put \(\Delta_3=\operatorname{conv}(0,e_1,e_2,e_3)\), \(a=(1,0,0)\), and
\[
 P_m=\{(y,t): y\ge a,\quad 2t-y_1-y_2-y_3\ge0,\quad 1\le t\le m\}.
\]
Its section at any real \(t\in[1,m]\) is \(a+(2t-1)\Delta_3\). It is the convex hull of those tetrahedra at \(t=1,m\), hence a full-dimensional lattice polytope. All six displayed inequalities are facets. Each vertex is incident to one horizontal facet and three of the four tetrahedron side facets. Their inward normals are \(\pm e_4\) and three of \(e_1,e_2,e_3,(-1,-1,-1,2)\). All normals are primitive, and the four chosen normals give determinant of absolute value 1 by expansion along the horizontal normal (the \(3\times3\) determinant either is that of the identity, or replaces one column by \((-1,-1,-1)\)). Thus \(P_m\) is smooth. The integral point \((2,1,1,3)\) meets all six inequalities strictly when \(m\ge4\).

Shift every primitive facet inequality inward by one unit. Then
\[
 P_m^{(1)}=\{(y,t):y\ge(2,1,1),\quad 2t-\textstyle\sum_i y_i\ge1,\quad2\le t\le m-1\}.
\]
The first two groups force \(t\ge5/2\), and at \(t=5/2\) the section is the single vertex \((2,1,1,5/2)\). Since \(m-1>5/2\), the adjoint is still four-dimensional but is not a lattice polytope. Its integer hull is exactly its intersection with \(t\ge3\): the endpoint sections at \(t=3\) and \(t=m-1\) are integral tetrahedra, and their convex hull is the cut. By primitive facet normalization, the adjoint’s lattice points are exactly the interior lattice points of \(P_m\). Thus this integer hull is also \(P_m^{[1]}=\operatorname{conv}(\mathrm{int}(P_m)\cap\mathbb Z^4)\). If \(m\ge5\), it too is full dimensional. One can take \(m=5\) for a fixed example where both are full-dimensional.

For a second check, write \(\tilde x=(y_1,y_2,y_3,2t-\sum y_i)\); this identifies the lattice with the index-two sublattice of \(\mathbb Z^4\) of even total sum. In these coordinates the inward normals are the four coordinate forms and \(\pm(1/2,1/2,1/2,1/2)\). At \((2,1,1,5/2)\) the \(\tilde x\) coordinates are \((2,1,1,1)\) of odd total. There is no relaxation of the lattice in this description.

### The example has the integer decomposition property

Let \((y,t)\in kP_m\cap\mathbb Z^4\), \(k\) any positive integer. Since \(k\le t\le km\), split \(t\) into integers \(t_j\in[1,m]\) with total \(t\). The three nonnegative integer coordinates of \(y-ka\) have total at most \(2t-k=\sum_j(2t_j-1)\). Distribute these coordinate tokens among \(k\) rows of capacities \(2t_j-1\) in any order, producing nonnegative integer vectors \(r_j\) with totals at most the corresponding capacities and \(\sum_j r_j=y-ka\). Each \((a+r_j,t_j)\in P_m\) is integral and the sum is \((y,t)\). Thus this is a geometric obstruction to the most direct four-dimensional generalization of Curtis–Liu’s method, not a counterexample to IDP.


## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identified the question in the literature, constructed the sharp example, developed and checked the proof, and drafted this note. Alexey Kravatskiy directs the project and curates the results.

## References

1. D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124, American Mathematical Society, 2011. [§§15.3–15.4](https://pi.math.cornell.edu/~tsh/cornell-only/cox-little-schenck-toric.pdf#page=779).
2. S. Di Rocco, C. Haase, B. Nill, and A. Paffenholz, *Polyhedral adjunction theory*, Algebra & Number Theory 7 (2013), 2417–2446. [DOI](https://doi.org/10.2140/ant.2013.7.2417). [Remark 4.6](https://msp.org/ant/2013/7-10/ant-v7-n10-p02-p.pdf#page=25).
3. J. Curtis and G. Liu, *Integer decomposition property of three-dimensional smooth polytopes: a shorter proof*, [arXiv:2610.17270](https://arxiv.org/abs/2610.17270) (2026), Lemma 4.
