# A smooth four-dimensional lattice polytope with nonintegral first adjoint

Alexey Kravatskiy  
7 December 2026

## Question?

Sandra Di Rocco, Christian Haase, Benjamin Nill, and Andreas Paffenholz, [Polyhedral adjunction theory](https://doi.org/10.2140/ant.2013.7.2417), Algebra & Number Theory 7 (2013), 2417–2446, [Remark 4.6, p. 2439](https://msp.org/ant/2013/7-10/ant-v7-n10-p02-p.pdf#page=25), originally [arXiv:1105.2415](https://arxiv.org/abs/1105.2415) (2011), asks whether the first adjoint \(P^{(1)}\) of a smooth four-dimensional lattice polytope with interior lattice points must be a lattice polytope, and anticipates a negative answer. For an irredundant primitive integral inward description \(\langle u_i,x\rangle\ge b_i\), the \(t\)-adjoint uses \(\langle u_i,x\rangle\ge b_i+t\) for all \(i\). We use exactly this normalization.

## Answer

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

## The original family nevertheless has IDP

Let \((y,t)\in kP_m\cap\mathbb Z^4\), \(k\) any positive integer. Since \(k\le t\le km\), split \(t\) into integers \(t_j\in[1,m]\) with total \(t\). The three nonnegative integer coordinates of \(y-ka\) have total at most \(2t-k=\sum_j(2t_j-1)\). Distribute these coordinate tokens among \(k\) rows of capacities \(2t_j-1\) in any order, producing nonnegative integer vectors \(r_j\) with totals at most the corresponding capacities and \(\sum_j r_j=y-ka\). Each \((a+r_j,t_j)\in P_m\) is integral and the sum is \((y,t)\). Thus this is a geometric obstruction to the most direct four-dimensional generalization of Curtis–Liu’s method, not a counterexample to IDP.

## Scope

[Curtis and Liu (2026), Lemma 4](https://arxiv.org/html/2610.17270v1) prove the integrality step under their three-dimensional hypotheses. The example rules out the direct extension of that step to dimension four.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identified the question in the literature, constructed the counterexample, checked the argument, and drafted this note. Alexey Kravatskiy directs the project and curates the results.

## References

1. S. Di Rocco, C. Haase, B. Nill, and A. Paffenholz, *Polyhedral adjunction theory*, Algebra & Number Theory 7 (2013), 2417–2446. [DOI](https://doi.org/10.2140/ant.2013.7.2417). [arXiv:1105.2415](https://arxiv.org/abs/1105.2415) (2011).
2. J. Curtis and G. Liu, *Integer decomposition property of three-dimensional smooth polytopes: a shorter proof*, [arXiv:2610.17270](https://arxiv.org/abs/2610.17270) (2026).
