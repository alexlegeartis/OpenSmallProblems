# A Contact–Chord Bound for the Three-Dimensional Pál Problem

Alexey Kravatskiy  
8 December 2026

## Abstract

For every convex body of minimum width $w$ in Euclidean three-space, we prove the volume bound $59w^3/(150\sqrt{3})=0.227091\ldots\,w^3$. The bound improves Bezdek's explicit $2w^3/9$ by $2.19\%$. The proof uses four supporting planes at an inball and six points supplied by three unit chords. A finite rational interval certificate handles the remaining three parameters. The optimal constant is still unknown.

## 1. Inball contacts

Normalize $w=1$ and center a largest inscribed ball at the origin, with radius $r$. The active outer normals, at which the support function equals $r$, have the origin in their convex hull. Otherwise, strict separation lets us move the center slightly away from all active planes, and compactness gives room to increase the radius. A minimal balanced family has at most four normals $u_i$, with positive weights $\lambda_i$ summing to one and $\sum_i\lambda_i u_i=0$. Write $v_i=\lambda_i u_i$. For $x\in K$, the other supports give $-v_i\cdot x\le (1-\lambda_i)r$. Thus $1\le \mathrm{width}_K(u_i)\le r/\lambda_i$ and $\lambda_i\le r$.

Cauchy's projection formula and Pál's sharp planar inequality [1] give surface area at least $4/\sqrt{3}$, since every planar projection still has minimum width at least one. The inball volume formula $\mathrm{vol}(K)\ge r S(K)/3$ gives
$$
\mathrm{vol}(K)\ge \frac{4r}{3\sqrt{3}}.
$$
These are the ingredients of Bezdek's bound [4]. This proves the stated estimate whenever $r\ge R:=59/200$.

Suppose now that $r\le R<1/3$. There are exactly four normals. They are affinely independent by minimality and span three-space. Their supporting half-spaces define a circumscribed tetrahedron $T$, with barycentric coordinates $y_i(x)=\lambda_i-v_i\cdot x/r$. Set $s_1=v_1+v_2$, $s_2=v_1+v_3$, and $s_3=v_1+v_4$. Each is nonzero. The two supporting blocks in each partition give width at most $r$ for the unnormalized functional $s_j\cdot x$. Since the width is at least $|s_j|$, it follows that $|s_j|\le r$. Expansion gives $\sum_j |s_j|^2=\sum_i\lambda_i^2$, and therefore
$$
r\ge r_0:=\frac{1}{2\sqrt{3}},\qquad
\sum_i(\lambda_i-1/4)^2\le 3r^2-\frac14. \tag{1}
$$
The affine coordinates $(y_1+y_2-1/2,y_1+y_3-1/2,y_1+y_4-1/2)$ send $T$ to the parity tetrahedron of volume $1/3$ in $[-1/2,1/2]^3$. Their linear part has rows $-s_j/r$. For the Gram matrix $G=(s_i\cdot s_j/r^2)_{ij}$ and $D=\sqrt{\det G}>0$, we thus have $\mathrm{vol}(T)=1/(3D)$.

## 2. Edge points from chords

The difference body $K-K$ contains the unit ball, since its support function is the width of $K$. Choose actual endpoints in $K$ with unit difference in each direction $s_j/|s_j|$. Write $L_j=|s_j|/r$ and $m_j=1-L_j$. In the partition $ij\mid kh$ corresponding to this direction, reverse the endpoints if necessary so that the barycentric difference has positive coordinates on $\{i,j\}$ and negative coordinates on $\{k,h\}$. For instance if the partition vector is $s=v_i+v_j$, the positive part at $i$ is
$$
\frac{|s|^2+\lambda_i^2-\lambda_j^2}{2r|s|}.
$$
The three analogous formulas, with the order reversed on the opposite edge, have the same sign property: by (1),
$$
|s_j|^2\ge \frac14-2R^2>R^2-(157/1000)^2,\qquad \lambda_i>157/1000.
$$
The second bound uses $(\lambda_i-1/4)^2\le \frac34(3R^2-\frac14)$. The positive and negative parts each have mass $L_j$, so the two endpoints have barycentric coordinates $d_++m_jq$ and $(-d)_++m_jq$ for a common simplex point $q$.

Delete the off-edge coordinates of each endpoint and renormalize on its distinguished edge of $T$. This gives one point $p_{ij}$ in the interior of each of the six edges. The two opposed endpoints' off-edge masses sum to $m_j$. Write $p_{ij}=(1-b_{ij})t_i+b_{ij}t_j$, where the $t_i$ are the vertices of $T$. If the initial coordinate at $j$ is $z$, then the normalized coordinate at $j$ is $(z+m q_j)/(L+m(q_i+q_j))$, at most $z+m$ by putting the entire extra mass on $j$. Hence, for the relevant $L,m,s$,
$$
0<b_{ij}<1,\qquad
b_{ij}\le \frac{1+m}{2}+\frac{(\lambda_j^2-\lambda_i^2)_+}{2r|s|}. \tag{2}
$$

## 3. Paying for the edge replacements

For any full-dimensional polytope $Q\subseteq T$, adjoining a point adds one pyramid for each visible facet. If a point is moved by $e d$ with $d\in T-T$, the increase in the enlarged hull volume is at most $(e/3)|d|$ times the area of the orthogonal projection of $Q$ normal to $d$, by the visible-facet height formula and Cauchy's formula. The projection area is at most that of $T$. The function $d\mapsto |d|\,\mathrm{area}(\mathrm{proj}_{d^\perp}T)$ is convex: it is the sum of positive parts of linear facet terms. On $T-T$ its maximum is bounded by its maximum on vertex differences. For each nonzero vertex difference it equals $3\,\mathrm{vol}(T)$, by projecting along that edge and using the determinant formula. Thus the replacement costs at most $e\,\mathrm{vol}(T)$.

For each $i$, choose $a_i\in K$ minimizing $u_i\cdot x$. The width implies $1-y_i(a_i)\le\epsilon_i:=1-\lambda_i/r$. Retain those four points and a fixed small nondegenerate tetrahedron inside $K$ while replacing the six actual endpoints by the $p_{ij}$. Each displacement is $e(p_{ij}-z)$ with $z\in T$ and $e$ the deleted mass. Therefore the total debit is at most $\mathrm{vol}(T)\sum_j m_j$.

The six edge points cut off four corners, each a tetrahedron. Corner $i$ is given by $H_i(y):=\sum_{j\ne i}y_j/b_{ij}\le1$, with volume $\mathrm{vol}(T)\prod_{j\ne i}b_{ij}$. Distinct corners meet only at their shared edge mark: if $s=\sum_{k\notin\{i,j\}}y_k>0$, their conditions imply $y_j<b_{ij}(1-s)$ and $y_i<b_{ji}(1-s)$, contradicting $b_{ij}+b_{ji}=1$. The central polytope is the hull of the six edge marks. Indeed a new vertex in the interior of $T$ would require three cuts, and one inside an original facet would require two; neither can occur. The only surviving vertices on the original edges are the marks.

The point $a_i$ recovers a fraction $(1-H_i(a_i))_+$ of corner $i$ via the pyramid over its cut facet. The lost fraction times the corner volume is at most $\epsilon_i\,\mathrm{vol}(T)$ times the product of its two largest $b_{ij}$. Adding the central region and paying the replacement debit proves
$$
\mathrm{vol}(K)\ge
\frac{1-\sum_j m_j-\sum_i\epsilon_i\max_{j\ne i}\prod_{k\notin\{i,j\}}b_{ik}}{3D}. \tag{3}
$$

## 4. Rational certificate

The bound can be checked using only the sorted weights $\lambda_i\in[0.157,R]$ with $\sum_i\lambda_i=1$ and $U:=\sum_i\lambda_i^2\le3R^2$. Put $\eta=U/R^2-2$. Every $L_j^2$ is in $[\eta,1]$, with $L_j>\ell:=0.9342$. This follows from $\sum_j L_j^2=U/r^2$ and (1). The same estimates give $2r|s_j|>C:=0.1591$ by squaring. Define
$$
M=\frac{3-U/R^2}{1+\ell},\qquad
B_{ij}=\frac{1+M}{2}+\frac{(\lambda_j^2-\lambda_i^2)_+}{C}.
$$
Then $\sum_j m_j\le M$ and (2) gives $b_{ij}\le B_{ij}$. Let $F$ be the sum in (3) with $\epsilon_i$ replaced by $1-\lambda_i/R$ and each $b_{ij}$ by $B_{ij}$. For fixed $i$ the two largest $B_{ij}$ come from the two largest $\lambda_j$ other than $\lambda_i$.

Let $p_1,p_2,p_3$ be the complementary-pair differences of the four squares $\lambda_i^2$, one per partition with either sign. The off-diagonal entries of $G$ are the corresponding differences divided by $2r^2$, up to signs and order, by expanding the norms of $v_i=(\pm s_1\pm s_2\pm s_3)/2$. The Gram determinant formula, $\eta\le G_{ii}\le1$, and $r\ge r_0$ show that
$$
D^2\le J:=\min\!\left(1,1-\frac{\eta\sum_i p_i^2}{4R^4}+432|p_1p_2p_3|\right).
$$
Here the cap by one is Hadamard's inequality. It suffices for (3) that $1-M-F>0$ and $(1-M-F)^2>16R^2J/3$.

The companion verifier uses integer arithmetic to enclose the four weights, deriving the fourth interval from the sum constraint. For each box it tightens by sorting, bounds $U$ below by $1/4+\sum_i\min(\lambda_i-1/4)^2$, bounds the positive products in $F$ above, and encloses the differences of squares. Infeasible boxes and boxes certifying the two rational inequalities are closed; any other box is bisected in a longest coordinate, with both children containing the midpoint. The complete replay tests 26,775 boxes (1,182 excluded and 12,206 certified leaves), reaching depth 23. Every comparison is exact, not a sampling test.

## 5. The sharp-inradius stratum and an analytic bound

If $r=r_0$, (1) forces all $\lambda_i=1/4$, all $|s_j|=r_0$, and $G=I$. The chord endpoints are exactly the six edge midpoints. Then (3) gives $\mathrm{vol}(K)\ge\sqrt{3}/6$. No attainment is asserted.

A shorter global argument gives a weaker improvement without any computation. For a longest chord of length $d$, the lengths of parallel fibers are concave on the perpendicular projection. Thus the fiber superlevel area at height $t$ is at least $(1-t/d)^2$ times the projection area. Integrating and using [1] gives $\mathrm{vol}(K)\ge d/(3\sqrt{3})$. If $R_c$ is the circumradius, every support value about the circumcenter is at least $1-R_c$, because its opposite support is at most $R_c$. Hence $r+R_c\ge1$. Jung's theorem [2] gives $R_c\le\sqrt{3/8}\,d$. Combining with $\mathrm{vol}(K)\ge4r/(3\sqrt{3})$ yields
$$
\mathrm{vol}(K)\ge\frac{4}{3\sqrt{3}(1+\sqrt{6})}=0.22316\ldots>2/9.
$$
The stronger certified bound in the abstract holds in the same unrestricted class of bodies of prescribed minimum width. This is distinct from the constant-width problem. The exact minimum remains open [5,6].

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI's Dot identified the problem, developed and independently checked the contact-chord estimate and its exact certificate, and drafted the note. Alexey Kravatskiy directs the project and curates the results.

## References

1. J. Pál. [Ein Minimumproblem für Ovale](https://doi.org/10.1007/BF01458387). *Mathematische Annalen* **83** (1921), 311–319.
2. H. W. E. Jung. Über die kleinste Kugel, die eine räumliche Figur einschliesst. *Journal für die reine und angewandte Mathematik* **123** (1901), 241–257.
3. W. J. Firey. [Lower bounds for volumes of convex bodies](https://doi.org/10.1007/BF01220001). *Archiv der Mathematik* **16** (1965), 69–74.
4. K. Bezdek. [Tarski's plank problem revisited](https://arxiv.org/abs/0903.4637). In *Geometry: Intuitive, Discrete, and Convex* (2013), 45–64, Theorem 6.2 and Remark 6.3.
5. H. T. Croft, K. J. Falconer, and R. K. Guy. *Unsolved Problems in Geometry*. Springer, 1991, Problem A18.
6. J. Dibble and J. A. Hoisington. [Area and antipodal distance in convex hypersurfaces](https://arxiv.org/abs/2604.02667v3). arXiv:2604.02667v3, 27 October 2026, Remark 3.7.
