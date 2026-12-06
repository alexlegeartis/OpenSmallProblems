# Linear Images of the Nine-Dimensional Borsuk Counterexample

Alexey Kravatskiy · 6 December 2026

## Abstract

The nine-dimensional Borsuk counterexample of OpenAI is the space of real rank-one orthogonal projectors in four variables. We prove that every nonconstant linear image of this set in eight dimensions admits nine pieces of strictly smaller diameter. For maps of rank eight, a diameter-pair locus of dimension at least four forces a scaled orthogonal projection followed by an isometry. We obtain this rigidity from a square factorization on a complex flag variety, and handle lower-dimensional loci by a rotation argument. We also give explicit covers of every orthogonal projection. The general eight-dimensional Borsuk problem remains open.

## The linear-compression theorem

**Theorem.** Work in $V=\operatorname{Sym}_0(\mathbb R^4)$ with the Frobenius inner product, and identify $X$ with the translated projector set $\{uu^\top-I/4:\|u\|=1\}$. Every nonzero real linear map $A:V\to\mathbb R^8$ sends $X$ to a set that can be partitioned into at most nine pieces of strictly smaller diameter. The same holds for nonconstant affine maps.

Let $D=\operatorname{diam} A(X)$ and $Q=A^*A$. Define the quadratic form
$$
 F(M)=\frac{D^2}{2}\|M\|_F^2-\langle M,QM\rangle.
$$
Every nonzero projector secant is a positive scalar multiple of an orthogonal projector secant, as in the final section. Its scalar is at most one, with equality only if its original lines are orthogonal. Thus the original lines of a diameter pair are orthogonal. Taking their bisectors parametrizes orthogonal secants by $M=ab^\top+ba^\top$ with $a,b$ orthonormal. Here $F(M)\ge0$, with equality at diameter pairs.

**Quadratic determination.** A quadratic form on $V$ that vanishes on the orthogonal secants is identically zero. Restrict it to the traceless diagonal matrices in any orthonormal frame. The three vectors $e_i-e_4$, $i=1,2,3$, and their three pairwise differences give six secant values that determine the quadratic form on this three-dimensional diagonal subspace by polarization. Every real symmetric matrix is diagonal in some such frame.

If the ordered diameter-pair locus has semialgebraic dimension at most three, the criterion in the final section proves the theorem. Otherwise, the diameter defect is the square of a bilinear form. We treat its symmetric and skew-symmetric alternatives separately.

### A large zero set forces a square

Consider the complex projective incidence variety
$$
 Y=\{([a],[b])\in\mathbb P^3\times\mathbb P^3:a^\top b=0\}.
$$
Each projection is a projective-plane bundle. In particular $Y$ is smooth and irreducible of complex dimension five; its Picard group is generated freely by $\mathcal O_Y(1,0)$ and $\mathcal O_Y(0,1)$, by the projective-bundle formula [3]. Every effective divisor class $(i,j)$ has $i,j\ge0$, by restricting to a general fibre of each projection. A nonzero effective divisor cannot have class $(0,0)$ because a regular function on a connected projective variety is constant.

The polynomial $f(a,b)=F(ab^\top+ba^\top)$ defines a real section of $\mathcal O_Y(2,2)$, invariant under swapping the factors. It is nonnegative on real flags (normalize $a,b$, then use bihomogeneity). It is nonzero by quadratic determination, since $Q$ is not scalar. Its real zero set has the same dimension as the diameter-pair locus: the bisector correspondence between real flags and orthogonal projective pairs is finite in both directions.

A real zero set of dimension at least four forces an irreducible divisor $Z$ of $f$ with four-dimensional real locus. A divisor not fixed by complex conjugation has real points only in its intersection with its distinct conjugate, of dimension at most three. The singular and pairwise intersection sets likewise have dimension at most three. At a smooth real point of $Z$ off the other components, a real transverse coordinate changes sign across $Z$. Since $f$ is real nonnegative, the multiplicity of $Z$ is even.

The class $(i,j)$ of this divisor is therefore one of $(1,1)$, $(1,0)$, $(0,1)$. In the first case twice $Z$ exhausts the divisor class $(2,2)$. In the other two cases swapping factors gives a distinct divisor of the opposite class and the same multiplicity; twice each exhausts it. Thus the divisor of $f$ is twice a real effective divisor of class $(1,1)$. Choose a defining section $s$ of $\mathcal O_Y(1,1)$. Conjugation changes $s$ only by a unit-modulus scalar, which can be absorbed to make $s$ real. Then $f/s^2$ is a constant, positive by evaluation at a real flag off its zero set. Absorb its square root into $s$.

Every section of $\mathcal O_Y(1,1)$ is represented by a bilinear form, uniquely modulo $a^\top b$; this follows from the restriction sequence for the incidence divisor and the vanishing of $H^1(\mathbb P^3\times\mathbb P^3,\mathcal O)$. Swapping factors sends $s$ to $\pm s$, since it preserves $s^2$ and $Y$ is irreducible. Averaging the real bilinear representative with its transpose, with the corresponding sign, gives either a symmetric matrix or a skew-symmetric one.

### Apply the rank condition

For a symmetric representative $C$, the section is $a^\top Cb=\langle C,ab^\top+ba^\top\rangle/2$. By quadratic determination, $F=L^2$ on $V$ for a real linear functional $L$. Consequently $Q=(D^2/2)I-L^*L$. Positive semidefiniteness and rank eight force the kernel to be the Riesz direction of $L$, with all eight other eigenvalues equal to $D^2/2$. This gives the desired scaled orthogonal projection.

For a real skew-symmetric representative $J$, direct multiplication gives
$$
 \operatorname{tr}(MJMJ)=2(a^\top Jb)^2 \quad\text{for }M=ab^\top+ba^\top.
$$
Quadratic determination now gives $Q=(D^2/2)I-T/2$, where $T(M)=P_0(JMJ)$ and $P_0$ is the orthogonal projection of symmetric matrices onto $V$. Put $\alpha=\|J\|_{\mathrm{op}}>0$. Then $\|T\|_{\mathrm{op}}\le\alpha^2$ in the Frobenius metric. On a real skew block of $J$ with singular value $\alpha$, every traceless symmetric matrix confined to the block satisfies $JMJ=\alpha^2 M$. This gives a two-dimensional eigenspace at the largest eigenvalue of $T$. Since $Q$ is positive semidefinite with a nonzero kernel, it must have $D^2=\alpha^2$ and nullity at least two, a contradiction.



The diameter graph in the remaining skew case has a simple nine-cover. For orthogonal unit representatives $u,v$ and the bisectors $a=(u+v)/\sqrt2$, $b=(u-v)/\sqrt2$, skew-symmetry gives $a^\top Jb=-u^\top Jv$. Thus diameter pairs satisfy both $u\cdot v=0$ and $u^\top Jv=0$. Choose orthonormal coordinates in which $J=\operatorname{diag}(\alpha J_2,\beta J_2)$, where $J_2$ is the standard planar skew matrix and $\alpha\ge\beta\ge0$. Use complex coordinates on each real two-plane and write
$$
 u=(\sqrt t\,e^{ia},\sqrt{1-t}\,e^{ib}),\qquad
 v=(\sqrt {t'}\,e^{ia'},\sqrt{1-t'}\,e^{ib'}).
$$
Set $r=\sqrt{tt'}$, $s=\sqrt{(1-t)(1-t')}$ and $k=\beta/\alpha$. With $\Delta a=a-a'$ and $\Delta b=b-b'$, the two conditions say
$$
 r\cos\Delta a=-s\cos\Delta b,\qquad
 r\sin\Delta a=-ks\sin\Delta b.
$$
Where both weights are positive, this implies $r\le s$ and
$$
 \cos(\Delta a-\Delta b)
 =-\frac{s}{r}\bigl(\cos^2\Delta b+k\sin^2\Delta b\bigr)\le0.
$$
Cover the middle band $1/4\le t\le3/4$ by five closed arcs of length $2\pi/5$ in the relative phase $a-b$. This phase is well-defined projectively and any two points in one arc have positive cosine of the phase difference. The upper band $t\ge3/4$ takes one colour, since $r>s$ there (including the pure upper plane, where the two equations with $s=0$ are impossible). In the lower band $t\le1/4$, use three closed arcs of length $\pi/3$ for the projective phase $b\bmod\pi$. In one arc $|\cos\Delta b|\ge1/2$, whereas $r/s\le1/3$, so the cosine equation is impossible, including at the pure lower plane. All nine sets are compact and cover $X$. This finishes the skew case without a rank-eight assumption.

This proves the linear-compression theorem once the orthogonal covers below and the low-dimensional criterion have been established. It does not settle Borsuk’s assertion for arbitrary eight-dimensional sets or for arbitrary subsets of the projector set with their own diameters.


## Orthogonal projections

Let $X=\{uu^\top:u\in\mathbb R^4,\ \|u\|=1\}$, with the Frobenius metric in the nine-dimensional affine space of symmetric trace-one matrices. This is the projector model of $\mathbb{RP}^3$ used in the counterexample of OpenAI [1]. Let $H$ be a traceless symmetric matrix of Frobenius norm one, and let $\pi_H$ project orthogonally along $H$. Then $\pi_H X$ admits a cover by nine sets of diameter strictly less than its diameter. In particular it admits a partition into at most nine such sets.

Indeed, letting $q(u)=u^\top Hu$, the projected squared distance is
$$
 \|\pi_H(uu^\top-vv^\top)\|_F^2
   =2-2(u\cdot v)^2-(q(u)-q(v))^2.
$$
It equals two exactly when $u\perp v$ and $q(u)=q(v)$; these conditions hold for the two bisectors of any orthogonal pair of eigenvectors, so the projected diameter is $\sqrt2$. It suffices to cover $X$ by nine compact sets with no such pair in one set. Overlaps can then be removed in order. The construction in these sections is for orthogonal projection; see [2] for the general eight-dimensional problem.

Diagonalize $H$, order its eigenvalues $\lambda_1\ge\lambda_2\ge\lambda_3\ge\lambda_4$, and write $a=\lambda_1-\lambda_2$, $b=\lambda_3-\lambda_4$, $m=\lambda_2-\lambda_3$, $P=\lambda_1+\lambda_2$. The next five sections treat $m>0$ and $m=0$ with $a,b>0$. The triple-eigenvalue case is treated separately.

## Nine baseline colours

Use upper and lower eigenplanes, with coordinates $[(\sqrt t\,u_\alpha,\sqrt{1-t}\,v_\beta)]$, $0\le t\le1$. Angles $\alpha$,$\beta$ below are in units $\pi$/3, and the same projective point is represented after translating either coordinate by 6 or both by 3. Use as centres all pairs of integers of the same parity, plus one adjustable common translation of each angle coordinate independently; mod this angular lattice there are nine. For each centre c choose its closed top box A (angular half-widths 1/2,1 for $t\ge T$), bottom box B (1,1/2 for $t\le1-T$), and middle diamond M ($|\alpha-\alpha_c|+|\beta-\beta_c|\le1$ for $1-T\le t\le T$), with $1/2<T<2/3$ fixed later. The three types separately cover their levels: nearest column plus nearest parity row, vice versa, or nearest coordinates $(\alpha+\beta)/2,(\alpha-\beta)/2$ in a square integer grid.

Use legitimate oriented lifts in the same representative patch, denoting $\rho=\sqrt{tt'}/(\sqrt{tt'}+\sqrt{(1-t)(1-t')})$ when denominator positive. Dot up to the positive denominator is $\rho\cos(\pi\Delta\alpha/3)+(1-\rho)\cos(\pi\Delta\beta/3)$. Top/top and bottom/bottom strictly positive: one cosine at least 1/2 and the other at least $-1/2$, with greater weight on the positive one. Middle/middle, using $\Delta\theta=(\Delta\alpha+\Delta\beta)\pi/6$ and $\Delta\varphi=(\Delta\alpha-\Delta\beta)\pi/6$, is bounded below by $(1-3|1-2\rho|)/4>0$ because $|\Delta\theta|,|\Delta\varphi|\le\pi/3$ and $1/3<\rho<2/3$. For top vs middle, $\rho\ge1/2$ (compare products of odds). If middle offsets have absolute values $A',B'$, where $A'+B'\le1$, then gaps are at most $1/2+A'$ and $1+B'$. If the second gap exceeds 3/2, then the first is less than one and its cosine strictly exceeds 1/2 whereas the second cosine is at least $-1/2$. If the second gap does not exceed 3/2, cosines are nonnegative, cannot both vanish, and the dot is positive except when $t=1$ and $\Delta\alpha$ has absolute value 3/2. This limiting orthogonal pair requires the top angle to be at its boundary and the middle point at its opposite $\alpha$-extreme corner. Reverse roles for bottom vs middle. Top vs bottom, with both points nonpure ($t<1$, $t'>0$), has positive weights and both cosines nonnegative; orthogonality thus requires both angular gaps equal $3/2$ in absolute value, i.e. opposite rectangular double corners. Pure top vs nonpure bottom requires upper-plane orthogonality, which forces the pure top angle to be its box boundary. Pure bottom vs nonpure top similarly requires a lower box boundary. Pure top vs pure bottom always orthogonal.

Choose common $\alpha$ phase so all top $\alpha$-boundary expectations are at least $P/2-a/4=\lambda_2+a/4$; choose $\beta$ phase so all bottom $\beta$-boundary expectations at most $-P/2+b/4=\lambda_3-b/4$. The boundary angles in either coordinate give three equally spaced doubled angles; shift one to the upper block maximum for $\alpha$ or lower block minimum for $\beta$. In both of the claimed spectral regimes, these boundary expectation bounds strictly separate above the entire lower-plane q interval and below the entire upper-plane q interval, respectively.

## Moving compact sets between colours

All marks below are specified using closed compact parameter subsets (and their images in X). Say marks in an original colour C_i are to be shifted to colour j, where they have no diameter partners in that colour's current baseline. For each j, assume any marks assigned to j have no diameter pairs amongst themselves. Compactness and continuity then yield a small common positive radius $\eta$ in any fixed metric on X such that the closed $\eta$-neighbourhood of the marks assigned to j has no diameter partners in the current baseline of j or in itself. Remove the open $\eta$-neighbourhood of each danger mark set from its old baseline of the stated type only; add its closed $\eta$-neighbourhood to its assigned colour. Union is preserved, sets stay compact, and any newly added set is safe there. This is simultaneous, so receipt of two marks at the same seam or two removals on overlapping colours is permitted. For any stage only finitely many compact mark sets and destinations occur. Distances within X, not within the angle parameter product, are used for neighbourhoods, so both pure degeneracies are included.

## Step 1: the pure-middle seams

For each colour, mark the middle endpoints of its actual top vs middle diameter pairs. They necessarily lie at an $\alpha$-extreme corner and satisfy q at least the top boundary lower bound (this last restriction is only for marks, not all middle points of the corner). Put each such mark in either of the two middle diamonds with centre shifted toward the corner by $(\pm1,\pm1)$. The mark is now a $\beta$-extreme corner, so its $\alpha$-offset 0 rules out the pure top clash in the destination; any pure bottom clash violates its strict q separation from the entire lower-plane spectrum. Other same-colour pairs with the mark are already known positive. Symmetrically mark the middle endpoints of actual bottom vs middle diameter pairs, and move them into neighbouring middle diamonds where they are $\alpha$ extremes; their q is strictly below the entire upper-plane spectrum. All sets of marks are compact projections of closed pair sets, and received marks belong to the baseline M of their destination, where no pairs have diameter. Apply the transfer. Henceforth the modified M of every colour is safe against all of its original A and B.

## Step 2: pure points across A and B

If $m>0$, pure top certainly cannot share a diameter pair with pure bottom. For a pure top boundary point with upper expectation $D\ge P/2-a/4$, any orthogonal B point has $q\le (1-T)(P-D)+T\lambda_3$, as its upper block direction is perpendicular to the pure top and every upper expectation is at least $\lambda_3$. At $T=2/3$, D minus this expression is at least $2m/3$ (since $4D-P-2\lambda_3\ge2m$). The lower argument is symmetric. Thus all pure A/B pairs are safe for one common $T<2/3$ sufficiently close to 2/3.

If $m=0$ and $a,b>0$, put $s=\lambda_2=\lambda_3$. At $T=2/3$ the same expression is at most $D$ but equality requires the B lower direction to be the $\lambda_3$ eigenline and $t'=1/3$ (and D minimal); pure top boundary D>s cannot clash with pure bottom. For each of the finitely many pure top boundary lines, select a top box containing it whose bottom rectangle’s angular interval in $\beta$ avoids the $\lambda_3$ eigenline. Such a choice exists: fix an available $\alpha$ column, then three parity-row centres are separated by 2 modulo 6; their B intervals have half-width 1/2 and cannot all meet this line (at most two can meet either of its representatives). Hence the bound is strict for all B in that chosen colour at $T=2/3$ and for T slightly below. For pure bottom boundary points choose a colour whose A interval in $\alpha$ avoids the $\lambda_2$ eigenline, symmetrically. The only possible pure/pure diameter pair anywhere is the $\lambda_2$ upper eigenline paired with the $\lambda_3$ lower eigenline. Neither is at the corresponding pure box boundary because the boundary expectation bounds are strict against s. For the upper line choose a colour whose bottom rectangle’s angular interval avoids the lower line, and vice versa. In those destinations there are no B/A conflicts with their opposite nonpure slabs because their own pure angle is interior. The two destinations cannot coincide, by these choices. These are finitely many marks, one can take the same $T<2/3$ as close as needed for all after testing the stated spectral conditions. Perform step 1 with that T first. Each pure mark already belongs to the original A or B of its chosen destination (so is safe against modified M), and is safe against all original A and B of that destination. Remove these pure marks with small open neighbourhoods from ALL their originating A/B labels of the same type, and put the closed neighbourhoods back in their chosen top/bottom destinations. (It is harmless to remove and re-add in the chosen label.) Every original pure diameter pair was killed; new points are safe by the compact transfer. The resulting union is compact and covered.

## Step 3: remaining double corners

In each colour, any residual A/B diameter pair lies between previously unremoved baseline A and B points; additions are already safe. Both points are nonpure (including for $m>0$ by Step 2), and their angles are opposed box double corners. The actual residual closed bad-pair set is compact and avoids pure points. For each of the four possible top double corners in each baseline A, take the resulting compact set of top bad endpoints. For the corner with $\alpha$ offset $\pm1/2$ and $\beta$ offset $\pm1$, send the mark to the top box with centre shifted by the same signs $(\pm1,\pm1)$. It still belongs to original A there, but now has $\beta$ offset zero, making its cosine against a B point strictly positive in that block, since B has $\beta$ half-width 1/2 and $t<1$; the upper block cosine is nonnegative. It has no partner in the original B of that destination, even if the B point is pure. It is also safe against A and modified M there. Any addenda from Step 2 are safe with it because it is in baseline A of the destination. All marks going to one destination are in that baseline A, hence mutually safe. Transfer once more. This yields nine compact sets with no diameter pair, proving the claimed theorem.

## The triple-eigenvalue case

Here write $q=c+dt$, $d\ne0$, with t the squared coordinate of the simple eigenline, and write projective points as $[(\sqrt t,\sqrt{1-t}\,w)]$, $w\in S^2$. For t>0 this fixes the sign; on t=0 w and -w are the same point. Diameter pairs require the same t and orthogonality. Construct the following nine closed spherical cells C, then take the projective image of every $[0,1]\times C$. These images are the nine baseline projective colours.

Choose the latitude $\ell\in(0,\pi/2)$ with $\sin^2\ell=2/5$, and longitude angle $\theta=\pi/8=22.5^\circ$. Use three north and three south pentagons whose central longitudes are $0^\circ,120^\circ,240^\circ$. Their five vertices, written in cyclic order for the north pentagon, are the north pole; latitude $\ell$ at longitude $c-60^\circ$; two equator points at $c-\theta$ and $c+\theta$; latitude $\ell$ at $c+60^\circ$. Reflect for the south pentagon. Use three lateral quadrilaterals centred at $d=60^\circ,180^\circ,300^\circ$, with vertices at latitude $\pm\ell$ and longitude d, plus equatorial endpoints at longitudes $d\pm(60^\circ-\theta)$. Define each cell as the unit-normalized nonnegative cone of its listed vertices.

Coverage is exact. For each northern 120° sector, the polar pentagon covers all latitudes above its lower polygonal chain, formed by the three short geodesic edges from its upper-left vertex via the two equatorial vertices to its upper-right vertex. Along each edge the longitude runs monotonically from one endpoint to the other: a nonnegative combination of two horizontal projections whose angle is less than $\pi$ attains each intermediate longitude once, up to scale. A point above this lower chain with the same longitude is a normalized nonnegative mixture of the chain point and the pole, so it belongs to the pentagon. The lower chain has latitude zero on |longitude-c| at most $\theta$. Over every remaining longitude interval between neighbouring such equatorial arcs, its upper and lower chain bounds are precisely the geodesic edges from one equatorial endpoint to the lateral upper/lower vertices and then the other endpoint. At each longitude every point between these upper and lower chain positions is a nonnegative mixture of the two chain points (their horizontal projections point the same way), hence lies in the lateral quadrilateral. This proves coverage; no topological or numerical tiling claim is needed.

Within each polar pentagon, all vertex pair dot products are strictly positive except pole-equator, which are zero. Specifically the two latitude-$\ell$ vertices have dot $(2/5)+(3/5)\cos(120^\circ)=1/10$; the largest longitude difference of a latitude-$\ell$ vertex and equatorial vertex is $60^\circ+22.5^\circ<90^\circ$; the equatorial endpoints differ by 45°. In each lateral quadrilateral all vertex dot products are positive: the latitude-opposite pair has dot $1-2(2/5)=1/5$, each latitude/equator pair differs in longitude by 37.5°, and the equatorial pair differs by 75°. Bilinearity and nonnegative combination prove the full-cell orientations are nonnegative, with equality only between the pole and the closed equatorial arc of a polar cell. Thus within a baseline projective colour, t>0 gives a strictly positive dot between equal-t oriented vectors; all diameter pairs occur at t=0, between the same projective pole p and a polar cell's equatorial arc.

Select the northern pentagon at centre 0°. Its t=0 projective equatorial arc E also belongs to the lateral colour with centre 180°, because its opposite oriented equatorial arc of half-width 22.5° lies inside that lateral cell's equatorial arc of half-width 37.5°. The lateral colour has no diameter pair, including against E from within the same colour. Remove an open neighbourhood of E from the selected north colour and add its closed neighbourhood to the lateral colour; compactness preserves safety in the receiver and coverage. The selected north colour is henceforth compact, contains p (choose the neighbourhood small), and has no diameter pair at all. In particular p has no diameter partners there. Now take a sufficiently small closed neighbourhood of p and add it to the selected north colour, keeping it safe by compactness, while removing the corresponding open neighbourhood of p from all eight other colours. Existing lateral additions are merely restricted; all eight other colours now lack p and any diameter pair. This works even at intersecting seam neighbourhoods because the two operations are sequential and each one individually preserves coverage. All nine final colours are compact.



## A criterion for other linear images

There is also a simple sufficient condition for a general linear image of $X$. If its ordered diameter-pair locus has real semialgebraic dimension at most three, it has a strict nine-cover. To see why its diameter pairs are orthogonal, any nonzero secant $uu^\top-vv^\top$ has eigenvalues $\pm\sqrt{1-(u\cdot v)^2}$ on its two-dimensional range. It is a nonnegative scalar multiple of an orthogonal secant; if the scalar is less than one, a nonzero image of that secant cannot achieve the diameter.

In a fixed orthonormal frame take the eight projective closed coordinate orthants and the set
$$
 C=\mathbb P(\langle e_1,e_2\rangle)\ \cup\
   \mathbb P(\langle e_1,e_3\rangle)\ \cup\
   \mathbb P(\langle e_1,e_4\rangle).
$$
An orthogonal pair in one orthant has disjoint coordinate supports and at least one endpoint in $C$: one endpoint is an axis, or the two supports form a $2+2$ split. The locus of orthogonal pairs within $C$ has dimension at most one. For a common plane this is the orthogonal basis relation of a two-plane. For different planes the dot product is the product of the two first coordinates; one endpoint is then a fixed axis, leaving the other at most one-dimensional.

The rotation group $\mathrm{SO}(4)$ acts transitively on ordered orthogonal projective pairs, a five-dimensional space, with one-dimensional stabilizers. The rotations taking some orthogonal pair of $C$ to a diameter pair form a semialgebraic set of dimension at most $1+3+1=5<6$. Choose a rotation outside that set. The rotated $C$ is compact and has no diameter pair, and still meets one endpoint of every orthogonal pair in each rotated orthant. Give a sufficiently small closed neighbourhood of the rotated $C$ its own colour and delete the corresponding open neighbourhood from the eight rotated orthants. By compactness, the ninth colour has strict diameter and the other eight do too. This criterion does not classify the possible higher-dimensional diameter loci of oblique projections.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. OpenAI, *A nine-dimensional counterexample to Borsuk’s covering assertion* (23 September 2026). [Preprint](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-nine-dimensional-counterexample-to-Borsuks-covering-assertion-September-23-2026/paper.pdf).
2. A. Tolmachev, *Novel upper bounds for Borsuk numbers from contact points and spherical partitions*, arXiv:2611.16775 (November 2026). [Preprint](https://arxiv.org/abs/2611.16775).
3. R. Hartshorne, *Algebraic Geometry*, Springer, 1977, Chapter II, Exercise 7.9 (Picard group of a projective bundle).
