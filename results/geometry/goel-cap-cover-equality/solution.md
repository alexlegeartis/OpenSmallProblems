# Equality in the sharp spherical cap-covering bound

**Alexey Kravatskiy · 7 December 2026**

## Question

Which covers of a spherical cap attain equality in Goel's sharp inradius-sum bound? This is [Open Problem 6.2](https://hexagonmath.org/pdf/2612.00530v1#page=19) in Dave Goel's December 5, 2026 preprint.

## Answer

Let \(B=B(o,a)\), where \(0<a<\pi/2\), and for a unit vector \(u\perp o\) define the meridional coordinate
\[
t_u(X)=\arctan\frac{X\cdot u}{X\cdot o}.
\]
A **full slice** is \(B\cap\{l\le t_u\le h\}\) with \(-a\le l<h\le a\).

On \(\mathbb S^2\) or \(\mathbb S^3\), a finite closed spherically convex cover attains \(\sum_i r(K_i\cap B)=a\) exactly when its positive-inradius clipped pieces are successive full slices along one common meridional coordinate. The zero-inradius pieces are redundant.

The individual bound in Goel's Theorem 1.2 on \(\mathbb S^3\) has the same rigidity: if \(K\subseteq B\) has positive volume, then
\[
r(K)=M(K),\qquad
M(K)=\frac{2\operatorname{Vol}_3(K)+\cot a\,\operatorname{Area}_2(K\cap\partial B)}{4\pi},
\]
holds exactly when \(K\) is a full slice. The whole cap is included, and a full slice has \(r=M=(h-l)/2\). Sets with empty interior have \(r=M=0\).

## Proof

### 1. Equality for one piece

Use Goel's Lemma 3.1 and Theorem 1.2. Let \(q=Q/|Q|\) for \(Q=3\int_K X\,dV+\cot a\int_{K\cap\partial B}X\,dA\). Goel gives \(B(q,M)\subseteq K\). If \(r(K)=M>0\), some inward unit hemisphere normal \(w\) of \(K\) has \(q\cdot w=\sin M\). This follows by minimizing over the compact unit polar of the cone over \(K\), since otherwise the inscribed ball at \(q\) would grow.

In \(E=\operatorname{span}(q,w)\), choose angular coordinate \(\theta\) with \(w\) at angle \(\pi/2\) and \(q\) at angle \(\alpha=M\). Write \(v(\theta)\) for the unit direction and \(u(\theta)\) for its positive quarter-turn. Goel's angular pushforward of
\[
\frac{|\operatorname{proj}_E X|}{4\pi}
\bigl(3\,dV|_K+\cot a\,dA|_{K\cap\partial B}\bigr)
\]
has density \(0\le \rho\le 1/2\) on \([0,\pi]\), mass \(m\ge M\), and vector moment \(Q/(4\pi)\). Compare it with \(\rho_0=\tfrac12\mathbf1_{[0,2m]}\). Subtracting the identical masses times \(\sin m\) gives
\[
\frac{|Q|}{4\pi}\sin(\alpha-m)
 =\int_0^\pi \bigl(\sin(\theta-m)-\sin m\bigr)
     (\rho-\rho_0)\,d\theta\ge 0.
\]
The factors have matching signs on each side of \(2m\). Hence \(m=\alpha=M<\pi/2\); the first factor has strict signs on the two open intervals, and \(\rho=\rho_0\) almost everywhere.

For each regular \(\theta\), let \(D=B\cap u(\theta)^\perp\) be the cap disk of radius \(b\) in its great \(2\)-sphere, and let \(p\) be its center. The integral bounding \(4\pi\rho(\theta)\) over the full disk and its rim is
\[
3\int_D (X\cdot v(\theta))^2\,dA_2+
\cot b\int_{\partial D}(X\cdot v(\theta))^2\,d\ell.
\]
Its axial eigenvalue is \(2\pi\), and its transverse eigenvalues are \(2\pi(1-\cos b)<2\pi\). Thus attaining \(1/2\) forces \(v(\theta)=p\) (the negative axial choice has no positive slice), and \(o\in E\). All regular fibers over \([0,2M]\) must now be the full cap fibers up to null sets, since the integrands in the cap disk and on its rim are nonnegative and the solid weight is positive. All other fibers are null. Closed convex bodies are closures of their interiors, so equality almost everywhere makes \(K\) the full slice as a set.

Conversely, in a full slice the midpoint has clearance \((h-l)/2\) to the two walls and at least this much to the cap rim. Projecting any other center onto the meridional plane shows it cannot have greater nearer-wall clearance. The unprojected volume-plus-rim measure defining \(M\) has density \(1/2\) on each full fiber: if \(s_0=\cos a/(o\cdot v(\theta))\) is its radial endpoint, the density is
\[
\frac{4\pi\int_{s_0}^1 s\,ds+2\pi s_0^2}{4\pi}=\frac12 .
\]
A lower-dimensional set has zero volume and rim area: its cone lies in a proper linear subspace and intersects the affine rim sphere in dimension at most one.

### 2. A common coordinate and the cylinder lift

On \(\mathbb S^3\), equality in \(\sum_i r\ge \sum_i M\ge M(B)=a\) makes every positive piece a full slice and prohibits overlapping interiors. Removing the finitely many null pieces cannot leave a relatively open uncovered patch. In the gnomonic Euclidean ball, connect a generic interior point of one piece to a generic interior point of any other. The segment can avoid all codimension-two intersections of distinct walls. Each change of piece crosses a wall shared by both pieces, so their normals are parallel. This propagates along the segment. The closed intervals in the common coordinate thus have disjoint interiors and cover \([-a,a]\); the converse follows by summing their half-lengths.

On \(\mathbb S^2\), lift the cone over each clipped piece by an orthogonal line to \(\mathbb S^3\) and clip at the same cap radius. The lift preserves the clipped inradius. Normalized projection sends an inscribed lifted ball's center to a center whose hemisphere clearances can only increase. Conversely, if a ball of radius \(r\) centered in the old plane is inscribed in the original piece, its whole lifted ball projects into the former ball and stays in the lifted cap. The lifted pieces cover and the \(\mathbb S^3\) characterization applies. If there is more than one positive piece, a genuine common-axis wall cuts the open cap. At that wall the cone cylinder allows both signs of displacement along the new direction, so its normal belongs to the original ambient space. The common meridional plane therefore lies in that space, and the classification restricts to \(\mathbb S^2\).

## References

1. D. Goel, [*Bezdek's (2013) Spherical Cap Covering Inequality Holds on the 2- and 3-Sphere*](https://hexagonmath.org/2612.00530v1), December 5, 2026, Theorem 1.2, Lemma 3.1 and Open Problem 6.2.

## AI Usage

OpenAI Dot identified the equality question, developed the proof, and drafted the note within OpenSmallProblems. Alexey Kravatskiy directs and curates the project.
