# When the long diagonal is optimal for escaping a rhombus

**Author:** Alexey Kravatskiy.

**Status:** exact classification of diagonal optimality for rhombi. **Date:** 2026-12-04.

In Bellman's forest problem the path is chosen before its starting point and orientation are known. For a rhombus, the long diagonal gives a straight escape path. We show that it is optimal precisely when the smaller angle is at least $60^\circ$. Below that angle, a three-segment path works in every placement and is shorter than the diagonal. We do not determine the exact optimum below the threshold.

## Formulation and result

A path guarantees strict escape from a compact forest if no rigid copy of the path is contained in the forest. This is the unknown-position, unknown-orientation requirement; finding one favorable placement is not enough. We compare infima of path lengths, so a line of diameter length is understood as the limit of lines just longer than the diameter if strict exit beyond the boundary is required.

**Theorem.** Let the rhombus have long diagonal $D$ and smaller angle $\alpha\in(0,90^\circ]$. For $\alpha\ge 60^\circ$ the shortest escape length is $D$ (as an infimum). For $\alpha<60^\circ$, with $s=\sin(\alpha/2)$, the infimum is at most
$$
D\,\frac{3s}{1+s}<D.
$$

## The classical cover gives the upper-angle side

Normalize $D=1$ and put $\theta=\alpha/2$. With the long diagonal horizontal, the rhombus has vertices $(\pm1/2,0)$ and $(0,\pm\tfrac12\tan\theta)$. If $\theta\ge30^\circ$, it contains the $60^\circ$ rhombus with the same long diagonal. Gerriets and Poole proved that this latter rhombus contains a congruent copy of every plane arc of length 1 [1,2]. Hence no path of length 1 or less guarantees strict exit: a shorter path can first be extended to length 1, and the contained copy of the extension includes the original path. On the other hand, a straight segment of length greater than 1 cannot fit, by the diameter bound.

## A three-segment escape below 60 degrees

Write $s=\sin\theta$, $c=\cos\theta$, and $r=s/(1+s)$. Join these four points in order:
$$
(-r/2-rs,rc),\qquad (-r/2,0),\qquad (r/2,0),\qquad (r/2+rs,rc).
$$
All three segments have length $r$. We prove that any rigid copy of this path has width at least $s$ in one of the two unit edge-normal directions of the rhombus.

For a unit direction at projective angle $\phi\in[0,90^\circ]$ from the vertical axis of the path, symmetry allows its components to be taken as $(\sin\phi,\cos\phi)$. Take the projection difference between the right outer endpoint and the left inner endpoint. The path's width is at least
$$
r(1+s)\sin\phi+rc\cos\phi=s\sin\phi+rc\cos\phi.
$$
On $[\theta,90^\circ]$ this nonnegative function is concave. Its values at both endpoints are $s$, so the width is at least $s$ throughout that interval.

The two rhombus edge normals are separated by projective angle $2\theta$. They cannot both have projective angle strictly less than $\theta$ from the vertical path axis. At least one therefore has path width at least $s$. The rhombus itself has width exactly $s$ in each of those directions, by projection of its four displayed vertices. Multiplying the path by any factor just greater than 1 makes its width strictly too large in one normal in every orientation, so no copy fits. This proves the claimed infimum bound, and $3s/(1+s)<1$ follows from $s<1/2$.

## Result and scope

Deng [3, §3.2] previously reported numerical evidence for the transition near $60^\circ$. The argument above gives a uniform analytic proof of the threshold and an explicit upper bound below it.

The $60^\circ$ covering theorem is classical. The statement here concerns the precise threshold for diagonal optimality, not the full shortest-path problem below $60^\circ$, not arbitrary parallelograms, and not Bellman's problem for general convex regions.

Lean checks both conclusions over the reals for arbitrary continuous rectifiable curves, with the Gerriets–Poole 60° cover for curves of length at most one as an explicit hypothesis. See the [formal statement and replay instructions](https://github.com/alexlegeartis/OpenSmallProblems/tree/main/results/geometry/bellman-rhombus-diagonal/lean).

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

[1] G. D. Poole and J. Gerriets, [*Minimum covers for arcs of constant length*](https://doi.org/10.1090/S0002-9904-1973-13215-X), Bulletin of the American Mathematical Society **79** (1973), 462–463.

[2] J. Gerriets and G. D. Poole, [*Convex regions which cover arcs of constant length*](https://doi.org/10.2307/2318909), American Mathematical Monthly **81** (1974), 36–41.

[3] Z. Deng, [*Numerical investigation of shortest escape path of quadrilaterals in Bellman's lost-in-a-forest problem*](https://arxiv.org/html/2611.36757v1#S3.SS2), arXiv:2611.36757, 2026.
