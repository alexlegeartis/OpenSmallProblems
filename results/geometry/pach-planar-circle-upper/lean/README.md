# Pach’s planar circle bound in Lean

## Result and scope

The [finite construction](PachFiniteSemantics.lean) gives three pairwise disjoint sets of $n$ points on the unit circle for every $n$. If all their selected rainbow triangles share a point, at least one selected color has at most $n/6+4$ points. This proves $1/6$ is an upper bound for the universal guarantee in both the closed and strict general-position formulations.

For [uniform circle measure](PachGeometryCircle.lean), the upper bound is exact: three open arcs alternating around the circle have mass $1/6$ each, and the center is strictly inside every rainbow triangle. The theorem uses normalized Haar measure on the angle circle, and triangle containment is membership in the actual convex hull or its interior. The unrestricted planar constant remains open.

The main endpoints are `OSP.Pach.pach_actual_hull_finite_circle_upper`, `OSP.Pach.pach_closed_selection_constant_upper`, `OSP.Pach.pach_circle_convexHull_upper`, and `OSP.Pach.pach_circle_interior_attained`.

The finite construction, sharp arc bound, and uniform-circle mass statements use Mathlib without external theorem hypotheses. The published planar lower bound $1/12$ is a separate literature comparison, not an input to these proofs.

## Replay

Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the built Mathlib checkout:

```sh
lake env bash /absolute/path/to/this/lean/replay-deps.sh
```
