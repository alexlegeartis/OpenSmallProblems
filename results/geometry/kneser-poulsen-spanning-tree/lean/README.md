# Kneser–Poulsen: spanning trees and an individual-wall obstruction in Lean

## Result and scope

1. [Spanning-tree theorem](KPSpanningTree.lean). For finitely many labeled balls in any positive Euclidean dimension, with arbitrary positive corresponding radii and positive source intersection volume, Lean produces a contraction with no larger intersection volume than the target and a spanning tree of unchanged distances. With one center fixed at the origin, it also proves that the extreme points of the contraction set are exactly the targets with a connected graph of unchanged distances. The intersection comparison is automatic if the source intersection has volume zero.
2. [Individual-wall obstruction](KPWallMain.lean). Lean verifies the exact rational nine-center contraction, including its path of unchanged distances and a shortened pair. For each power diagram, it verifies positive rational squared radii and proves that the actual six-dimensional wall measure in the seven-dimensional lift, divided by the center distance and integrated over the motion, has negative second derivative for all sufficiently large squared-radius increments.

The final endpoints are `OSP.KP.kp_spanning_tree`, `OSP.KP.kp_reduction_to_tree`, `OSP.KP.kp_mathematical_extreme_iff_connected`, and `OSP.KPWitness.published_wall_counterexample`. The obstruction concerns one wall, not the weighted sum; the nine-ball volume comparisons remain open.

## External theorem inputs

* [Kirszbraun (1934)](https://doi.org/10.4064/fm-22-1-77-108): the one-point form of Euclidean Lipschitz extension, stated in `OnePointKirszbraun`.
* [Brunn–Minkowski inequality for compact sets (Gardner, 2002, §5)](https://doi.org/10.1090/S0273-0979-02-00941-2): the ordinary Lebesgue volume inequality, stated in `EuclideanBrunnMinkowski`.
* [Federer, *Geometric Measure Theory*, §3.2.3](https://doi.org/10.1007/978-3-642-62010-2): the ordinary area formula specialized to injective affine maps from six to seven dimensions, stated in `AffineAreaFormula`.

These are typed theorem parameters, not custom axioms. The contraction geometry, rational certificates, wall parameterization, Fubini step, and differentiation under the integral are checked in Lean.

## Replay

Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the built Mathlib checkout:

```sh
lake env bash /absolute/path/to/this/lean/replay-deps.sh
```
