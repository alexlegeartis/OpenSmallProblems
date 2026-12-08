# Lean verification: explicit planar dense forests for all k

## Result and scope

[ExplicitKGridFull.lean](ExplicitKGridFull.lean) proves the [visibility theorem](../solution.md) as `OSP.ExplicitGrid.explicit_dense_forest`. For every integer k ≥ 2, it chooses the least prime p > 2k with p ≡ 3 mod 4 and uses the prescribed generators wⱼ = (j+1) + (1−j)√(p−1)i for j = 1, …, k. For arbitrary fixed positive dilations, it gives C, ε₀ > 0 independent of the grid translations. For every such translate and 0 < ε ≤ ε₀, every Euclidean segment of length C ε^(-(k+1)/(k−1)) comes within ε of the union, and the visibility infimum obeys the same bound. Setting k = 4 specializes the exponent to 5/3.

Lean constructs the residue algebra, proves determinant nonvanishing and the lower bound from the integral norm, verifies the two determinant estimates, and derives the visibility bound from primitive short normals. There are no additional theorem premises. The kernel reports only `propext`, `Classical.choice`, and `Quot.sound`. The claims about rational-basis variants and lack of uniform discreteness are separate observations, not part of this theorem. The earlier [determinant fragment](ExplicitKGridDeterminant.lean) is retained for reference.

## Replay

From Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1, use `lake exe cache get` to fetch Mathlib's build cache. If using a selective cache, build any missing imports including `Mathlib.Algebra.QuadraticAlgebra.Basic` and `Mathlib.NumberTheory.DiophantineApproximation.Basic`. From that Mathlib checkout run:

```sh
lake env bash /path/to/OpenSmallProblems/results/geometry/explicit-k-grid-dense-forests/lean/replay.sh
```

The script builds the square-grid dependencies in a temporary directory before checking the endpoint.
