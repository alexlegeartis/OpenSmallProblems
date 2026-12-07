# Lean verification: visibility of two and three square grids

[SquareGridRealDirichlet.lean](SquareGridRealDirichlet.lean) verifies the [full visibility theorem](../solution.md). The endpoint `OSP.SquareGridReal.square_grid_visibility` takes three arbitrary translations of the grids and proves, in the actual real-coordinate metric:

- for rotations 0° and 60°, both sharp-order bounds with exponent 3, including constants `9/524288` and `432`, for each `0 < ε ≤ 1/32`;
- for rotations 0°, 60° and 120°, both sharp-order bounds with exponent 2, including constants `1/4194304` and `125`, for each `0 < ε ≤ 1/128`; the upper bound also holds for each `0 < ε ≤ 1`.

Lean constructs the Pell corridors and verifies their phases for any translations; the lower bounds are strict bounds on the infimum of lengths of segments guaranteed to hit. The short-normal proof uses reduced Dirichlet, supplied by Mathlib through `Real.exists_rat_abs_sub_le_and_den_le` and Bézout. The final theorem has no additional hypotheses and the kernel reports only `propext`, `Classical.choice`, and `Quot.sound`. The weaker historic replays, now integrated as modules, are retained.

## Replay

From a Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1, build `Mathlib.NumberTheory.DiophantineApproximation.Basic` if it is missing from the cache, then run:

```sh
lake env bash /path/to/lean/replay.sh
```
