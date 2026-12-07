# Lean replays for three rotated square grids

- **Upper bound, part 1:** [missed segments to short normals and pair estimates](SHORT_NORMALS.md).
- **Upper bound, part 2:** [pair estimates to the constant 125](UPPER.md).
- **Lower bound:** Pell arithmetic and phase transfer, below.

## Three square-grid Pell corridor

Companion to [Three grids: a matching Pell construction](https://github.com/alexlegeartis/OpenSmallProblems/blob/main/results/geometry/square-grid-dense-forests/solution.md). This file proves the positive Pell recurrence preserves its equation and that each denominator is strictly larger than the preceding one, by at most a factor of four, with a no-gap bracket at every integer reciprocal width H ≥128. It also checks separately the signed determinant cancellation as integer coefficient equalities in the formal radical with square 3. The exported theorem combines the bracket and exact phase budgets: from an integral-dual-phase grid interface and a supplied corridor with initial phase margin 1/8, drift at most 5/128 and width error at most 9/128 in an exact common rational unit, the whole supplied tube is disjoint from each grid and the selected Pell index obeys H² < 262144 q². A geometric realization with length q²/16 and width 1/H consequently gives the manuscript's 2^-22 H² comparison.

Scope: the core uses numerator/denominator phases, not arbitrary real affine phases or actual Euclidean tubes. The line-averaging placement, rotated-normal geometry and metric length/width realization are not formalized. No unrestricted real-epsilon, upper bound or global dense forest theorem is claimed. Replay with `lean SquareGridPell.lean`; 4.33.0-pre local WASM reported Problems 0 and the three printed theorems depended only on propext, Classical.choice, Quot.sound.
