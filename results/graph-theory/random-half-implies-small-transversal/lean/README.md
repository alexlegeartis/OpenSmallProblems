# Lean verification: random-half implies small transversals

[RandomHalfTransversalFull.lean](RandomHalfTransversalFull.lean) verifies the whole [implication](../solution.md). It constructs the clique blow-up, derives the independent deletion law with probability `2⁻ʳ` per original vertex, and proves the explicit bound on the smallest transversal. The endpoint `OSP.RandomHalf.random_half_implies_small_transversals` proves that for each `c>0` and `η>0`, all sufficiently large finite simple graphs with independence number at least `cn` have a set of at most `ηn` vertices meeting every maximum independent set.

## Inputs

- `AFKK`: [Alon, Friedgut, Kalai and Kindler (2023), Conjecture 2.9](https://arxiv.org/pdf/2208.06858v2#page=7). This is the open premise of the implication.
- `HoeffdingProduct`: [Hoeffding (1963), Theorem 2](https://doi.org/10.1080/01621459.1963.10500830), restricted to indicators of an outcome in independent uniform finite coordinates. The exact product law used to apply it is proved in Lean.

Both inputs are explicit parameters, not added axioms. The kernel reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

From a Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1 and dependencies available:

```sh
lake env lean -j1 -M 3000 --stdin < /path/to/RandomHalfTransversalFull.lean
```
