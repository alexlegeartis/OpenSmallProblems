# Lean verification: Alweiss’s cyclic recurrence question

[AlweissCyclicFull.lean](AlweissCyclicFull.lean) verifies the entire [proof](../solution.md). The endpoint `OSP.AlweissCyclic.no_uniform_quadratic_cover` constructs one increasing sequence of odd prime moduli with a uniform chromatic bound for the progression hypergraphs, and rules out every proposed uniform number of quadratic obstructions. The more general `alweiss_cyclic_transfer` verifies the finite-subcover and coloring transfer for all sufficiently large cyclic moduli, for any fixed degree, list length and positive tolerance.

## Published input

The explicit premise `AlweissMonomialInput` is the consequence of [Alweiss, Theorem 1.14 and Definitions 1.8, 1.11–1.12](https://arxiv.org/pdf/2511.21680v4#page=5) asserting one set of positive steps with a progression-free coloring and simultaneous recurrence for monomials. Lean derives ordinary-polynomial recurrence by the triangle inequality, then checks the entire transfer. The input is a typed hypothesis, not an added axiom. The kernel reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

From a Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1 and dependencies available:

```sh
lake env lean -j1 -M 3000 --stdin < /path/to/AlweissCyclicFull.lean
```
