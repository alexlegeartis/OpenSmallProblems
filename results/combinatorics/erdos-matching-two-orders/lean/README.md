# The Erdős matching two-order reduction in Lean

[`OSP.EMC.emc_two_order_reduction`](EMCReduction.lean) proves the equivalence between the full conjecture and the restricted test. For rank and matching parameter at least two, the test uses only the first order at which the cover bound reaches the clique bound and the immediately preceding admissible order. It uses only shifted maximal families with a matching of size s avoiding vertex zero (property ONE).

The proof constructs the shifts, checks matching preservation and termination, and proves the two deletion/link recurrences and the rank-one and single-matching base cases. It also proves the exact binomial inequalities separating the crossover orders when either parameter changes. The final induction is checked for arbitrary finite set families. No external theorem is passed as an assumption, and the kernel reports only `[propext, Classical.choice, Quot.sound]`.

The conjecture is reduced to the restricted tests; the tests themselves are open in general.

## Replay

Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib checkout with dependencies built:

```sh
lake env bash /absolute/path/to/this/lean/replay-deps.sh
```
