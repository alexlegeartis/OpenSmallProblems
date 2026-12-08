# Frankl's regular bipartite reduction in Lean

[`OSP.Frankl.frankl_regular_bipartite_equiv`](FranklReduction.lean) proves that, for every positive integer t, Frankl's union-closed sets conjecture is equivalent to its restriction to connected simple regular bipartite graphs of diameter at most three, transitive on one shore, with a common neighbor for every group of at most t vertices in either shore.

[`OSP.Frankl.frankl_regular_generators`](FranklReduction.lean) checks the quantitative construction behind the reduction. Starting with a finite union-closed family and a threshold above all its element frequencies, the proof constructs distinct generators of equal size and equal positive point degree, whose union closure still lies below that threshold. It verifies the exact-type multinomial estimate, a finite Chernoff bound, the union-preserving OR readouts, and the transfer from weighted input tapes to uniform counting on distinct output unions. The incidence/MIS correspondence and regular twin expansion are proved for actual Mathlib simple graphs.

No external theorem is an input. Both endpoints have only the standard kernel axioms `[propext, Classical.choice, Quot.sound]`. The graph class is a restriction of the open question, not a proof of the half-frequency bound.

## Replay

Lean 4.33.1; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib checkout with dependencies built:

```sh
lake env bash /absolute/path/to/this/lean/replay-deps.sh
```
