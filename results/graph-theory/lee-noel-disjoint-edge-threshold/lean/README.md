# The disjoint-edge threshold: Lean formalization

`OSP.LeeNoel.lee_noel_disjoint_edge_threshold_and_limit` proves that the least number of disjoint edges needed to make the union with `k` triangles uncommon equals `ρ * k + O(1)`. It proves convergence of the ratio, `1.964 < ρ < 1.9653`, attainment of the graphon minimum and equality of both normalized factors at every minimizer. The graphons are actual symmetric measurable kernels on the Lebesgue unit interval.

`OSP.LeeNoel.lee_noel_effective_finite_graph_certificates` verifies arbitrary-precision approximation of the same minimum. The lower check enumerates finite Boolean adjacency matrices and rational rate cells; the upper check uses one finite simple graph. Both are executable Boolean tests on rational data. Every passing pair strictly brackets the minimum, and for every positive tolerance some passing pair has smaller width. An exhaustive search therefore terminates; the exhaustive enumeration is not a practical numerical method and was not run.

## Explicit theorem inputs

- `RawCommonnessInput`: the graphon commonness criterion specialized to the disjoint union of triangles and edges, using [Lee–Noel (2026), Eq. (1) and Observation 8](https://doi.org/10.37236/12664). The normalization to real powers is proved in Lean.
- `ProfileCompactInput`: compactness of the edge, triangle and complementary triangle density profile, the finite-dimensional consequence of [Lovász–Szegedy (2006), Theorem 2.2](https://arxiv.org/pdf/math/0408173v2). The complementary triangle density is a continuous polynomial in the densities of the edge, two-edge path and triangle.
- `RazborovInput`: the appropriate portion of [Razborov's triangle-density theorem (2008)](https://people.cs.uchicago.edu/~razborov/files/triangles.pdf), at edge densities between 1/2 and 2/3.
- `SampleMomentsInput` (effective certificates only): on the same finite graph sample, the three ordinary homomorphism-density statistics have biases at most `3/n` in absolute value and variances at most `9/n`, from [Lovász–Szegedy (2006), Lemma 2.4(b,c)](https://arxiv.org/pdf/math/0408173v2). The proof derives joint approximation and handles the diagonal cells of the complementary step graphon.

## Replay

Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the Mathlib project, with its imports built, run:

```sh
lake env bash -euc '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  for m in Small Holder Scale Numeric Monotonic Bracket Compact BracketComplete Graphon Threshold Minimum Approx Grid Upper Main EffectiveBase EffectiveSound EffectiveComplete EffectiveSample EffectiveUpper EffectiveRational; do
    lean -o "LeeNoel$m.olean" "LeeNoel$m.lean"
  done
' _ /absolute/path/to/this/lean/directory
```

Both endpoints print only the standard axioms `[propext, Classical.choice, Quot.sound]`. The published results above are ordinary theorem arguments, not Lean axioms.
