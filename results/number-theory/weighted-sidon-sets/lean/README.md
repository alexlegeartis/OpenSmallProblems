# Weighted Sidon sets: Lean formalization

The files check the note's two theorems and Corollary 3 on actual finite Sidon subsets of {1,...,n}, allowing repeated summands in the defining unordered-sum condition. The weight of a set is the product of the positive real site activities. At constant activity c the exact probability is its weighted mass divided by the entire Sidon partition function.

- Theorem 1: `weighted_sidon_pressure` gives the uniform limit on every compact interval [l,H] contained in c>0, with `pressureConstant c` the actual attained maximum of the width scores. `unique_phase_root`, `unique_width_transition`, `two_winners_iff_transition`, `transpose_local_direction`, and `transitions_accumulate_only_at_zero` classify all widths and switching points. `actual_pressure_corner` verifies both derivatives of h ↦ C(c exp h) at a switch and the strict upward jump.
- Theorem 2: `weighted_sidon_spatial_profile` gives the simultaneous exponentially small deviation over every interval; `unweighted_sidon_spatial_profile` specializes to the unique width 4, T=2/5. `weightedEvent_one_eq_fraction` identifies activity one with the uniform proportion of the entire Sidon family.
- Corollary 3: `weighted_sidon_fixed_size` proves the stated entropy value for every sequence of sizes k(n) with k(n)/sqrt(n)→ρ, including both widths at a transition. The fixed-size entropy estimate is derived using an exact binomial mode argument: it does not assume Stirling. `weighted_sidon_coexistence` gives the full exponential rate in every neighborhood of both slopes and the exponential tail outside any fixed enlargement of their interval. `weighted_sidon_conditioned_profile` gives the exponentially small conditional failure for every qualifying size sequence at a unique width.

## Precisely typed published inputs

- `RuzsaModularSeeds`: for every prime q, a modular Sidon subset of [0,q(q−1)) of exactly q−1 residues. [Ruzsa, 1993, Theorem 4.4, pp. 267–268](https://doi.org/10.4064/aa-65-3-259-282).
- `PrimeNearBelow`: for every 0<η<1 and all sufficiently large real x there is a prime q in [(1−η)x,x], the standard immediate relative-short-interval consequence of the prime number theorem. No assumption on narrower prime gaps.
- `YangSpatialInput` and its weaker projection `YangHomogeneousInput`: for every positive δ and all sufficiently large n, Yang's container/deletion records reconstruct each `sidonFamily n` member, retaining at most one site per small part. The disjoint nonempty small parts lie in [1,n]; the raw bounds are log record count ≤ δ√n, recorded deletion size ≤ δ√n, aggregate part mass ≤ (1+δ)√n, and total positive autocorrelation excess ≤ δn for the spatial version. These are from [Yang, November 2026, §4, Lemmas 4.1 and 4.4–4.7 and Claim 4.8](https://arxiv.org/html/2611.39808v1#S4). The real weighted product bound, interval tilt, smoothing, probability bounds, and phase classification are derived in Lean, not accepted as input.
- `YangUnitWidthInput`: the published strict-equality form of [Yang, Eq. (4.8)](https://arxiv.org/html/2611.39808v1#S4.SS4), used only for the statement that c=1 has unique width 4.

These are ordinary explicit theorem parameters, not Lean axioms. The named assertions above use only [propext, Classical.choice, Quot.sound]; no sorry or native computation axiom.

## Replay

Use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, with `Mathlib.Analysis.SpecialFunctions.Log.Deriv` and other dependencies built. From the Mathlib project, run:

```sh
lake env sh -c '
  set -e
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  for module in WeightedSidonRealLower WeightedSidonRealUpper WeightedSidonPressure WeightedSidonWindow WeightedSidonTiltShape WeightedSidonLocalTilt WeightedSidonSpatialPressure WeightedSidonSpatialTail WeightedSidonPhases WeightedSidonBinomial WeightedSidonFixedLimit WeightedSidonCoexistence; do
    lean -j 1 -M 3100 -o "$module.olean" "$module.lean"
  done
' sh /absolute/path/to/lean
```

[Earlier finite-only checks](finite-checks.md) remain available but are not used by this proof. The modular construction cited in the article is Ruzsa's Theorem 4.4, pp. 267–268 (the article's reference to §2 should read Theorem 4.4).
