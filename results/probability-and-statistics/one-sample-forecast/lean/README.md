# Lean verification: one sample does not determine the gain of another

[OneSampleForecastFull.lean](OneSampleForecastFull.lean) verifies the [full counterexample](../solution.md) from the uniform four-state input and two conditional Bernoulli experiments. The observable joint laws of the target and first observation agree. The gains from a second observation are different: `(3/4) * Real.log (4/3)` in A and zero in B. The optima are proved over all real forecast policies, with extended log loss at the endpoints. The endpoint `no_log_gain_rule` rules out deciding positive gain from the first joint law alone.

The file also proves `combined_posterior_law` for conditionally independent finite observation blocks and a positive prior, including zero-probability observation branches. Neither the probability tables nor the fusion identity are assumptions. The kernel reports only `propext`, `Classical.choice`, and `Quot.sound`.

The earlier rational-only [certificate](OneSampleForecast.lean) is retained alongside the full version.

## Replay

From a Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1:

```sh
lake env lean -j1 -M 3000 --stdin < /path/to/OneSampleForecastFull.lean
```
