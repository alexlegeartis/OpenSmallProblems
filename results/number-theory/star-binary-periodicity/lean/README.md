# Lean replay: star-binary periodicity

The file [StarBinaryFull.lean](StarBinaryFull.lean) uses an actual Boolean digit stream and the real weighted series $\sum_{n\ge0}(n+1)b_n2^{-(n+1)}$. A periodic tail is an equality of shifted streams, not an input formula about a rational number.

- `StarBinary.every_in_interval_has_expansion` constructs an expansion of every real number in $[0,2]$.
- `StarBinary.denominator_obstruction` proves that the value of any eventually periodic stream with rational positive-denominator representation is dyadic or its denominator is divisible by an odd prime square.
- `StarBinary.one_third_has_only_aperiodic_expansions` proves that $1/3$ has an expansion and none of its expansions is eventually periodic.

There are no external mathematical premises, no `sorryAx`, and no native-computation axioms. All three declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The earlier [arithmetic-only file](StarBinaryDenominator.lean) is retained for comparison. The optional exact valuation refinement in the prose note is outside the full replay.

## Reproduce

Use Elan with the pinned Lean toolchain and Mathlib revision:

```sh
lake update
lake exe cache get
lake env lean -j 1 -M 3600 --stdin < StarBinaryFull.lean
```

The source prints the axiom dependencies. It was tested with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
