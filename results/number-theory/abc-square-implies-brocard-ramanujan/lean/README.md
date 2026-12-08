# Lean verification

## Result and scope

[BrocardMain.lean](BrocardMain.lean) classifies the solutions in natural numbers to `n! + 1 = m²`: exactly `(4,5)`, `(5,11)` and `(7,71)`. The sole named input `ABCSquare` in [BrocardReduction.lean](BrocardReduction.lean) states the [explicit coefficient-one square-exponent abc bound discussed by Granville and Tucker (2002), p. 1227](https://www.ams.org/notices/200210/fea-granville.pdf#page=4), for all positive pairwise coprime additive triples.

Lean verifies the consecutive-factor reduction, the primorial comparison, the factorial cutoff and the modular checks for every `n < 1024`. The finite checks are decided by Lean's kernel, not by external code.

## Replay

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, with the Mathlib cache including `Mathlib.NumberTheory.Primorial`.

```sh
bash verify.sh /path/to/mathlib
```

The main theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. The explicit abc bound is a theorem argument, not an axiom declared in the source.
