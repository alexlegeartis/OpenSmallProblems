# Lean proof of the multiscale coloring theorem

[`green25_nonempty_partition`](Green25MainTheorem.lean) verifies the full theorem in the note. For every \(0\le\beta<1\) and all sufficiently large \(N\), it gives a surjective coloring of \([N]\) with
\[
\log k \le 3024\,(\log N)^{4/5}
\big((\log N)^\beta+\log\log N\big)^{1/5}
(\log\log N)^{4/5}
\]
and at most \((N/100)\exp(-(\log N)^\beta)\) distinct restricted monochromatic sums. The coloring uses `Fin N` with coordinates `i+1`, and each pair consists of distinct elements. Surjectivity means every color class is nonempty. This is the upper bound on the counterexample threshold, not a matching lower bound for Green’s Problem 25.

Lean checks the digit and midpoint argument, both concentration estimates, the translating cover, the finite palette and the actual asymptotic parameters. The proof uses Mathlib and the standard axioms `propext`, `Classical.choice`, `Quot.sound`. The concentration estimate is proved in the replay from finite exponential moments.

## Replay

Use Lean 4.33.1 and a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` with its build cache. From that checkout run:

```sh
lake env bash /absolute/path/to/OpenSmallProblems/results/number-theory/green25-monochromatic-sums/lean/replay.sh
```

The script builds all 32 modules in a fresh directory and prints the axioms of the final theorem.
