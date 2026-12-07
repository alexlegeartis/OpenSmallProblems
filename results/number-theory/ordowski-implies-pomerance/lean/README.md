# Lean verification: Ordowski implies Pomerance

[OrdowskiPomeranceFull.lean](OrdowskiPomeranceFull.lean) verifies the whole implication in the [note](../solution.md). The endpoint `OSP.OrdowskiPomerance.ordowski_implies_pomerance` takes the hypothesis that for every integer `n > 1` a prime `r < n²` exists with `n ∣ r − 1`. It then proves that for every prime `P`, `P − 1` divides the product of `r(r − 1)` over all primes `r < P`.

Ordowski’s conjecture is the premise, not an axiom added to Lean. The file proves the binomial/LCM divisibility bound, every integer cutoff and finite case, and the prime-power accounting. It handles the prime 2 by a separate LCM cutoff and finite checks, rather than importing Bertrand’s postulate. There are no additional theorem hypotheses. The kernel reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

From a Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1 and dependencies available:

```sh
lake env lean -j1 -M 4500 /path/to/OrdowskiPomeranceFull.lean
```
