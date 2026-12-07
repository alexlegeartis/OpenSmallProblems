# Lean verification: exponential growth of binary Ulam words

[UlamMainShort.lean](exact/UlamMainShort.lean) proves the main theorem of the [note](../solution.md) for the original, recursively defined binary Ulam words. A one-letter word is Ulam; a longer word is Ulam exactly when it has one split into two distinct shorter Ulam words. The count `u n` is over all binary words of length `n`.

The endpoint `OSP.UlamExact.erdosBinaryUlamExponential` proves that there is a real number `ρ > 1` with `(ρ⁻¹)^4 + (ρ⁻¹)^12 = 1` and that `ρ^((n : ℤ) - 103) ≤ u n` for every `n ≥ 95`.

- [UlamCore.lean](exact/UlamCore.lean) derives the bounded-memory rule from the recursive definition and proves the counting bound.
- [UlamTable.lean](exact/UlamTable.lean) proves that the finite table checks certify Ulam membership and equality of memory states. The certificate modules check concrete tables for the seed, branches, returns and endings.
- [UlamMainShort.lean](exact/UlamMainShort.lean) combines the certificates, including the long returns built from shorter verified loops, and supplies the exact real root.

No external mathematical hypothesis is needed. The endpoint's axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`. The concrete tables are checked by the kernel, not by native compilation. The older [path-counting replay](UlamPathGrowth.lean) is retained separately.

## Replay

Use Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib checkout, with its dependencies built or fetched, run:

```sh
lake env bash /path/to/lean/exact/replay.sh
```

The script builds each certificate separately in a temporary directory. The last module reports the axioms of both growth theorems.
