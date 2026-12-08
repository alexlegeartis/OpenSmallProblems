# Lean verification

The proof uses Mathlib only. No external theorem is assumed.

For every integer `r ≥ 3`, [ThomasseMain.lean](ThomasseMain.lean) constructs the directed circulant on `ZMod (3*r+2)` with steps `1, …, r−1, r+1`. Lean checks both degrees, maximality among digraphs with no loops, digons or directed triangles, absence of nontrivial proper homogeneous sets, and failure of the circular-interval condition under every cyclic order. It also checks the exact density inequality and proves that this construction refutes every proposed threshold strictly below one third. The circular-interval predicate is the one in [Chudnovsky, Seymour and Sullivan (2008), §5](https://doi.org/10.1007/s00493-008-2331-z).

## Replay

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` with its build cache prepared:

```sh
bash verify.sh /path/to/mathlib
```

The two theorem audits report only `propext`, `Classical.choice`, and `Quot.sound`.
