# Lean replay: Borsuk upper bounds in dimensions 6–20

`BorsukCompleteAllRows.lean` verifies the 30-piece and 44-piece bounds in
dimensions six and seven, the thirteen bounds in dimensions eight through
twenty, and strict improvement over every admissible Tolmachev
factorization for horizontal dimension at least seven. The finite
partitions have a common squared-distance bound strictly below one for
arbitrary subsets with squared pairwise distances at most one. Scaling
recovers the assertion for sets of positive diameter.

The seven-dimensional proof is in `BorsukSevenThinRoot.lean`.
In the other dimensions, `BorsukLassakVerified.lean` proves the
Jung–Lassak placement formerly passed as a theorem parameter. It derives
the dimension-dependent Jung bound from balancing weights of a
circumball's contact simplex and constructs the isometric lens placement
by Householder reflection. The proofs use only Mathlib and the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`.

Use Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib checkout,
with its dependencies built or cached, run:

```sh
lake env python3 /absolute/path/to/this/package/verify.py
```

The script compiles all 242 local modules into a fresh temporary directory
and checks the final axiom reports.
