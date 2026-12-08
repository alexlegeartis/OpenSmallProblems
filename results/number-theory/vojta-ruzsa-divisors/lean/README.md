# Lean verification

The external input is [Vojta (1998), Conjecture 2.3, equation (2.3.1)](https://arxiv.org/pdf/math/9806171#page=6) specialized to rational points on products of projective lines with the coordinate divisors at 0, 1 and infinity. It is the named theorem parameter `RationalProductVojta` in [RuzsaMain.lean](RuzsaMain.lean). The input charges a prime once across the whole tuple, and represents the proper exceptional set in the affine chart by a nonzero polynomial.

Lean checks the reduction from that input through the finite divisor bound, including the radical divisibility, the large-`n` height bound, the polynomial root bound on a full grid, and the finitely many small integers. The theorem `vojta_implies_ruzsa_all_centers` gives one bound for all positive integers and all positive real centers at each fixed exponent. The near-square specialization and the original additive-window forms are also checked.

## Replay

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, with the cache (including `Mathlib.Algebra.MvPolynomial.SchwartzZippel`) prepared:

```sh
bash verify.sh /path/to/mathlib
```

The theorem audit reports only the usual Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`. Vojta's statement is an explicit hypothesis, not a Lean axiom or a claim that the conjecture has been proved.
