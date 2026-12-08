# Lean verification

- [`css53_affine_line_counterexample`](CSS53ExactCounterexample.lean) proves the refutation using Mathlib only. For every real `t > 1`, the largest coordinate covering radius is `(t+2)/(2t+1)`. At that scale the translates of the tetrahedron miss an explicit affine line. In particular, at `t = 2` the coordinate maximum is `4/5` while the exhibited non-coordinate quotient has radius `5/6`.
- [`exact_rational_quotient_max`](CSS53Full.lean) proves using Mathlib only that the largest radius over all rational rank-two lattice quotients equals `1/2 + 1/(1+t)` for every real `t ≥ 1`, and that the explicit quotient attains the maximum.
- [`css53_second_minimum`](CSS53Full.lean) identifies that maximum with the second covering minimum for every real `t ≥ 1`, including the unweighted endpoint. The same file packages the strict gap for `t > 1` as `css53_full`. Its one external input is the [Kannan–Lovász rational-quotient characterization](https://doi.org/10.2307/1971436): for a compact convex body with nonempty interior, its rank-two covering minimum equals the supremum of the covering radii of its rational rank-two quotients. This input is a named theorem argument.

## Replay

Use Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`, with its cache prepared. From this directory in a checkout of OpenSmallProblems:

```sh
bash verify.sh /path/to/mathlib
```

This builds the fourteen modules in this directory with nine supporting modules from the sibling CSS note and checks the four theorem endpoints. Each uses only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
