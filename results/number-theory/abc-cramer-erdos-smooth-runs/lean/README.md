# Lean formalization of the first version

This replay covers the coefficient \((2^\gamma C_\gamma)^{1/(1+\gamma)}\) from the 8 December version. It does not cover the stronger coefficient or the Erdős #683 result added on 9 December.

[`erdos961_sharp_upper`](SmoothMain.lean) gives the finite sharp upper
limsup in the equivalent form that every strictly larger coefficient
eventually bounds the literal least guaranteed nonsmooth run length
`erdosF k`. [`erdos961_cramer`](SmoothMain.lean) specializes it to
the Cramér exponent 2 and proves the power upper bound with exponent 2/3.
The logarithmic-squared conjecture is not resolved.

The three typed inputs are classical abc in logarithmic form, the
upper bound on the consecutive-prime gaps, and the upper half of the
prime number theorem for Chebyshev's theta. Lean checks the divisor
incidences, log-radical sums, disjoint pairing, prime enclosure, and
the asymptotic passage with the exact coefficient. The replay uses
Legendre's factorial formula to bound the incidence remainder by
`log (L!)`, and does not require the Sylvester–Schur theorem.

## Replay

Use Lean 4.33.1 and Mathlib
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).
Run `lake exe cache get` in the Mathlib checkout, then use
`bash verify.sh /absolute/path/to/mathlib` from this directory. The
script cleanly rebuilds all four modules and prints the endpoints'
axioms: `propext`, `Classical.choice`, and `Quot.sound`.
