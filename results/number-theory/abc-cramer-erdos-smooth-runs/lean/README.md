# Lean formalization

The revised note is checked end to end from four explicit external inputs. The inputs are theorem arguments, not new Lean axioms.

| Result | Lean statement |
| --- | --- |
| For a prime-free block of length `L` starting at `n ≥ L`, each $A<C^{-1/\gamma}$ eventually gives a largest prime factor at least $A L^{1+1/\gamma}$. | [`primefree_cutoff`](SmoothPrimefree.lean), expressed for every cutoff bounding all prime divisors |
| Erdős #961: every $D>C^{1/(1+\gamma)}$ eventually bounds the least guaranteed nonsmooth run length by $Dk^{\gamma/(1+\gamma)}$. | [`erdos961_improved_upper`](SmoothSharp.lean) |
| Uniform binomial bound for $n\ge 2k$ and large $k$. With the Cramér exponent, every fixed $c<1/2$ works for sufficiently large $k$. | [`binomial_sharp` and `erdos683_eventual`](SmoothBinomial.lean) |
| Full conditional Erdős #683: one positive $c$ works for every $1\le k\le n$, including the small widths. | [`erdos683`](SmoothBinomial.lean) |

## External inputs

- [Shorey and Tijdeman (2016), Theorem 8.1(b)](https://arxiv.org/abs/1612.05438): the fixed-length radical bound conditional on classical abc, in logarithmic form (`FixedBlockRadical`).
- The upper half of the prime number theorem for Chebyshev’s theta (`ThetaUpper`).
- The assumed eventual upper bound on consecutive-prime gaps (`PrimeGapUpper`), with exponent 2 for [Cramér (1936)](https://doi.org/10.4064/aa-2-1-23-46).
- [Sylvester–Schur](https://arxiv.org/abs/1612.05438), §3.1, in its usual binomial form (`SylvesterSchur`). Only the uniform all-width Erdős #683 statement uses it.

The bounds are conditional. The logarithmic-squared prediction in Erdős #961 remains open. The first-version proof via adjacent pairs is retained in [`SmoothMain.lean`](SmoothMain.lean).

## Replay

Use Lean 4.33.1 and Mathlib
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).
Run `lake exe cache get` in the Mathlib checkout, then
`bash verify.sh /absolute/path/to/mathlib` from this directory.
The script rebuilds all eight modules in a temporary directory and prints the
endpoints’ axioms: `propext`, `Classical.choice`, and `Quot.sound`.
