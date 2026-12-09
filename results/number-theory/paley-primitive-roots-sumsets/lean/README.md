# Lean formalization

The replay checks the maximum size of a sumset contained in the primitive roots modulo a sufficiently large odd prime. The definitions use `ZMod p`, actual multiplicative primitive roots, the quadratic character, and finite sumsets.

| Result | Lean statement |
| --- | --- |
| Under the quadratic Paley conjecture, all maximizers have a two-element summand and the error around the stated leading term is bounded by the shift-estimate constant times the stated error scale. | [`largest_primitive_sumset`](PaleyTheorem.lean) |
| The maximal fraction of primitive roots covered is eventually at most $3/4+\rho$ for every $\rho>0$. No sumset with two nontrivial summands equals the primitive-root set. | [`paley_fraction_bound` and `paley_indecomposable`](PaleyTheorem.lean) |
| The sharp maximum and the two-element extremizer hold without the Paley input when the smaller summand is at most $p^\varepsilon$, for any fixed $0<\varepsilon<1/2$. | [`largest_primitive_sumset_within`](PaleyTheorem.lean) |

## External inputs

- `DensityInputs`: the classical uniform density lower bound for $\varphi(n)/n$ and the elementary bound $\omega(n)=O(\log n/\log\log n)$.
- `WeilShifts`: both simultaneous-shift estimates in equation (1) of the note. The primitive-root indicator expansion and Weil character-sum bound used to obtain them are described in [Wu and She (2024), Lemmas 2.1 and 2.3](https://arxiv.org/pdf/2202.05021v3#page=3).
- `QuadraticPaley`: the quadratic-character case of [Güloğlu and Murty (2020), Conjecture 1](https://doi.org/10.1016/j.jcta.2019.105155), at one fixed cutoff $p^\varepsilon$. The restricted-width theorem does not use it.

Each input is an explicit theorem argument, not a new axiom. Lean derives the growing-width cutoffs, the strict comparison against the two-shift construction, the implied density bound, and the cardinality of the primitive-root set.

## Replay

Use Lean 4.33.1 and Mathlib
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).
Run `lake exe cache get` in the Mathlib checkout, then `bash verify.sh /absolute/path/to/mathlib` from this directory. The script rebuilds all nine modules and prints the endpoints’ axioms: `propext`, `Classical.choice`, and `Quot.sound`.
