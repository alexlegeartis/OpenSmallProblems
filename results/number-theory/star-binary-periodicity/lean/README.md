# What Lean checks

See the [paper and prose proof](../README.md) for the statement about all eventually periodic star-binary expansions. [StarBinaryDenominator.lean](StarBinaryDenominator.lean) checks the **arithmetic noncancellation step** and the final contradiction for $1/3$; it does not formalize the entire result about digit sequences.

**Inputs.** The cross-multiplied version of the periodic-tail sum in Section 2 of the note; the Euclidean prime property for the chosen prime; and the factorization/order data in that section. More explicitly, let `D = p^(a+e)*d`, `A = p^a*a0`, `L = p^ell*l0`, where `p` divides neither `a0` nor `l0`, and assume `ell < e`. The bound on the multiplicative order and the evaluation of the series are not established by this file.

**Output.** From these hypotheses, `square_of_order_bound` proves `p^2 ∣ q` for the stated denominator `q`. The more general `denominator_power` exposes the stronger divisibility available after factoring the numerator and denominator. The theorem `not_one_third_of_period_data` verifies the contradiction for the numerator/denominator pair `1,3` from those arithmetic period data. This does not assume uniqueness of the expansion.

Run `lean StarBinaryDenominator.lean` from this folder using Lean 4.33.0-pre. The four included axiom checks report only `propext` and `Quot.sound`; there are no custom axioms or `sorry`.
