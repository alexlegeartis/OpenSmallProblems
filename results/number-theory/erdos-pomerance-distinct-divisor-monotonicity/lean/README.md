# Lean verification: distinct-divisor matchings

[ErdosPomeranceFull.lean](ErdosPomeranceFull.lean) verifies the main theorem in the [note](../solution.md), using the actual matching rank of finite sets with distinct divisors `1<d<m`. The endpoint `OSP.ERDOS_POMERANCE.erdos_pomerance` proves:

- the limiting normalized matching count `δ` is concave on `[1,∞)`;
- the limiting proportion `δ(c)/(c−1)` is strictly decreasing for `c>1`;
- for every `1/2<α<1` there is a unique positive inverse length `γ`, and the largest feasible integer length divided by `n` converges to `γ`.

The file proves rank submodularity from finite exchange, handles the rounding of real interval endpoints, and proves concavity and the variable-endpoint limit. It also checks that the finite length used in the limit is feasible and maximal.

## Published inputs

- `Augmentation`: the finite exchange property for transversal matroids, instantiated in the theorem for the relation `1<d<m` and `d ∣ m`. See [Edmonds and Fulkerson (1965)](https://doi.org/10.6028/jres.069B.016).
- `EPInput`: the fixed-ratio limits from Theorem 5.1, and strict upper bound and endpoint limits from Theorem 5.2(ii)–(iii) of [Erdős and Pomerance (1983)](https://math.dartmouth.edu/~carlp/PDF/38.pdf), with `δ(1)=0` by convention.

The published inputs are typed hypotheses, not Lean axioms. The endpoint depends only on `propext`, `Classical.choice`, and `Quot.sound` in addition to its stated hypotheses.

## Replay

From a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`, using Lean 4.33.1 and with dependencies available:

```sh
lake env lean -j1 -M 4000 /path/to/ErdosPomeranceFull.lean
```
