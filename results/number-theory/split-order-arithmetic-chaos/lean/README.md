# Lean formalization

Lean checks the implication from McMullen’s split-order well-packing conjecture to the universal-compact form of arithmetic chaos. For each `0 < η < 1/4`, the endpoint constructs one compact subset of the modular unit tangent bundle, independent of the field. For every squarefree `D > 1` and every positive integral Pell unit `U`, it proves that, for all sufficiently large `n`, this compact set contains at least `exp ((1/4 - η) * Lₙ)` distinct primitive unoriented geodesics defined over `ℚ(√D)` with least period exactly `Lₙ = 4n log U`. A second endpoint obtains a positive Pell unit in every such field from Mathlib.

## Result and scope

The main theorems are `OSP.Chaos.splitPacking_implies_compactArithmeticChaos` and `OSP.Chaos.splitPacking_implies_compactArithmeticChaos_all_fields` in [ChaosMain.lean](ChaosMain.lean). The premise `SplitPackingConjecture` is [McMullen’s 2009 Conjecture 6.2](https://people.math.harvard.edu/~ctm/papers/home/text/papers/cf/cf.pdf#page=22) in the unit-residue lattice coordinates described there. The conclusion gives the exponential count in [Kontorovich, Conjecture 1.2.1](https://arxiv.org/pdf/1606.06325#page=20) along explicit Pell lengths, with bounded gaps. It uses a universal compact set, rather than the separate restriction to two continued-fraction digits.

The published inputs are explicit theorem arguments:

| Lean argument | Mathematical input |
| --- | --- |
| `PackingDigitBound` | [McMullen, discussion following Conjecture 6.3](https://people.math.harvard.edu/~ctm/papers/home/text/papers/cf/cf.pdf#page=22): well-packed unit residues have uniformly bounded finite continued-fraction digits. |
| `MercatPeriodTransfer` | [Mercat, Theorem 8.2 and its proof](https://www.numdam.org/item/10.5802/jtnb.829.pdf#page=33): the reduced Pell root and its conjugate have the displayed periodic word, with digit bound and at most twice the finite input length plus four digits. Lean derives the logarithmic bound separately. |
| `SeriesCompactCoding` | [Series, continued-fraction coding of the modular geodesic flow](https://doi.org/10.1112/jlms/s2-31.1.69): the orbit of each pair with uniformly bounded periodic digits is contained in a single compact set for that digit bound. |
| `SerretOrbitRepresentatives` | Serret’s tail-equivalence theorem, applied to the periodic coding described by [Series](https://doi.org/10.1112/jlms/s2-31.1.69): at most two orientations times the word length many reduced attracting roots represent one unoriented orbit. |

The proof uses the actual quotient of `SL(2,ℝ)` by left `SL(2,ℤ)` and the right diagonal geodesic flow. Lean constructs the fixing matrices, proves that the retained matrices give the exact least periods in that quotient, bounds the exceptional residues by a prime-power sign count, and proves the distinct-orbit and exponential estimates. The external facts above are theorem arguments, not added axioms.

## Replay

Use Lean `v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the pinned Mathlib checkout, run:

```sh
lake env bash /absolute/path/to/lean/replay-deps.sh
```

The script recompiles all 14 modules in a fresh temporary directory. Both final theorems report only `propext`, `Classical.choice`, and `Quot.sound` in `#print axioms`.
