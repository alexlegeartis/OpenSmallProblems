# Nayar–Tkocz sections: complete Lean replay

The top theorem is `OSP.NayarFull.nayar_tkocz` in `NayarTkoczMain.lean`. Its ambient type is Mathlib's real Euclidean space on `Fin n`, its sections are actual subtypes of a linear subspace, and its measure is Mathlib's intrinsic Euclidean Lebesgue `volume` on that subtype. The exponent range is all real finite `p > 0`, including `p < 1`; nontrivial interpolation weights are `0 < l < 1`. The theorem proves positivity, log-concavity, and both stated equality characterizations (diagonal invariance and equal sums over coordinate bases). The cube limit and discussion of generic subspaces are scope remarks, not separate replay claims.

The only explicit theorem parameters are:
- `LogBMInput`: the origin-symmetric logarithmic Brunn–Minkowski inequality, [OpenAI (2026), Theorem 1.1](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-logarithmic-Brunn-Minkowski-conjecture-September-23-2026/paper.pdf), in finite-dimensional Haar notation. Its Wulff body uses every real linear functional in place of unit normals, which is equivalent by positive homogeneity and use of both signs. It asserts no section inequality.
- `PrekopaInput`: the marginal-preservation theorem, [Prékopa (1973)](https://doi.org/10.1016/0047-259X(73)90024-9), for measurable nonnegative log-concave functions on the parameter–integration product with finite marginals. It asserts neither of the integral identities nor equality.
- `DubucInput`: [Dubuc (1977), Théorème 12](https://doi.org/10.5802/aif.645), the equality case of Prékopa–Leindler, also restated as [Böröczky–Figalli–Ramos, Theorem 1.1](https://ems.press/content/serial-article-files/47559?nt=1#page=2). For (0<l<1) and the actual pointwise functional inequality, equality for finite positive integrals implies a.e. (h=H), (f(x)=c^{-l}H(x-lw)), (g(y)=c^{1-l}H(y+(1-l)w)) for positive finite (c). No geometric conclusion is assumed. The Lean proof derives zero shift using strictness of the explicit positive density and then derives the basis sums by Haar-invariant translates and monotone exhaustion of each basis box.

Mathlib supplies the actual Tonelli/Fubini, Gamma, finite-dimensional linear algebra and Haar change-of-variables theorems. Essential imports include `Mathlib.MeasureTheory.Integral.Pi`, `Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar`, `Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace`, `Mathlib.MeasureTheory.Integral.IntegralEqImproper`, `Mathlib.Analysis.SpecialFunctions.Gamma.Basic`, and `Mathlib.LinearAlgebra.Dual.Lemmas`. They must be available in the selected Mathlib cache. On the pinned Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` environment, from the Mathlib project run:

```sh
lake env bash -euc '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in Geometry Compact Density Product Radial Convolution Transfer Basis Dubuc Chart Equality Main; do
    lean -o "NayarTkocz$m.olean" "NayarTkocz$m.lean"
  done
' _ /absolute/path/to/this/proof/directory
```

The [earlier finite check](basis-check.md) is preserved separately and is not a dependency of this proof. The top theorem and each substantive checkpoint print standard axioms only: `[propext, Classical.choice, Quot.sound]`. This Lean proof uses a different equality derivation than the prose note's analytic continuation; the conclusion and geometric objects are the same.
