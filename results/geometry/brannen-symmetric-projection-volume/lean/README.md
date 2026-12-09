# Lean verification

## Result and scope

[BrannenSimplex.lean](BrannenSimplex.lean) verifies the counterexample in a literal affine copy of the standard ten-dimensional simplex. Lean checks the unique maximizing center, shows that a closed symmetric subset of maximum volume is the entire central section, and constructs the compact, convex, centrally symmetric witness with nonempty interior. [BrannenProjection.lean](BrannenProjection.lean) defines projection volume by orthogonally projecting to the hyperplane and measuring it in orthonormal coordinates. [BrannenCauchy.lean](BrannenCauchy.lean) proves the facet formulas for the actual cores and the exact comparison
`R₁₀(P₅ × P₅) / R₁₀(P₁₀) = 181561972207 / 179919258048 > 1`.

Three general published results are explicit theorem parameters:

1. [Hall (1927), pp. 298–309](https://doi.org/10.2307/2331961): the Irwin–Hall cumulative volume formula for a sum of independent uniforms (`CubeCDFTheorem`, in [BrannenSlice.lean](BrannenSlice.lean)).
2. [Gruber (2007), proof of Theorem 6.15](https://doi.org/10.1007/978-3-540-71133-9): the polyhedral Cauchy projection formula, written in affine facet charts (`PairedChartCauchy`). Its summand uses the standard graph area Jacobian `‖v‖/|vᵢ|` for the facet `v·x = 1` after deleting coordinate `i`. Lean supplies and checks the concrete facet charts and their volumes.
3. [OpenAI (2026), Proposition 3, equation (5)](https://github.com/openai/math/tree/main/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026): the projection-body identity for orthogonal products of polytopes, in support-function form (`PolytopeProductBrightness`).

The formal statement uses one explicit affine copy of the standard simplex. The passage to any full-dimensional simplex uses the usual affine invariance of the normalized ratio (OpenAI, Lemma 4), as explained in the article.

## Replay

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` with its cache prepared:

```sh
bash verify.sh /path/to/mathlib
```

The named inputs are arguments, not axiom declarations. The endpoint's only kernel axioms are `propext`, `Classical.choice`, and `Quot.sound`.
