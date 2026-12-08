# Lean verification

## Result and scope

[CylinderFinal.lean](CylinderFinal.lean) verifies that the convex hull in the note is an origin-symmetric convex body and that the minimum of its projection–radius statistic is exactly `77/50 > 3/2`, attained in the direction `(4/5, 3/5, 0)`. The proof uses the actual Lebesgue volume and orthogonal projection area in an orthonormal frame. Lean checks the hull description, all 24 triangular facets, the facet area vectors, the radial function and the minimization over all directions.

The sole named input, `ClassicalPolyhedralFormulas` in [CylinderMeasure.lean](CylinderMeasure.lean), combines the [pyramid volume formula (Klain, 2004, Proposition 3, equation (2))](https://faculty.uml.edu/dklain/Klain-Minkowski.pdf#page=4) and [Cauchy’s projection formula for polytopes (Gruber, 2007, §6, proof of Theorem 6.15)](https://doi.org/10.1007/978-3-540-71133-9). It is formulated for any compact convex polytope presented by distinct triangular facets. Neither the specific facet data nor the minimum is assumed. The identification with the least volume of an oblique containing cylinder is explained geometrically in the note.

## Replay

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` with its cache prepared.

```sh
bash verify.sh /path/to/mathlib
```

The audited theorems use only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The two classical formulas are supplied as an explicit theorem parameter.
