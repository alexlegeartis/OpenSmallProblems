# Lean verification of the planar axiality bound (5/7)

The main result is `OSP.Axiality.planar_axiality_gt_five_sevenths` in
[`AxialityGeneral.lean`](AxialityGeneral.lean). For every compact convex
(Ksubsetmathbb R^2) with nonempty interior, an ordinary Euclidean
reflection (R) has (|Kcap R(K)|>(5/7)|K|). Both areas are ordinary
planar Lebesgue measures. The code proves the full implication from the
four explicit inputs below, not just the interval calculation.

## Inputs

1. **Triangle area formula** `TriangleAreaFormula`: half the absolute
   determinant of the two side vectors.
2. **Buda–Mislow** `BudaMislowTriangle`: every nondegenerate triangle has
   a reflection overlap of at least (2(sqrt2-1)) of its area.
   A. B. Buda and K. Mislow, [*On a measure of axiality for triangular domains*](https://doi.org/10.5169/seals-43270), *Elem. Math.* **46** (1991), 65–73.
3. **Goenka–Moore–Sun–White** `GoenkaHorizontal`: the cap estimate for
   reflection in the line (CF) of the inscribed hexagon.
   [*Axial symmetry in convex bodies*](https://doi.org/10.2140/pjm.2026.341.275),
   *Pacific J. Math.* **341** (2026), p. 280, equation (8) and its proof.
4. **Lassak** `LassakHexagon`: the existence of a boundary-inscribed
   axially regular hexagon, expressed in Euclidean coordinates.
   [*Approximation of convex bodies by axially symmetric bodies*](https://doi.org/10.1090/S0002-9939-02-06404-3),
   *Proc. Amer. Math. Soc.* **130** (2002), §3, lemma preceding Theorem 2.

The supporting lines, cap decomposition, parity and quadrilateral
estimates, all coordinate changes, and the final strict bound are
checked in Lean. The above inputs are theorem parameters, not custom
axioms. The main theorem's axiom report contains only
`propext`, `Classical.choice`, and `Quot.sound`. The finite checks
use exact rational arithmetic and `decide +kernel`.

## Replay

Download and extract [the source archive](axiality-lean.zip). Use
Lean 4.33.1 and Mathlib at commit
`0df444a360eaa60ab8c11dca51a86af692955474`. In that Mathlib checkout:

```sh
lake exe cache get
lake env python3 /absolute/path/to/extracted/verify.py
```

The verifier follows the import graph, rebuilds into a fresh directory,
and requires the exact axiom report for the main theorem.
It compiles 162 local modules, including the 114 generated certificate
modules in `cert/`. Set `JOBS=2` for two build workers.
