# Three-dimensional Pál bound: Lean formalization

The exported endpoint is [`OSP.PalCircumcontact.pal_three_dimensional_min_width`](PalCircumcontactMain.lean). Its kernel axiom list is `[propext, Classical.choice, Quot.sound]`.

The proof uses Mathlib's real Euclidean three-space and Lebesgue volume. For a compact convex body of minimum width at least `w > 0`, the endpoint gives volume at least `569 * w^3 / 2500`. Width uses the directional distance between the two supporting planes in each unit direction. The theorem concerns the lower bound, not the optimal width-one body.

## Classical inputs

The following are ordinary typed mathematical parameters, not added Lean axioms.

- `PlanarPal1921`: a planar convex body of minimum width at least 1 has area at least `1/sqrt 3`, [Pál (1921)](https://doi.org/10.1007/BF01458387).
- `CauchyMinkowski3`: the normalized spherical mean projection-area identity and the support-function identity for volume, using the same surface-area measure. See [Hug and Schneider, equation (1)](https://doi.org/10.1007/s00013-023-01962-y) for the first and the mixed-area integral formula in [Glasauer, §2](https://www.tha.de/~glasauer/publ/mathz.pdf#page=3) for the second, specialized to three copies of the same body.
- `SteinerTrianglesInPlane`: adding a disk of radius `s` in the plane of a triangle of area `A` and perimeter `P` gives area `A + P*s + pi*s^2`; the statement includes the standard parallel-body identity for the projected triangle. See [Schneider, *Convex Bodies*, Chapter 4](https://www.cambridge.org/core/books/abs/convex-bodies-the-brunnminkowski-theory/support-measures-and-intrinsic-volumes/926E4E2596B5AFEAE1234780D2B9D4A8).
- `PlanarTriangleArea`: the elementary area of a coordinate triangle is half the absolute determinant of its two side vectors.
- `UnitSimplexVolume3`: the elementary volume `1/6` of the standard coordinate tetrahedron. All physical affine images and volume factors are proved in Lean.

The checked work includes contact extraction from a smallest enclosing ball, the physical tetrahedron and width geometry, disjoint frusta, the paired strip additions and their overlap bound, and the exact interval certificate. The scalar certificate uses kernel reduction; it is not assumed as an additional input.

## Replay

Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib project with its dependencies built:

```sh
lake env bash /absolute/path/to/this/lean/replay-deps.sh
```
