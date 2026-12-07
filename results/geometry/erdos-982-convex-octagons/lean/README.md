# Lean replay: Erdős #982 for strictly convex octagons

**Input.** Eight Euclidean points in strict cyclic convex order: the points are distinct and the oriented determinant of every cyclically ordered triple is positive. This is the geometric hypothesis, not an imported theorem. Reversing the listing handles clockwise order.

**Output.** `OSP.Octagon.erdos982_euclidean_octagon`: there is a vertex and four other vertices whose four distances to it are pairwise distinct. This is the eight-vertex case only. The separate `OSP.Octagon.regularOctagonExact` checks sharpness using explicit planar coordinates.

**What is checked.** The proof constructs a minimum enclosing disk with two or three supporting vertices, proves the cyclic cap and quadrilateral inequalities, and links those Euclidean consequences to the finite rank exclusion. No published mathematical theorem is taken as an extra hypothesis. `OctagonRanks.lean` proves the rank exclusion via Lean's `bv_decide`; Lean 4.33.1 evaluates its finite SAT certificate checker natively. Thus the final theorem depends on `propext`, `Classical.choice`, `Quot.sound`, and the generated native-evaluation axiom `noOctagonRanks._native.bv_decide.ax_1_5`. There is no `sorryAx`. This is an end-to-end Lean replay with a native computation step, not a kernel-only certificate replay. The SAT solver supplies a certificate, rather than being trusted to declare unsatisfiability.

## Reproduce

With Elan and the pinned toolchain:

```sh
lake update
lake exe cache get
bash replay.sh
```

The eight modules were checked in this order with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The final modules print axiom sets for the Euclidean theorem and regular-octagon check.
