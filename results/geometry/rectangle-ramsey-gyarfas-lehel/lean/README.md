# Lean verification: rectangle Ramsey and Gyárfás–Lehel

The Lean statements use finite families of actual closed rectangles in the plane, with literal intersections, packings and point-piercing sets. The proof verifies the equivalence, all three equal extended-real suprema, the exact conversion constants, and the consequences for coloring, the quantitative Ramsey bound and weak nets. It does not decide whether either equivalent conjecture is true.

- [RectangleSuprema.lean](RectangleSuprema.lean): the three suprema coincide using only Mathlib. Clique blow-ups are realized with distinct rectangles; floor rounding gives the real fractional optimum without assuming a rational optimizer.
- [RectangleDual.lean](RectangleDual.lean) and [RectanglePointDual.lean](RectanglePointDual.lean): actual point-incidence patterns and the reduction to finite incidence LP duality.
- [RectangleConsequences.lean](RectangleConsequences.lean): the implication both ways, the quantitative and coloring bounds, and the weak-net reduction. [RectangleWeakNet.lean](RectangleWeakNet.lean) proves the geometric compression.

## External inputs

1. Standard strong duality with attainment for finite covering/packing incidence LPs ([Rao–Eom–Kim, §2.1](https://arxiv.org/html/2610.16703v1#S2.SS1)).
2. [Rao–Eom–Kim, Lemma 3.3](https://arxiv.org/html/2610.16703v1#S3.SS2), specialized to the two half parameters and a constant bound (g) valid for all nonempty subfamilies. This is the rounding input for the Ramsey-to-piercing and coloring conclusions.
3. [Rao–Eom–Kim, Theorem 2.1](https://arxiv.org/html/2610.16703v1#S2.SS1), used separately for the existing fractional estimate with a double logarithm.

The converse and the weak-net reduction do not depend on either Rao–Eom–Kim estimate. All external inputs are explicit theorem parameters. The fresh replay reports only `propext`, `Classical.choice`, and `Quot.sound` as Lean axioms.

## Replay

Run `bash verify.sh /path/to/mathlib` using Lean 4.33.1 and a built Mathlib checkout for that toolchain.
