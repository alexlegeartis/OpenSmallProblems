# Lean verification: Green 69 implies Big-Line–Big-Clique

Lean checks the full implication from Green's collinear-triples conjecture to the Kára–Pór–Wood visibility conjecture. The hypotheses and conclusion refer to actual finite subsets of the plane, ordered pairs with a third collinear point, real degree-at-most-three polynomials, and open segments in the ambient set. Neither conjecture is asserted unconditionally.

## What is checked

- [GreenBlocker.lean](GreenBlocker.lean) and [GreenArc.lean](GreenArc.lean) verify the harmonic blocker estimate and dyadic lower bound, including the use of blockers from the original point set.
- [GreenPlanar.lean](GreenPlanar.lean) and [GreenTransfer.lean](GreenTransfer.lean) verify the finite-to-geometric transport, the density of collinear pairs when no visible clique exists, and the large-set argument.
- [GreenGraphChart.lean](GreenGraphChart.lean), [GreenAlgebraCover.lean](GreenAlgebraCover.lean) and [GreenLinear.lean](GreenLinear.lean) check ordering and reflection of graph pieces, factorization by degree induction, the bound for line components, and finite pigeonholing. The final theorem is GreenLinear's green69_to_bigline_verified. In particular it does not take a uniform cover of an arbitrary cubic as an assumption.

## External inputs

1. **Turán's theorem**, in the non-edge-count form for a graph with no clique of size q+1. The input is TuranNonedges.
2. **Irreducible conic graph arcs.** [Leroux (2021), Proposition 5.3.6 and its proof](https://www.math.ucdavis.edu/~webfiles/dissertations/202103_Leroux_dissertation.pdf#page=61) split a nonsingular nonlinear irreducible degree-two curve into at most 16 exceptional points and 24 strictly convex or concave graph arcs. For a singular real irreducible conic, the real locus is empty or a single point by the classical conic classification (the degenerate non-real pair of lines); see [the projective normal forms, p. 119](https://www.maxwell.vrac.puc-rio.br/71188/71188.PDF#page=119).
3. **Irreducible cubic graph arcs.** [Sarkar (2026), Lemma 4.2, Steps 2–3](https://arxiv.org/html/2605.00918v1#S4.SS1) gives at most 13 exceptional points and 15 graph arcs; only the strictly convex/concave graph decomposition is used, not the visibility conclusions. Passing from the real affine polynomial to its projective homogenization leaves the affine zero set unchanged.

The last two inputs use the common weaker limits of 36 exceptional points and 54 arcs. Geometric inputs do not mention visibility, the size of an ambient point set, or either conjecture. The replay uses only standard Lean axioms (propext, Classical.choice, Quot.sound) and explicit theorem parameters.

## Replay

Run bash verify.sh /path/to/mathlib with Lean 4.33.1 and a built Mathlib checkout for that toolchain.
