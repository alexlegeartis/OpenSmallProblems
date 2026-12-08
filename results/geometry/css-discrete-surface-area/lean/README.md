# Lean proofs for the covering bound and the equality counterexample

Both main results in the note are checked end-to-end against Mathlib:

- `OSP.CSS.conjectureC_chord_form` in [CSSConjectureC.lean](CSSConjectureC.lean) proves the full-dimensional simplex covering inequality in its reciprocal-chord form (Theorem 1). The endpoint uses integer rays, positive radial scales, affine independence, and an interior barycentric combination. Primitive ray representatives give chord lengths in lattice units. The proof includes the jump count, existence of a positive integer relation, the covering radius as an infimum, and the two endpoints of each chord.
- `OSP.CSS.css_A_equality_counterexample` in [CSSCounterMain.lean](CSSCounterMain.lean) verifies the literal 12-dimensional counterexample (Theorem 3): the integer vertices are affinely independent, the origin is an interior lattice point, the radius is exactly 6, and no construction from standard terminal simplices by direct sums and lattice translations produces this simplex. The formal exclusion actually allows any simplex leaves with integral barycenter, joined along complementary affine directions.

Both statements have only Lean's standard axioms: `propext`, `Classical.choice`, and `Quot.sound`. The note cites CSS Lemma 4.1 to express the chord bound in volume language, and CSS Theorem 1.2 and Corollary 4.3 for the consequences collected in Corollary 2; those literature deductions are not part of this replay.

## Replay

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with compiled dependencies. Run `bash verify.sh /path/to/mathlib`. The script rebuilds all 19 modules in a fresh temporary directory and checks both axiom inventories.
