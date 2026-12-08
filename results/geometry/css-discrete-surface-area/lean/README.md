# Lean proof of the discrete surface-area bound

The endpoint `OSP.CSS.conjectureC_chord_form` in `CSSConjectureC.lean` proves the reciprocal-chord form of Codenotti–Santos–Schymura, Conjecture C, over the coordinate lattice. This is the inequality in Theorem 1 of the note. The geometric inputs are a spanning family of integer rays, positive radial scales, an affinely independent family of vertices on those rays, and positive barycentric coordinates for the origin. Use primitive ray representatives to read the chord lengths in lattice units.

The declaration checks the entire inequality in chord form: the finite jump count, construction of a positive integer relation, actual lattice translates of the convex hull, the infimum defining the covering radius, and actual chord lengths defined by endpoints of the line intersections. No external theorem is an assumption of the Lean statement. The paper's Lemma 4.1 translates the chord expression into normalized projection volumes; that volume identity, the numerical corollaries for general polytopes and covering minima, and the 12-dimensional equality counterexample are outside this package.

## Replay

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with compiled dependencies. Run `bash verify.sh /path/to/mathlib`. It compiles the ten modules from source into a fresh temporary directory and checks the axiom inventory:

```text
'OSP.CSS.conjectureC_chord_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```
