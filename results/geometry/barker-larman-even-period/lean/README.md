# Barker–Larman even-period reduction in Lean

[`OSP.Barker.barker_larman_even_period`](BarkerLarman.lean) starts with two actual compact convex subsets of the complex plane that contain a common closed disk in their interiors. For each tangent line to that disk, the hypothesis equates the distances between the two endpoints of each body's chord. The two endpoints are obtained from the whole line section, not assumed as free input. Translation lets one place the common disk at the origin.

If the bodies are distinct, their tangent maps have the same reduced rational rotation number, with even denominator `q ≥ 4`. The coincidence set is nonempty and invariant. Every connected component of its complement on the circle has least period `q` for both maps. Lean also proves that the equal chord data determine the body if the rotation number is not of this type.

The proof constructs the chord endpoints and phase maps, proves weighted-area conservation by planar Fubini, and derives the period and the rotation limits. **No external theorem is passed as a premise.** Both endpoints use only `[propext, Classical.choice, Quot.sound]`. The statement covers the reduction proved in this note; the general even-period case of the conjecture remains open.

## Replay

Lean 4.33.1; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the built Mathlib checkout:

```sh
lake env bash /absolute/path/to/this/lean/replay-deps.sh
```
