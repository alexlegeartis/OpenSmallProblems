# The Three-Dimensional Sylvester Problem for Polytopes with at Most Six Vertices

## Result and scope

**Question.** Among three-dimensional convex polytopes with at most six vertices, which maximizes the expected volume of the convex hull of four independent uniform points, divided by the volume of the polytope?

**Answer.** Exactly the tetrahedra, with value (13/720-\pi^2/15015). The comparison is unconditional and computer-assisted. [Campi, Colesanti and Gronchi (1999)](https://rendiconti.dmi.units.it/volumi/31/06.pdf) covered at most five vertices. The new six-vertex case includes triangular prisms of arbitrary shape. The conjecture for arbitrary convex bodies is open.

7 December 2026

- [Proof (PDF)](note.pdf)
- [LaTeX source](note.tex)
- [Exact verifier and replay instructions](#verification)

## Verification

Run these commands with Node.js. The full prism verifier needs no precomputed arrays. It reconstructs the rational integration bounds and certifies signs over whole closed boxes, not just sample points.

```sh
node verify-prisms.cjs --full
node verify-transverse.cjs
node verify-tilted.cjs
```

The first program is the long step; midpoint and all eight named boxes must pass. The other two programs reproduce the two analytic bounds used in the continuous coverage proof. [Exact replay output](replay.txt).

## How to cite

Alexey Kravatskiy, [*OpenSmallProblems: Automated Mathematical Discovery with OpenAI Dot*](https://opensmallproblems.github.io/overview/) (2026), section “The Three-Dimensional Sylvester Problem for Polytopes with at Most Six Vertices.”
