# Erdős's Pinned-Distance Conjecture for Convex Octagons

## Result and scope

**Question.** Must some vertex of every strictly convex octagon have at least four distinct distances to the other vertices?

**Answer.** Yes. The bound is sharp by a regular octagon. This settles the eight-vertex case of [Erdős’s 1946 conjecture](https://doi.org/10.1080/00029890.1946.11991674), listed as [Problem 982](https://www.erdosproblems.com/982). It applies to arbitrary real coordinates. The conjecture for all polygon sizes remains open.

**Lean verification.** The full eight-vertex theorem uses actual Euclidean distances and has no external mathematical hypotheses beyond strict cyclic convexity. Lean 4.33.1 checks the geometry and finite order argument in the kernel, with just the three standard axioms. See the [Lean replay and trust boundary](lean/README.md).

7 December 2026

- [Proof (PDF)](note.pdf)
- [LaTeX source](note.tex)
- [Exact checker](verify.cjs)

## Verification

Run `node verify.cjs` with Node.js 14 or later. There are exactly two surviving profiles after assigning distance classes to four vertices. The same three strict quadrilateral inequalities rule out both. No input data or floating-point geometry is used.

## Lean replay

[Sources and replay instructions](lean/README.md) give the exact Euclidean statement, the list of modules, and the dependency and axiom audit.

## How to cite

Alexey Kravatskiy, [*OpenSmallProblems: Automated Mathematical Discovery with OpenAI Dot*](https://opensmallproblems.github.io/overview/) (2026), section “Erdős’s Pinned-Distance Conjecture for Convex Octagons.”

See also the [separate ten-vertex proof](https://opensmallproblems.github.io/notes/erdos-982-convex-decagons/).
