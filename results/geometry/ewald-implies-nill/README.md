# The classical Ewald conjecture implies Nill’s conjecture in dimensions three and four

**Alexey Kravatskiy · 7 December 2026**

## Question?

[Nill's generalized Ewald conjecture (2009), dimensions three and four](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/plms.70144): do the symmetric lattice points of every smooth lattice polytope of dimension three or four with the origin in its interior contain a lattice basis?

## Answer

Yes, if the classical Ewald conjecture holds for smooth reflexive polytopes in arbitrary dimensions. The proof first obtains integral generation by projecting a smooth reflexive polytope. In ranks three and four convexity converts integral generation into a basis. Integral generation follows in all dimensions under the same assumption.

**Dimension four.** The same implication now holds in rank four, by a new exact, computer-assisted convex-basis theorem. The complete argument is in [the unified proof](solution.md), with a [standalone Node verifier](verify-rank-four.js) and a [shorter index-five certificate](index-five-cutoff.md).

**Lean scope.** The coordinate proof checks basis extraction through rank three and symmetric lattice projection. A separate file checks the integer cost bound for the index-four branch in rank four. See [the explicit inputs and replay](lean/README.md).

- [Proof](solution.md)
- [PDF: dimensions three and four](note.pdf) · [LaTeX](note.tex) · [Combined source](note-combined.md)
- [Original 3D PDF](note-three.pdf) · [Original 3D LaTeX](note-three.tex) · [Bibliography](refs.bib)
