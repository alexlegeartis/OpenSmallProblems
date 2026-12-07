# The sharp denominator of the first adjoint in dimension four

**Alexey Kravatskiy · 7 December 2026**

## Question?

[Di Rocco, Haase, Nill, and Paffenholz (2013), Remark 4.6](https://msp.org/ant/2013/7-10/ant-v7-n10-p02-p.pdf#page=25): does the first adjoint of every smooth four-dimensional lattice polytope with interior lattice points remain a lattice polytope?

## Answer

No. The sharp bound is denominator two: every vertex of a nonempty first adjoint belongs to half the original lattice, even if the adjoint is lower-dimensional. An explicit smooth family has a first adjoint with vertex $(2,1,1,5/2)$, and both the adjoint and its integer hull can be four-dimensional.

The original family has the integer decomposition property. The denominator theorem does not settle Oda's conjecture on integer decomposition.

- [Proof](solution.md)
- [PDF](note.pdf) · [LaTeX](note.tex) · [Bibliography](refs.bib)
- [Lean verification](lean/README.md) of the sharp example at $m=5$.
