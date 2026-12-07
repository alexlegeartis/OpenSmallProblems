# The random-half conjecture implies a small independent-set transversal

**Author:** Alexey Kravatskiy.

**Proved implication, not an unconditional solution to either conjecture.** The random-half conjecture of Alon, Friedgut, Kalai, and Kindler implies the Bollobás–Erdős–Tuza conjecture on hitting all maximum independent sets.

- [PDF note](note.pdf)
- [Markdown proof](solution.md)
- [LaTeX source](note.tex) and [bibliographic records](references.bib)
- [Lean verification](lean/README.md): the complete implication with one open premise and one published inequality.

The verification is the clique-lift identity and a binomial tail bound, both included in the note. Reproduce the PDF with `latexmk -pdf note.tex`.
