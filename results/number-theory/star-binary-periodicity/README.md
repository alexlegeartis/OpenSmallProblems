# Periodic tails in star-binary expansions

**Author:** Alexey Kravatskiy.

**Unconditional result.** No star-binary expansion of \(1/3\) is eventually periodic. More generally, a non-dyadic rational with squarefree odd part in its reduced denominator has no eventually periodic expansion. This answers the periodicity question of Borwein and Loring (1990, p. 391), not all of Erdős Problem 261.

- [PDF note](note.pdf)
- [Markdown proof](solution.md)
- [LaTeX source](note.tex) and [bibliographic record](references.bib)

Verify by reading the proof in Section 2 of the note. To reproduce the PDF, run `latexmk -pdf note.tex` from this directory. The [Lean replay](lean/README.md) checks the main theorem and the counterexample end to end, starting from the real digit series.

## Lean replay

The kernel verifies that every $x\in[0,2]$ has an expansion, establishes the general denominator obstruction, and proves that **every** expansion of $1/3$ is non-eventually-periodic. See [exact statements and replay instructions](lean/README.md). Only Lean's three standard axioms are used; the optional finer valuation formula in the note is separate.
