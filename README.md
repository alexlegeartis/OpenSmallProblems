# OpenSmallProblems

Short, self-contained results in mathematics: proofs, counterexamples, exact statements for restricted classes, and reductions between conjectures. Each entry states its scope and points to the proof. A reduction is not listed as an unconditional solution of its conclusion.

| Area | Result | Status |
| --- | --- | --- |
| Number theory | [Periodic tails in star-binary expansions](results/number-theory/star-binary-periodicity/) | Unconditional counterexample to the periodicity question of Borwein–Loring (1990); broader denominator obstruction. |
| Geometry | [When the long diagonal is optimal for escaping a rhombus](results/geometry/bellman-rhombus-diagonal/) | Exact threshold within rhombi; no exact optimum claimed below the threshold. |
| Graph theory | [The random-half conjecture implies a small independent-set transversal](results/graph-theory/random-half-implies-small-transversal/) | Proved one-way implication: AFKK (2022/2023) ⇒ Bollobás–Erdős–Tuza (1991/1994). |
| Probability and statistics | [One prediction does not determine the value of another sample](results/probability-and-statistics/one-sample-forecast/) | Unconditional finite-model counterexample; includes exact replay of the probability calculations. |

## Reading and verification

Each package lives at `results/<area>/<result>/`. Start with its README for an exact statement of scope and links to the PDF, an indexable Markdown proof, the LaTeX source, and any bibliography or computational check. The PDFs build with `latexmk -pdf note.tex` from their package directories. A computational check is supplementary unless the note says otherwise. No Lean verification is claimed for these packages.

## Related work hosted separately

- [Rudin's conjecture on squares in arithmetic progressions from the abc conjecture](https://arxiv.org/abs/2611.37753): conditional square-root bound. The preprint and [separate Lean repository](https://github.com/alexlegeartis/RudinConjecture) are the canonical locations; neither is duplicated here.
