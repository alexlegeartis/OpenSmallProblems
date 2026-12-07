# One prediction does not determine the value of another sample

**Author:** Alexey Kravatskiy.

**Unconditional finite-model counterexample.** Two experiments give the same Bayesian prediction and data law after one observation, but differ in the expected log-loss improvement from a second observation.

**Why it matters.** A calibrated first forecast cannot, by itself, tell you whether buying a second measurement is worthwhile. The question belongs to Bayesian sequential decision theory. See [DeGroot (1962)](https://doi.org/10.1214/aoms/1177704567), [Blackwell (1953)](https://doi.org/10.1214/aoms/1177729032), and [the discussion in the note](solution.md#motivation-the-value-of-a-second-measurement).

- [PDF note](note.pdf)
- [Markdown proof](solution.md)
- [LaTeX source](note.tex) and [bibliography](references.bib)
- [Lean verification: exact Bayes gains and posterior composition](lean/README.md)
- [Exact finite-probability check](verify.py), runnable with `python3 verify.py`

To reproduce the PDF, run `latexmk -pdf note.tex` in this directory.
